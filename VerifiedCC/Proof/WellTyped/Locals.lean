/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Jumps

/-!
# `Typed` from `WellTyped`: the objects in scope

Every automatic object a well-typed statement names is in scope
(`Typed.stmtScoped`): the judgement's rule for a local variable asks it
(`ExprWT.varLocal`), unless the variable is a variable length array of
the environment's `vmLive` (`NoVLA`: the slice has none, so the
environments of its function bodies have none either). The scope of
`Typed.stmtScoped` follows the judgement's (`Env.enterBlock`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend

/-- No variable length array is declared in the environment, and it is
not an inline definition's (where `__builtin_va_arg_pack()` may be an
argument; the slice has neither). -/
structure NoVLA (Γ : Env) : Prop where
  vm : ∀ n, (n, true) ∉ Γ.vmLive
  inl : Γ.inlineOnly = false

/-- Outside an inline definition, no argument of a call is
`__builtin_va_arg_pack()`: each is an operand of the judgement. -/
theorem args_wt {Γ : Env} (hin : Γ.inlineOnly = false) {fn : Expr} {args : Array Expr} {ft : FunType}
    {T : QualType} {c : ValueCat} (h : CallOK Γ fn args ft T c)
    (hw : ∀ a ∈ args.toList, a.isVaArgPack = false → ExprWT Γ a.argOperand) :
    ∀ a ∈ args.toList, ExprWT Γ a.argOperand := by
  obtain ⟨hp, hs, -⟩ := h
  have heq : Expr.passedArgs args = args := by
    unfold Expr.passedArgs at hs ⊢
    split
    · rename_i hb
      exfalso
      rcases hs with hs | hs
      · have : args.size ≠ 0 := by
          intro h0
          have he : args = #[] := Array.eq_empty_of_size_eq_zero h0
          subst he; simp at hb
        rw [ite_eq_left hb, Array.size_pop] at hs; omega
      · simp [VaArgPackOK, hin] at hs
    · rfl
  intro a ha
  exact hw a ha (hp a (by rw [heq]; exact ha))

mutual
/-- **The locals a well-typed expression names are in scope**: those
`Typed.exprLocals` enumerates. A compound literal or statement expression
contributes none (`Typed.nodeLocals`), so this says nothing of its
objects; the slice refuses both. -/
theorem locals_expr {Γ : Env} (hvm : NoVLA Γ) : ∀ e : Expr, ExprWT Γ e ∨ ExprWT Γ e.argOperand →
    ∀ x ∈ Typed.exprLocals e, x ∈ Γ.scope
  | .mk n ty c loc, hw => locals_node hvm n ty c loc hw

/-- As `locals_expr`, of a node; also of a call argument whose operand
(`Expr.argOperand`, under a conversion to a transparent union) is
well typed. -/
theorem locals_node {Γ : Env} (hvm : NoVLA Γ) : ∀ (n : ExprNode) (ty : QualType) (c : ValueCat) (loc : SrcPos),
    ExprWT Γ (.mk n ty c loc) ∨ ExprWT Γ (Expr.argOperand (.mk n ty c loc)) →
    ∀ x ∈ Typed.nodeLocals n, x ∈ Γ.scope
  | .var (.local m), _, _, _, hw, x, hx => by
    simp only [Typed.nodeLocals, List.mem_singleton] at hx
    subst hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw with
    | varLocal _ _ hs _ _ _ => exact hs.resolve_right (hvm.vm _)
  | .var (.global _ _), _, _, _, _, _, hx | .intConst _, _, _, _, _, _, hx | .floatConst _, _, _, _, _, _, hx
  | .complexConst .., _, _, _, _, _, hx | .stringLit _, _, _, _, _, _, hx | .sizeofType .., _, _, _, _, _, hx
  | .alignofType .., _, _, _, _, _, hx | .atomicFence _, _, _, _, _, _, hx
  | .atomicSignalFence _, _, _, _, _, _, hx | .compoundLit .., _, _, _, _, _, hx
  | .stmtExpr .., _, _, _, _, _, hx => by simp [Typed.nodeLocals] at hx
  | .conv k e _ _ _, _, _, _, hw, x, hx => by
    have ih := locals_expr hvm e
    simp only [Typed.nodeLocals] at hx
    cases k
    case toTransparentUnion =>
      rcases hw with hw | hw
      · cases hw <;> exact ih (.inl ‹_›) x hx
      · exact ih (.inl hw) x hx
    all_goals
      replace hw : ExprWT _ _ := hw.elim id id
      cases hw <;> exact ih (.inl ‹_›) x hx
  | .vlaSizeof _ e, _, _, _, hw, x, hx | .unary _ _ e, _, _, _, hw, x, hx
  | .logNot e, _, _, _, hw, x, hx | .deref e _, _, _, _, hw, x, hx | .addrOf e, _, _, _, hw, x, hx
  | .member e _ _, _, _, _, hw, x, hx | .bitField e _ _, _, _, _, hw, x, hx
  | .complexPart _ e, _, _, _, hw, x, hx | .incDec _ _ e _ _ _, _, _, _, hw, x, hx
  | .ptrIncDec _ _ e _, _, _, _, hw, x, hx | .vaArg e, _, _, _, hw, x, hx
  | .atomicLoad e _ _, _, _, _, hw, x, hx => by
    have ih := locals_expr hvm e
    simp only [Typed.nodeLocals] at hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw <;> exact ih (.inl ‹_›) x hx
  | .arith _ _ a b _, _, _, _, hw, x, hx | .cmp _ _ a b _, _, _, _, hw, x, hx
  | .ptrAdd a b _ _, _, _, _, hw, x, hx | .ptrDiff a b _, _, _, _, hw, x, hx | .logAnd a b, _, _, _, hw, x, hx
  | .logOr a b, _, _, _, hw, x, hx | .comma a b, _, _, _, hw, x, hx | .assign a b, _, _, _, hw, x, hx
  | .compoundAssign _ _ a b _ _ _ _, _, _, _, hw, x, hx | .ptrCompoundAssign a b _ _, _, _, _, hw, x, hx
  | .intPtrAddAssign a b _ _, _, _, _, hw, x, hx | .atomicStore a b _ _, _, _, _, hw, x, hx
  | .atomicExchange a b _ _, _, _, _, hw, x, hx | .atomicRMW _ a b _ _, _, _, _, hw, x, hx
  | .vmPtrIncDec _ _ a b, _, _, _, hw, x, hx => by
    have iha := locals_expr hvm a
    have ihb := locals_expr hvm b
    simp only [Typed.nodeLocals, List.mem_append] at hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw <;> exact hx.elim (iha (.inl ‹_›) x) (ihb (.inl ‹_›) x)
  -- A type name's bound object is in scope (`ExprWT.vlaBoundExpr`).
  | .vlaBoundExpr y a b, _, _, _, hw, x, hx => by
    have iha := locals_expr hvm a
    have ihb := locals_expr hvm b
    simp only [Typed.nodeLocals, List.mem_cons, List.mem_append] at hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw with
    | vlaBoundExpr _ hy _ _ ha hb =>
      rcases hx with rfl | hx | hx
      · exact hy
      · exact iha (.inl ha) x hx
      · exact ihb (.inl hb) x hx
  | .cond a b d, _, _, _, hw, x, hx | .vmPtrAdd a b d _, _, _, _, hw, x, hx
  | .vmPtrDiff a b d, _, _, _, hw, x, hx | .atomicCompareExchange a b d _ _ _ _ _, _, _, _, hw, x, hx
  | .vmPtrCompoundAssign a b d _, _, _, _, hw, x, hx => by
    have iha := locals_expr hvm a
    have ihb := locals_expr hvm b
    have ihd := locals_expr hvm d
    simp only [Typed.nodeLocals, List.mem_append] at hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw <;> exact hx.elim (fun h => h.elim (iha (.inl ‹_›) x) (ihb (.inl ‹_›) x)) (ihd (.inl ‹_›) x)
  | .call f ⟨args⟩ _ _, _, _, _, hw, x, hx => by
    have ihf := locals_expr hvm f
    have iha := locals_list hvm args
    simp only [Typed.nodeLocals, Typed.exprArrLocals, List.mem_append] at hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw with
    | call _ hok _ hf ha => exact hx.elim (ihf (.inl hf) x) (iha (fun a h => .inr (args_wt hvm.inl hok ha a h)) x)
  | .builtin _ ⟨args⟩ _ _, _, _, _, hw, x, hx => by
    have iha := locals_list hvm args
    simp only [Typed.nodeLocals, Typed.exprArrLocals] at hx
    replace hw : ExprWT _ _ := hw.elim id id
    cases hw with
    | builtin _ _ ha => exact iha (fun a h => .inl (ha a h)) x hx

theorem locals_list {Γ : Env} (hvm : NoVLA Γ) : ∀ es : List Expr, (∀ a ∈ es, ExprWT Γ a ∨ ExprWT Γ a.argOperand) →
    ∀ x ∈ Typed.exprListLocals es, x ∈ Γ.scope
  | [], _, x, hx => by simp [Typed.exprListLocals] at hx
  | e :: es, hw, x, hx => by
    simp only [Typed.exprListLocals, List.mem_append] at hx
    exact hx.elim (locals_expr hvm e (hw e (by simp)) x) (locals_list hvm es (fun a h => hw a (by simp [h])) x)
end

open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne)

/-- A statement the slice admits declares no variable length array or
variably modified object: it leaves `vmLive` as it is. -/
theorem after_slice {es : Array LeanCFrontend.Ast.EnumInfo} {loc : SrcPos} {s : Stmt} {mr : Bool}
    (h : (Slice.checkStmt es loc s true mr).rejections.isEmpty = true)
    (l : Live) : l.after s = l := by
  cases s <;> first | rfl | simp [Slice.checkStmt, reject_ne, VerifiedCC.Proof.Lower.SliceCheck.reject_append_ne] at h | (rw [VerifiedCC.Proof.Lower.SliceCheck.vlaExit_ne] at h; cases h)

theorem exprScoped_of {Γ : Env} {inScope : List String} (hvm : NoVLA Γ) (hsc : ∀ x ∈ Γ.scope, x ∈ inScope)
    {e : Expr} (hw : ExprWT Γ e) : Typed.exprScoped inScope e = true := by
  simp only [Typed.exprScoped, List.all_eq_true, decide_eq_true_eq]
  exact fun x hx => hsc x (locals_expr hvm e (.inl hw) x hx)

theorem NoVLA.enterBlock {Γ : Env} (h : NoVLA Γ) (xs : Array String) : NoVLA (Γ.enterBlock xs) := ⟨h.vm, h.inl⟩
theorem NoVLA.enterLoop {Γ : Env} (h : NoVLA Γ) : NoVLA Γ.enterLoop := ⟨h.vm, h.inl⟩
theorem NoVLA.enterSwitch {Γ : Env} (h : NoVLA Γ) (k : IntKind) : NoVLA (Γ.enterSwitch k) := ⟨h.vm, h.inl⟩

mutual
/-- **Every automatic object a well-typed statement of the slice names is
in scope** (`Typed.stmtScoped`), for a scope that holds the judgement's. -/
theorem scoped_of {es : Array LeanCFrontend.Ast.EnumInfo} {mr : Bool} : ∀ (s : Stmt) {Γ : Env} {loc : SrcPos} {inScope : List String}, StmtWT Γ s → NoVLA Γ →
    (∀ x ∈ Γ.scope, x ∈ inScope) → (Slice.checkStmt es loc s true mr).rejections.isEmpty = true →
    Typed.stmtScoped inScope s = true
  | .expr e, Γ, _, _, hw, hvm, hsc, hc => by
    rw [Slice.checkStmt] at hc
    rw [Typed.stmtScoped]
    cases hw with
    | expr _ he =>
    split
    · next body hv =>
      split at hc
      · next body' hv' =>
        rw [hv] at hv'; cases hv'
        simp only [rej_append, isEmpty_append] at hc
        obtain ⟨ss⟩ := body
        rw [Slice.checkStmts] at hc
        rw [Typed.stmtArrScoped]
        exact scopedList_of ss (Γ := Γ.enterStmtExpr #[] ⟨ss⟩) (VerifiedCC.Proof.view_wt he hv) ⟨hvm.vm, hvm.inl⟩
          (fun x hx => hsc x (by simpa [Env.enterStmtExpr] using hx)) hc.2
      · next hn => rw [hv] at hn; cases hn
    · exact exprScoped_of hvm hsc he
  | .init x ⟨steps⟩, _, _, _, hw, hvm, hsc, _ => by
    cases hw with
    | init hx _ _ _ hst =>
      simp only [Typed.stmtScoped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨hsc _ hx, fun st hst' => ?_⟩
      cases st with
      | store _ v =>
        have := hst _ hst'
        cases this with
        | store _ hv => exact exprScoped_of hvm hsc hv
      | zero _ => simp
      | string _ _ _ => simp
  | .block xs ⟨ss⟩, _, _, _, hw, hvm, hsc, hc => by
    cases hw with
    | block _ h =>
      simp only [Typed.stmtScoped, Typed.stmtArrScoped]
      simp only [Slice.checkStmt, Slice.checkStmts] at hc
      refine (scopedList_of ss h (hvm.enterBlock _) (fun x hx => ?_) hc :)
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_right _ hx
      · exact List.mem_append_left _ (hsc x hx)
  | .ite c t e, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    cases hw with
    | ite _ hc' ht he =>
      simp only [Typed.stmtScoped, Bool.and_eq_true]
      exact ⟨⟨exprScoped_of hvm hsc hc', (scoped_of t ht hvm hsc hc.1.2 :)⟩, (scoped_of e he hvm hsc hc.2 :)⟩
  | .while c b, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    cases hw with
    | «while» _ hc' hb =>
      simp only [Typed.stmtScoped, Bool.and_eq_true]
      exact ⟨exprScoped_of hvm hsc hc', (scoped_of b hb hvm.enterLoop hsc hc.2 :)⟩
  | .doWhile b c, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    cases hw with
    | doWhile _ hc' hb =>
      simp only [Typed.stmtScoped, Bool.and_eq_true]
      exact ⟨exprScoped_of hvm hsc hc', (scoped_of b hb hvm.enterLoop hsc hc.1 :)⟩
  | .for c st b _, _, _, _, hw, hvm, hsc, hc => by
    rw [Slice.checkStmt.eq_def] at hc
    simp only [rej_append, isEmpty_append] at hc
    cases hw with
    | «for» _ hc' hst hb =>
      rw [Typed.stmtScoped.eq_def]
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, (scoped_of b hb hvm.enterLoop hsc hc.2 :)⟩
      · cases c with
        | none => rfl
        | some c => exact exprScoped_of hvm hsc (hc' c rfl)
      · cases st with
        | none => rfl
        | some e => exact exprScoped_of hvm hsc (hst e rfl)
  | .switch e b, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    cases hw with
    | switch _ _ he _ hb =>
      simp only [Typed.stmtScoped, Bool.and_eq_true]
      exact ⟨exprScoped_of hvm hsc he, (scoped_of b hb (hvm.enterSwitch _) hsc hc.1.2 :)⟩
  | .case _ _ b, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt] at hc
    cases hw with
    | case _ _ _ _ hb => simp only [Typed.stmtScoped]; exact (scoped_of b hb hvm hsc hc :)
  | .default b, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt] at hc
    cases hw with
    | default _ hb => simp only [Typed.stmtScoped]; exact (scoped_of b hb hvm hsc hc :)
  | .label _ b, _, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmt] at hc
    cases hw with
    | label hb => simp only [Typed.stmtScoped]; exact (scoped_of b hb hvm hsc hc :)
  | .ret (some e), _, _, _, hw, hvm, hsc, _ => by
    cases hw with
    | retSome _ _ _ _ he => simp only [Typed.stmtScoped]; exact exprScoped_of hvm hsc he
  | .ret none, _, _, _, _, _, _, _ | .null, _, _, _, _, _, _, _ | .break, _, _, _, _, _, _, _
  | .continue, _, _, _, _, _, _, _ | .goto _, _, _, _, _, _, _, _ => by simp [Typed.stmtScoped]
  | .vlaBound .., _, _, _, _, _, _, hc | .vlaAlloc .., _, _, _, _, _, _, hc | .vlaFree _, _, _, _, _, _, _, hc
  | .vmDecl _, _, _, _, _, _, _, hc | .vmStatic .., _, _, _, _, _, _, hc
  | .asm .., _, _, _, _, _, _, hc | .pragma _, _, _, _, _, _, _, hc | .computedGoto _, _, _, _, _, _, _, hc => by
    simp [Slice.checkStmt, reject_ne, VerifiedCC.Proof.Lower.SliceCheck.reject_append_ne] at hc
  | .vlaExit .., _, _, _, _, _, _, hc => by
    rw [VerifiedCC.Proof.Lower.SliceCheck.vlaExit_ne] at hc
    cases hc
  termination_by s => sizeOf s
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have := VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf ‹_›
         simp_wf
         simp only [Array.mk.sizeOf_spec, Stmt.expr.sizeOf_spec] at this ⊢
         omega)

theorem scopedList_of {es : Array LeanCFrontend.Ast.EnumInfo} {mr : Bool} : ∀ (ss : List Stmt) {Γ : Env} {loc : SrcPos} {inScope : List String}, StmtsWT Γ ss →
    NoVLA Γ → (∀ x ∈ Γ.scope, x ∈ inScope) → (Slice.checkStmtList es loc ss true mr).rejections.isEmpty = true →
    Typed.stmtListScoped inScope ss = true
  | [], _, _, _, _, _, _, _ => by rw [Typed.stmtListScoped]
  | s :: ss, Γ, _, _, hw, hvm, hsc, hc => by
    simp only [Slice.checkStmtList, rej_append, isEmpty_append] at hc
    cases hw
    case cons h1 h2 =>
      simp only [Typed.stmtListScoped, Bool.and_eq_true]
      have hvm' : NoVLA (Γ.after s) := ⟨fun n => by
        show (n, true) ∉ Γ.vmLive.after s
        rw [after_slice hc.1]; exact hvm.vm n, hvm.inl⟩
      exact ⟨(scoped_of s h1 hvm hsc hc.1 :), (scopedList_of ss h2 hvm' hsc hc.2 :)⟩
    all_goals simp [Slice.checkStmt, reject_ne, VerifiedCC.Proof.Lower.SliceCheck.reject_append_ne', rej_append, Slice.reject] at hc
  termination_by ss => sizeOf ss
end

end VerifiedCC.Proof.WellTyped
