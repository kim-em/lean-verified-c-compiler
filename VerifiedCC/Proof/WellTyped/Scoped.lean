/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Func
import VerifiedCCSpec.Frontend.Scoped

/-!
# `Scoped` from `Typed` and the slice

`Scoped`'s two facts of each function definition (`Progress.scS`):

* **Scoping.** Every local the body names is in scope. This is
  `Typed.func`'s `stmtScoped`, which `func_of` proves from the
  judgement (`scoped_of`), up to the order of the scope list (`scS` puts
  a block's objects before the enclosing ones, `stmtScoped` after them).
* **No integer conversion of a pointer** (`Progress.convOk`). The slice
  admits an integer conversion kind only between integer types
  (`Slice.checkConv`, `intToIntConv`), and refuses the identity pointer
  cast the frontend emits as one.

The walk (`scE_of`, `scS_of`) follows the slice's checks of the
expressions `scS` visits (`Slice.checkExpr`), which rule out the
conversions; the slice does not check scopes, so that every local is in
`B` is a separate premise, from `Typed`'s `stmtScoped`. A call's callee is a named function's decayed
designator (`Slice.checkCallee`), and `__builtin_memcpy`'s operands are
checked pointers and a constant size (`Slice.checkMemcpyPtr`,
`Slice.memcpyLen?`). So `WellTyped ∧ InSlice → Scoped` (`scoped_of_wt`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (checkExpr checkNode)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne)
open VerifiedCC.Proof.Progress (scE scN scArgs scList scStep scS scSs scSL convOk)

/-- The checks of an expression's node, whether or not its value is
discarded. -/
theorem checkNode_of {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d rd : Bool}
    (h : (checkExpr es (.mk n ty c loc) d true rd).rejections.isEmpty = true) (hn : ∀ v, n ≠ .floatConst v) :
    (checkNode es loc ty rd n true).rejections.isEmpty = true := by
  have hf := forbidden_none h hn
  unfold checkExpr at h
  split at h
  · exact absurd rfl (hn _)
  rw [hf] at h
  simp only at h
  split at h
  all_goals first
    | (rw [rej_append, isEmpty_append] at h; exact h.2)
    | (split at h
       · exact h
       · simp [reject_ne] at h)
    | (split at h
       · exact h
       · split at h
         · split at h
           · exact h
           · simp [reject_ne] at h
         · exfalso
           rw [rej_append, isEmpty_append] at h
           replace h := h.1
           unfold Slice.checkTy at h
           split at h
           · simp_all
           · rename_i hc _ _ _
             simp only [Bool.or_eq_true, not_or] at hc
             split at h <;> simp [hc.2, reject_ne] at h)

/-- A conversion the slice admits is not an integer conversion kind of a
pointer. -/
theorem convOk_of {es : Array EnumInfo} {loc : SrcPos} {k : ConvKind} {e : Expr} {ty : QualType} {n : Bool}
    (h : (Slice.checkConv es loc k e.ty ty true (nullSrc := n)).rejections.isEmpty = true) : convOk es k e = true := by
  have key : (k = .intPromotion ∨ k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) →
      convOk es k e = true := fun hk => by
    rcases intConv_ok hk h with h' | h' | h'
    · obtain ⟨⟨k', hk'⟩, -⟩ := intToInt_parts h'
      simp [convOk, Typed.isPtr, Typed.tyOf, hk']
    · -- A floating conversion's source is an integer or floating, not a pointer.
      cases hs : Slice.QualType.slice? es e.ty with
      | none => simp [convOk, Typed.isPtr, Typed.tyOf, hs]
      | some τ =>
        have hfn := flt_none (not_float_of_slice hs)
        cases τ
        case ptr t =>
          exfalso
          simp [Slice.fltConvOk, hs, hfn] at h'
        all_goals simp [convOk, Typed.isPtr, Typed.tyOf, hs]
    · -- An identity pointer cast is a `cast`.
      obtain ⟨rfl, -⟩ := identityPtrCast_spec h'
      unfold convOk
      cases Typed.isPtr es e <;> cases Typed.intConv ConvKind.cast <;> decide
  cases k
  all_goals first
    | rfl
    | exact key (by decide)

/-- A size `__builtin_memcpy` admits names no local and converts no
pointer. -/
theorem scE_memcpyLen {es : Array EnumInfo} {B : List String} {n : Expr} (h : (Slice.memcpyLen? es n).isSome = true) : scE es B n = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨nn, nty, nc, nl⟩ := n
  cases nn
  case conv k inner cf fe rp =>
    obtain ⟨inn, ity, ic, il⟩ := inner
    cases inn
    case intConst v =>
      have hi := memcpyLen_conv_int hw
      obtain ⟨k', hk'⟩ := sliceIsInt hi
      simp [scE, scN, convOk, Typed.isPtr, Typed.tyOf, Expr.ty, hk']
    all_goals simp [Slice.memcpyLen?] at hw
  all_goals first
    | rfl
    | simp [Slice.memcpyLen?] at hw

theorem scList_iff {es : Array EnumInfo} {B : List String} : ∀ l : List Expr, scList es B l = true ↔ ∀ a ∈ l, scE es B a = true
  | [] => by simp [scList]
  | e :: l => by simp [scList, scList_iff l]

theorem exprListLocals_mem : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    ∀ x ∈ Typed.exprLocals a, x ∈ Typed.exprListLocals es
  | e :: es, a, h, x, hx => by
    simp only [Typed.exprListLocals, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hx
    · exact .inr (exprListLocals_mem h x hx)

theorem memcpyPtr_form {es : Array LeanCFrontend.Ast.EnumInfo} {loc : SrcPos} {a : Expr} (h : (Slice.checkMemcpyPtr es loc a true).rejections.isEmpty = true) :
    ∃ e cf fe rp ty c l, a = .mk (.conv .pointerToPointer e cf fe rp) ty c l ∧
      (checkExpr es e false true).rejections.isEmpty = true := by
  unfold Slice.checkMemcpyPtr at h
  split at h
  · split at h
    · simp [reject_ne] at h
    · split at h
      · simp [reject_ne] at h
      · split at h
        · exact ⟨_, _, _, _, _, _, _, rfl, h⟩
        · simp [reject_ne] at h
  · simp [reject_ne] at h

/-- `scN` of a builtin the slice checks, from `scE` of its operands and
of the operands of the conversions among them. -/
theorem scN_builtin {es : Array LeanCFrontend.Ast.EnumInfo} {B : List String} {loc : SrcPos} {ty : QualType} {b : Builtin} {args : List Expr}
    {nm : String} {fe rd : Bool} (hc : (checkNode es loc ty rd (.builtin b ⟨args⟩ nm fe) true).rejections.isEmpty = true)
    (hl : ∀ x ∈ Typed.exprListLocals args, x ∈ B)
    (hm : ∀ a ∈ args, (∀ x ∈ Typed.exprLocals a, x ∈ B) → ∀ d, (checkExpr es a d true).rejections.isEmpty = true →
      scE es B a = true)
    (hi : ∀ a ∈ args, ∀ k p f g rp, a.node = .conv k p f g rp → (∀ x ∈ Typed.exprLocals p, x ∈ B) →
      (checkExpr es p false true).rejections.isEmpty = true → scE es B p = true) :
    scN es B (.builtin b ⟨args⟩ nm fe) = true := by
  simp only [scN, scArgs, scList_iff]
  have ptr : ∀ a ∈ args, (Slice.checkMemcpyPtr es loc a true).rejections.isEmpty = true → scE es B a = true := by
    intro a ha h
    obtain ⟨e, cf, fe', rp, ty', c, l, rfl, he⟩ := memcpyPtr_form h
    have hla := exprListLocals_mem ha
    simp only [scE, scN, convOk, Typed.intConv, Bool.false_and, Bool.not_false, Bool.true_and]
    exact hi _ ha _ e cf fe' rp rfl (fun x hx => hl x (hla x (by simpa [Typed.exprLocals, Typed.nodeLocals] using hx))) he
  have gen : (Slice.checkExprList es args true).rejections.isEmpty = true → ∀ a ∈ args, scE es B a = true :=
    fun h a ha => hm a ha (fun x hx => hl x (exprListLocals_mem ha x hx)) false (checkExprList_mem h a ha)
  cases b
  case memcpy =>
    match args, hc, ptr with
    | [a, s, n], hc, ptr =>
      simp only [checkNode, rej_append, isEmpty_append] at hc
      obtain ⟨⟨⟨-, ha⟩, hs⟩, hn⟩ := hc
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ptr _ (by simp) ha
      · exact ptr _ (by simp) hs
      · exact scE_memcpyLen (ite_ok_ite hn)
    | [], hc, _ | [_], hc, _ | [_, _], hc, _ | _ :: _ :: _ :: _ :: _, hc, _ =>
      simp [checkNode, reject_ne] at hc
  all_goals
    simp only [checkNode, rej_append, isEmpty_append, Slice.checkArgs] at hc
    exact gen hc.2

mutual
/-- **`scE` of an expression the slice checks**, whose locals are in `B`. -/
theorem scE_of {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (e : Expr) {B : List String} {d rd : Bool}, (∀ x ∈ Typed.exprLocals e, x ∈ B) →
    (checkExpr es e d true rd).rejections.isEmpty = true → scE es B e = true
  | .mk n ty c loc, _, _, _, hl, hc => by
    simp only [scE]
    by_cases hfc : ∃ v, n = .floatConst v
    · obtain ⟨v, rfl⟩ := hfc; simp [scN]
    · exact scN_of n ty c loc hl (checkNode_of hc fun v h => hfc ⟨v, h⟩) (forbidden_none hc fun v h => hfc ⟨v, h⟩)

theorem scN_of {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (n : ExprNode) (ty : QualType) (_c : ValueCat) (loc : SrcPos) {B : List String} {rd : Bool},
    (∀ x ∈ Typed.nodeLocals n, x ∈ B) → (checkNode es loc ty rd n true).rejections.isEmpty = true →
      Slice.ExprNode.forbidden? n = none → scN es B n = true
  | .var (.local x), _, _, _, _, _, hl, _ => fun _ => by simp [scN, hl x (by simp [Typed.nodeLocals])]
  | .conv k e cf fe _, ty, _, loc, B, _, hl, hc => by
    intro hfo; clear hfo
    simp only [Typed.nodeLocals] at hl
    simp only [scN, Bool.and_eq_true]
    have hD := scDerefIn (es := es) e (B := B)
    cases k
    case toVoid =>
      simp only [checkNode, rej_append, isEmpty_append] at hc
      exact ⟨rfl, scE_of e hl hc.2⟩
    case functionDecay =>
      simp only [checkNode, rej_append, isEmpty_append] at hc
      refine ⟨rfl, ?_⟩
      obtain ⟨en, et, ec, el⟩ := e
      have hd := hc.2
      simp only [scE]
      cases en
      case var v =>
        rcases v with x | ⟨f, _ | n⟩
        · simp [Slice.checkFnDesignator, reject_ne] at hd
        · simp [scN]
        · simp [Slice.checkFnDesignator, reject_ne] at hd
      case deref p sb =>
        simp only [Slice.checkFnDesignator] at hd
        simp only [Typed.exprLocals, Typed.nodeLocals] at hl
        simp only [scN]
        exact hD p sb rfl hl hd
      all_goals simp [Slice.checkFnDesignator, reject_ne] at hd
    all_goals
      simp only [checkNode, rej_append, isEmpty_append] at hc
      exact ⟨convOk_of hc.1.2, scE_of e hl hc.2⟩
  | .unary _ _ e, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals] at hl
    simp only [scN]; exact scE_of e hl hc.2
  | .logNot e, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode] at hc
    simp only [Typed.nodeLocals] at hl
    simp only [scN]; exact scE_of e hl hc
  | .addrOf e, _, _, _, B, _, hl, hc => by
    intro hfo; clear hfo
    simp only [Typed.nodeLocals] at hl
    simp only [scN]
    have hD := scDerefIn (es := es) e (B := B)
    simp only [checkNode] at hc
    split at hc
    · -- `&f`, `&*fp` (fn-ptr F3b-i): a function designator, as for its decay.
      rename_i hfun; clear hfun
      simp only [rej_append, isEmpty_append] at hc
      obtain ⟨en, et, ec, el⟩ := e
      have hd := hc.2
      simp only [scE]
      cases en
      case var v =>
        rcases v with x | ⟨f, _ | n⟩
        · simp [Slice.checkFnDesignator, reject_ne] at hd
        · simp [scN]
        · simp [Slice.checkFnDesignator, reject_ne] at hd
      case deref p sb =>
        simp only [Slice.checkFnDesignator] at hd
        simp only [Typed.exprLocals, Typed.nodeLocals] at hl
        simp only [scN]
        exact hD p sb rfl hl hd
      all_goals simp [Slice.checkFnDesignator, reject_ne] at hd
    · simp only [rej_append, isEmpty_append] at hc
      exact scE_of e hl hc.2
  | .incDec _ _ e _ _ _, _, _, _, _, _, hl, hc | .ptrIncDec _ _ e _, _, _, _, _, _, hl, hc
  | .deref e _, _, _, _, _, _, hl, hc | .member e _ _, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals] at hl
    simp only [scN]; exact scE_of e hl hc.2
  | .arith _ _ a b _, _, _, _, _, _, hl, hc | .cmp _ _ a b _, _, _, _, _, _, hl, hc
  | .compoundAssign _ _ a b _ _ _ _, _, _, _, _, _, hl, hc | .comma a b, _, _, _, _, _, hl, hc
  | .ptrAdd a b _ _, _, _, _, _, _, hl, hc | .ptrCompoundAssign a b _ _, _, _, _, _, _, hl, hc
  | .ptrDiff a b _, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true]
    exact ⟨scE_of a (fun x h => hl x (.inl h)) hc.1.2, scE_of b (fun x h => hl x (.inr h)) hc.2⟩
  | .assign a b, _, _, _, B, _, hl, hc => by
    intro hfo; clear hfo
    simp only [Typed.nodeLocals, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true]
    have hI := scConvIn (es := es) b (B := B)
    rw [checkNode.eq_def] at hc
    dsimp only at hc
    split at hc
    · obtain ⟨bn, bty, bc, bl⟩ := b
      cases bn
      case conv ck e cf fe rp =>
        cases ck
        case lvalue =>
          dsimp only at hc
          split at hc
          · simp only [rej_append, isEmpty_append] at hc
            refine ⟨scE_of a (fun x h => hl x (.inl h)) hc.1, ?_⟩
            simp only [scE, scN, Bool.and_eq_true]
            exact ⟨rfl, hI .lvalue e cf fe _ rfl
              (fun x h => hl x (.inr (by simpa [Typed.exprLocals, Typed.nodeLocals] using h))) hc.2⟩
          · simp [reject_ne] at hc
        all_goals simp [reject_ne] at hc
      all_goals simp [reject_ne] at hc
    · simp only [rej_append, isEmpty_append] at hc
      exact ⟨scE_of a (fun x h => hl x (.inl h)) hc.1, scE_of b (fun x h => hl x (.inr h)) hc.2⟩
  | .logAnd a b, _, _, _, _, _, hl, hc | .logOr a b, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true]
    exact ⟨scE_of a (fun x h => hl x (.inl h)) hc.1, scE_of b (fun x h => hl x (.inr h)) hc.2⟩
  | .cond x a b, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true]
    exact ⟨⟨scE_of x (fun y h => hl y (.inl (.inl h))) hc.1.1, scE_of a (fun y h => hl y (.inl (.inr h))) hc.1.2⟩,
      scE_of b (fun y h => hl y (.inr h)) hc.2⟩
  | .call fn ⟨args⟩ fty _, _, _, loc, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append, Slice.checkArgs] at hc
    simp only [Typed.nodeLocals, Typed.exprArrLocals, List.mem_append] at hl
    simp only [scN, scArgs, Bool.and_eq_true, scList_iff]
    refine ⟨?_, fun a ha => scMem_of args a ha (fun x h => hl x (.inr (exprListLocals_mem ha x h))) false
      (checkExprList_mem hc.2 a ha)⟩
    have h2 := hc.1.2
    cases hd : Slice.calleeDirect fn
    · rw [hd] at h2
      simp only [Bool.false_eq_true, ite_false] at h2
      exact scE_of fn (fun x h => hl x (.inl h)) h2
    · obtain ⟨f, x, t, c, l, cf, fe, rp, t', c', l', rfl⟩ := Lower.SliceRefs.calleeDirect_inv hd
      rfl
  | .builtin _ ⟨args⟩ _ _, _, _, _, _, _, hl, hc => fun _ =>
    scN_builtin hc (by simpa [Typed.nodeLocals, Typed.exprArrLocals] using hl) (scMem_of args) (scInners args)
  | .var (.global _ _), _, _, _, _, _, _, _ | .intConst _, _, _, _, _, _, _, _ | .floatConst _, _, _, _, _, _, _, _
  | .complexConst .., _, _, _, _, _, _, _ | .stringLit _, _, _, _, _, _, _, _ | .sizeofType .., _, _, _, _, _, _, _
  | .alignofType .., _, _, _, _, _, _, _
  | .complexPart .., _, _, _, _, _, _, _ | .intPtrAddAssign .., _, _, _, _, _, _, _
  | .compoundLit .., _, _, _, _, _, _, _ | .stmtExpr .., _, _, _, _, _, _, _
  | .atomicFence _, _, _, _, _, _, _, _ | .atomicSignalFence _, _, _, _, _, _, _, _ => fun _ => by simp [scN]
  -- The atomic operations and the bit-field designators: refused
  -- (`ExprNode.forbidden?`).
  | .atomicLoad .., _, _, _, _, _, _, _ | .atomicStore .., _, _, _, _, _, _, _
  | .atomicExchange .., _, _, _, _, _, _, _ | .atomicRMW .., _, _, _, _, _, _, _
  | .atomicCompareExchange .., _, _, _, _, _, _, _ | .bitField .., _, _, _, _, _, _, _ => by
    intro hf; simp [Slice.ExprNode.forbidden?] at hf
  | .vaArg e, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode] at hc
    simp only [Typed.nodeLocals] at hl
    simp only [scN]; exact scE_of e hl hc
  -- The VLA nodes (refused by `checkExpr`, `slice.vla`): their operands.
  | .vlaSizeof _ e, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode] at hc
    simp only [Typed.nodeLocals] at hl
    simp only [scN]; exact scE_of e hl hc
  | .vlaBoundExpr x a b, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals, List.mem_cons, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl x (.inl rfl), scE_of a (fun y h => hl y (.inr (.inl h))) hc.1⟩,
      scE_of b (fun y h => hl y (.inr (.inr h))) hc.2⟩
  | .vmPtrIncDec _ _ a b, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true]
    exact ⟨scE_of a (fun x h => hl x (.inl h)) hc.1, scE_of b (fun x h => hl x (.inr h)) hc.2⟩
  | .vmPtrAdd a b c _, _, _, _, _, _, hl, hc | .vmPtrDiff a b c, _, _, _, _, _, hl, hc
  | .vmPtrCompoundAssign a b c _, _, _, _, _, _, hl, hc => by
    intro hfo; clear hfo
    simp only [checkNode, rej_append, isEmpty_append] at hc
    simp only [Typed.nodeLocals, List.mem_append] at hl
    simp only [scN, Bool.and_eq_true]
    exact ⟨⟨scE_of a (fun y h => hl y (.inl (.inl h))) hc.1.1, scE_of b (fun y h => hl y (.inl (.inr h))) hc.1.2⟩,
      scE_of c (fun y h => hl y (.inr h)) hc.2⟩

theorem scMem_of {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (xs : List Expr) {B : List String}, ∀ a ∈ xs, (∀ x ∈ Typed.exprLocals a, x ∈ B) →
    ∀ d, (checkExpr es a d true).rejections.isEmpty = true → scE es B a = true
  | [], _, _, h => by cases h
  | e :: xs, _, a, h =>
    (List.mem_cons.1 h).elim (fun h' => h' ▸ fun hl _ hc => scE_of e hl hc)
      (fun h' => scMem_of xs a h')

theorem scInners {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (xs : List Expr) {B : List String}, ∀ a ∈ xs, ∀ k p f g rp, a.node = .conv k p f g rp →
    (∀ x ∈ Typed.exprLocals p, x ∈ B) → (checkExpr es p false true).rejections.isEmpty = true → scE es B p = true
  | [], _, _, h => by cases h
  | .mk n _ _ _ :: xs, _, a, h =>
    (List.mem_cons.1 h).elim (fun h' => by subst h'; exact scInner n) (fun h' => scInners xs a h')

theorem scInner {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (n : ExprNode) {B : List String}, ∀ k p f g rp, n = .conv k p f g rp →
    (∀ x ∈ Typed.exprLocals p, x ∈ B) → (checkExpr es p false true).rejections.isEmpty = true → scE es B p = true
  | .conv _ p _ _ _, _, _, _, _, _, _, h => by cases h; exact fun hl hc => scE_of p hl hc
  | .var _, _, _, _, _, _, _, h | .intConst _, _, _, _, _, _, _, h | .floatConst _, _, _, _, _, _, _, h
  | .complexConst .., _, _, _, _, _, _, h | .stringLit _, _, _, _, _, _, _, h | .sizeofType .., _, _, _, _, _, _, h
  | .alignofType .., _, _, _, _, _, _, h | .vlaSizeof .., _, _, _, _, _, _, h | .unary .., _, _, _, _, _, _, h
  | .logNot _, _, _, _, _, _, _, h | .arith .., _, _, _, _, _, _, h | .cmp .., _, _, _, _, _, _, h
  | .ptrAdd .., _, _, _, _, _, _, h | .ptrDiff .., _, _, _, _, _, _, h | .vmPtrAdd .., _, _, _, _, _, _, h
  | .vmPtrDiff .., _, _, _, _, _, _, h | .logAnd .., _, _, _, _, _, _, h | .logOr .., _, _, _, _, _, _, h
  | .cond .., _, _, _, _, _, _, h | .comma .., _, _, _, _, _, _, h | .deref .., _, _, _, _, _, _, h
  | .addrOf _, _, _, _, _, _, _, h | .member .., _, _, _, _, _, _, h | .bitField .., _, _, _, _, _, _, h
  | .complexPart .., _, _, _, _, _, _, h | .assign .., _, _, _, _, _, _, h | .compoundAssign .., _, _, _, _, _, _, h
  | .ptrCompoundAssign .., _, _, _, _, _, _, h | .intPtrAddAssign .., _, _, _, _, _, _, h | .incDec .., _, _, _, _, _, _, h
  | .ptrIncDec .., _, _, _, _, _, _, h | .call .., _, _, _, _, _, _, h | .builtin .., _, _, _, _, _, _, h
  | .vaArg _, _, _, _, _, _, _, h | .compoundLit .., _, _, _, _, _, _, h | .stmtExpr .., _, _, _, _, _, _, h
  | .atomicLoad .., _, _, _, _, _, _, h | .atomicStore .., _, _, _, _, _, _, h | .atomicExchange .., _, _, _, _, _, _, h
  | .atomicRMW .., _, _, _, _, _, _, h | .atomicCompareExchange .., _, _, _, _, _, _, h
  | .atomicFence _, _, _, _, _, _, _, h | .atomicSignalFence _, _, _, _, _, _, _, h
  | .vlaBoundExpr .., _, _, _, _, _, _, h => by cases h

/-- The operand of the lvalue conversion a structure assignment's right
operand is (`Typed.aggAssignOk`). -/
theorem scConvIn {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (x : Expr) {B : List String}, ∀ k p f g rp, x.node = .conv k p f g rp →
    (∀ x ∈ Typed.exprLocals p, x ∈ B) → (checkExpr es p false true).rejections.isEmpty = true → scE es B p = true
  | .mk n _ _ _ => scInner n

/-- The operand of the dereference a function designator may be
(`Slice.checkFnDesignator`). -/
theorem scDerefIn {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (x : Expr) {B : List String}, ∀ p sb, x.node = .deref p sb →
    (∀ x ∈ Typed.exprLocals p, x ∈ B) → (checkExpr es p false true).rejections.isEmpty = true → scE es B p = true
  | .mk n _ _ _ => scDerefN n

theorem scDerefN {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (n : ExprNode) {B : List String}, ∀ p sb, n = .deref p sb →
    (∀ x ∈ Typed.exprLocals p, x ∈ B) → (checkExpr es p false true).rejections.isEmpty = true → scE es B p = true
  | .deref p _, _, _, _, h => by
    cases h
    exact fun hl hc => scE_of p hl hc
  | .conv .., _, _, _, h | .var _, _, _, _, h | .intConst _, _, _, _, h | .floatConst _, _, _, _, h
  | .complexConst .., _, _, _, h | .stringLit _, _, _, _, h | .sizeofType .., _, _, _, h
  | .alignofType .., _, _, _, h | .vlaSizeof .., _, _, _, h | .unary .., _, _, _, h
  | .logNot _, _, _, _, h | .arith .., _, _, _, h | .cmp .., _, _, _, h
  | .ptrAdd .., _, _, _, h | .ptrDiff .., _, _, _, h | .vmPtrAdd .., _, _, _, h
  | .vmPtrDiff .., _, _, _, h | .logAnd .., _, _, _, h | .logOr .., _, _, _, h
  | .cond .., _, _, _, h | .comma .., _, _, _, h
  | .addrOf _, _, _, _, h | .member .., _, _, _, h | .bitField .., _, _, _, h
  | .complexPart .., _, _, _, h | .assign .., _, _, _, h | .compoundAssign .., _, _, _, h
  | .ptrCompoundAssign .., _, _, _, h | .intPtrAddAssign .., _, _, _, h | .incDec .., _, _, _, h
  | .ptrIncDec .., _, _, _, h | .call .., _, _, _, h | .builtin .., _, _, _, h
  | .vaArg _, _, _, _, h | .compoundLit .., _, _, _, h | .stmtExpr .., _, _, _, h
  | .atomicLoad .., _, _, _, h | .atomicStore .., _, _, _, h | .atomicExchange .., _, _, _, h
  | .atomicRMW .., _, _, _, h | .atomicCompareExchange .., _, _, _, h
  | .atomicFence _, _, _, _, h | .atomicSignalFence _, _, _, _, h
  | .vlaBoundExpr .., _, _, _, h => by cases h
end

/-- The operand of a `return x;` of a structure returned in memory
(`Slice.retMemOperand`): `x`, in scope. -/
theorem scE_retMem {es : Array LeanCFrontend.Ast.EnumInfo} {e : Expr} {B : List String} (h : Slice.retMemOperand e = true)
    (hl : ∀ x ∈ Typed.exprLocals e, x ∈ B) : scE es B e = true := by
  unfold Slice.retMemOperand at h
  split at h
  · simp_all [scE, scN, convOk, Typed.intConv, Typed.exprLocals, Typed.nodeLocals]
  · cases h

theorem locals_of {A B : List String} {e : Expr} (h : Typed.exprScoped A e = true) (hAB : ∀ x ∈ A, x ∈ B) :
    ∀ x ∈ Typed.exprLocals e, x ∈ B := by
  simp only [Typed.exprScoped, List.all_eq_true, decide_eq_true_eq] at h
  exact fun x hx => hAB x (h x hx)

mutual
/-- **`scS` of a statement the slice checks whose locals are in scope**
(`Typed.stmtScoped`), for a scope `B` that holds `A`. -/
theorem scS_of {es : Array LeanCFrontend.Ast.EnumInfo} {mr : Bool} : ∀ (s : Stmt) {A B : List String} {loc : SrcPos}, Typed.stmtScoped A s = true →
    (∀ x ∈ A, x ∈ B) → (Slice.checkStmt es loc s true mr).rejections.isEmpty = true → scS es B s = true
  | .expr e, _, _, _, h, hAB, hc => by
    rw [Slice.checkStmt] at hc
    rw [Typed.stmtScoped] at h
    rw [scS]
    split
    · next body hv =>
      split at hc
      · next body' hv' =>
        rw [hv] at hv'; cases hv'
        split at h
        · next body'' hv'' =>
          rw [hv] at hv''; cases hv''
          simp only [rej_append, isEmpty_append] at hc
          obtain ⟨ss⟩ := body
          rw [Slice.checkStmts] at hc
          rw [Typed.stmtArrScoped] at h
          rw [scSs]
          exact scSL_of ss h hAB hc.2
        · next hn => rw [hv] at hn; cases hn
      · next hn => rw [hv] at hn; cases hn
    · next hv =>
      split at hc
      · next body hv' => rw [hv] at hv'; cases hv'
      · split at h
        · next body hv' => rw [hv] at hv'; cases hv'
        · simp only [rej_append, isEmpty_append] at hc
          exact scE_of e (locals_of h hAB) hc.2
  | .init x steps, _, _, loc, h, hAB, hc => by
    simp only [Typed.stmtScoped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    replace hc := hc.1.1
    rw [← Array.foldl_toList] at hc
    have hcs := (Lower.SliceCheck.foldl_empty (fun acc st => acc ++ Slice.checkInitStep es loc st true)
      (fun st => (Slice.checkInitStep es loc st true).rejections) (fun _ _ => rej_append _ _) _ _ hc).2
    simp only [scS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hAB x h.1, fun st hst => ?_⟩
    cases st with
    | store _ v =>
      have h2 := h.2 _ hst
      have h3 := hcs _ hst
      simp only [Slice.checkInitStep, rej_append, isEmpty_append] at h3
      simp only [scStep]
      exact scE_of v (locals_of h2 hAB) h3.2
    | zero _ => rfl
    | string _ _ _ => rfl
  | .block xs ⟨ss⟩, _, _, _, h, hAB, hc => by
    simp only [Typed.stmtScoped, Typed.stmtArrScoped] at h
    simp only [Slice.checkStmt, Slice.checkStmts] at hc
    simp only [scS, scSs]
    refine (scSL_of ss h (fun x hx => ?_) hc :)
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_right _ (hAB x hx)
    · exact List.mem_append_left _ hx
  | .ite c t e, _, _, _, h, hAB, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Typed.stmtScoped, Bool.and_eq_true] at h
    simp only [scS, Bool.and_eq_true]
    exact ⟨⟨scE_of c (locals_of h.1.1 hAB) hc.1.1, (scS_of t h.1.2 hAB hc.1.2 :)⟩, (scS_of e h.2 hAB hc.2 :)⟩
  | .while c b, _, _, _, h, hAB, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Typed.stmtScoped, Bool.and_eq_true] at h
    simp only [scS, Bool.and_eq_true]
    exact ⟨scE_of c (locals_of h.1 hAB) hc.1, (scS_of b h.2 hAB hc.2 :)⟩
  | .doWhile b c, _, _, _, h, hAB, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Typed.stmtScoped, Bool.and_eq_true] at h
    simp only [scS, Bool.and_eq_true]
    exact ⟨scE_of c (locals_of h.1 hAB) hc.2, (scS_of b h.2 hAB hc.1 :)⟩
  | .for c st b _, _, _, _, h, hAB, hc => by
    rw [Slice.checkStmt.eq_def] at hc
    simp only [rej_append, isEmpty_append] at hc
    rw [Typed.stmtScoped.eq_def] at h
    simp only [Bool.and_eq_true] at h
    rw [scS.eq_def]
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, (scS_of b h.2 hAB hc.2 :)⟩
    · cases c with
      | none => rfl
      | some c => exact scE_of c (locals_of h.1.1 hAB) hc.1.1
    · cases st with
      | none => rfl
      | some e =>
        simp only [rej_append, isEmpty_append] at hc
        exact scE_of e (locals_of h.1.2 hAB) hc.1.2.2
  | .switch e b, _, _, _, h, hAB, hc => by
    simp only [Slice.checkStmt, rej_append, isEmpty_append] at hc
    simp only [Typed.stmtScoped, Bool.and_eq_true] at h
    simp only [scS, Bool.and_eq_true]
    exact ⟨scE_of e (locals_of h.1 hAB) hc.1.1, (scS_of b h.2 hAB hc.1.2 :)⟩
  | .case _ _ b, _, _, _, h, hAB, hc | .default b, _, _, _, h, hAB, hc | .label _ b, _, _, _, h, hAB, hc => by
    simp only [Slice.checkStmt] at hc
    simp only [Typed.stmtScoped] at h
    simp only [scS]; exact (scS_of b h hAB hc :)
  | .ret (some e), _, _, _, h, hAB, hc => by
    rw [Slice.checkStmt] at hc
    simp only [Typed.stmtScoped] at h
    simp only [scS]
    split at hc
    · rename_i hmo
      exact scE_retMem (Bool.and_eq_true _ _ ▸ hmo).2 (locals_of h hAB)
    simp only [rej_append, isEmpty_append] at hc
    exact scE_of e (locals_of h hAB) hc.2
  | .ret none, _, _, _, _, _, _ | .null, _, _, _, _, _, _ | .break, _, _, _, _, _, _
  | .continue, _, _, _, _, _, _ | .goto _, _, _, _, _, _, _ | .vmStatic .., _, _, _, _, _, _
  | .asm .., _, _, _, _, _, _ | .pragma _, _, _, _, _, _, _ | .computedGoto _, _, _, _, _, _, _ => by simp [scS]
  -- Without its `vla` flag, `Typed.stmtScoped` refuses the VLA statements.
  | .vlaBound .., _, _, _, h, _, _ | .vlaAlloc .., _, _, _, h, _, _ | .vlaFree _, _, _, _, h, _, _
  | .vlaExit .., _, _, _, h, _, _ | .vmDecl _, _, _, _, h, _, _ => by simp [Typed.stmtScoped] at h
  termination_by s => sizeOf s
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have := VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf ‹_›
         simp_wf
         simp only [Array.mk.sizeOf_spec, Stmt.expr.sizeOf_spec] at this ⊢
         omega)

theorem scSL_of {es : Array LeanCFrontend.Ast.EnumInfo} {mr : Bool} : ∀ (ss : List Stmt) {A B : List String} {loc : SrcPos}, Typed.stmtListScoped A ss = true →
    (∀ x ∈ A, x ∈ B) → (Slice.checkStmtList es loc ss true mr).rejections.isEmpty = true → scSL es B ss = true
  | [], _, _, _, _, _, _ => by rw [scSL]
  | s :: ss, _, _, _, h, hAB, hc => by
    simp only [Slice.checkStmtList, rej_append, isEmpty_append] at hc
    simp only [Typed.stmtListScoped, Bool.and_eq_true] at h
    simp only [scSL, Bool.and_eq_true]
    exact ⟨(scS_of s h.1 hAB hc.1 :), (scSL_of ss h.2 (fun x hx => List.mem_append_right _ (hAB x hx)) hc.2 :)⟩
  termination_by ss => sizeOf ss
end

/-- **`Scoped` from `Typed` and the slice.** -/
theorem scoped_of_typed {p : Program} (ht : Typed p) (hs : Slice.InSlice p) : Progress.Scoped p := by
  have ht' := ht
  unfold Typed Typed.check Typed.checkAt at ht'
  simp only [Bool.and_eq_true, List.all_eq_true] at ht'
  have hfs := ht'.1.2
  unfold Progress.Scoped Progress.Scoped.check
  simp only [List.all_eq_true]
  intro f hf
  cases hb : f.body with
  | none => rfl
  | some b =>
    have hfn := hfs f hf
    rw [hb] at hfn
    simp only at hfn
    unfold Typed.func at hfn
    simp only [Bool.and_eq_true] at hfn
    have hcf := (Lower.SliceCheck.check_functionAt' (fl := true) hs hf (by simp [hb])).1
    unfold Slice.checkFunction at hcf
    simp only [rej_append, isEmpty_append, hb] at hcf
    exact scS_of b.body hfn.1.1.2 (fun x hx => hx) hcf.2.1.2

/-- **`Scoped` from `WellTyped` and the slice.** -/
theorem scoped_of_wt {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : Slice.InSlice p) :
    Progress.Scoped p :=
  scoped_of_typed (typed_of hw hs) hs

end VerifiedCC.Proof.WellTyped
