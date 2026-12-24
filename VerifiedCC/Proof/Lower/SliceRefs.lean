/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SliceFactsCheck
import VerifiedCC.Proof.StmtExprView

/-!
# The first slice's references cover the symbols a unit uses

`Slice.checkAt fl` checks a declaration the unit does not define when its own
references (`Result.refs`, collected while checking the definitions)
name it. Where the definitions are accepted, those references include
every symbol the C semantics counts as used (`C.usedSyms`): `RC r l`
says that if `r` has no rejection, every symbol of `l` is among `r`'s
references. So every bodyless function the unit uses passes
`checkFunction` (`used_decl_checked`), and its type is prototyped. Each
holds at either flag `fl` of the slice (`InSliceAt fl`; `InSlice` is
`InSliceAt true`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Lower.SliceRefs

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Frontend.Slice
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append)

/-- If `r` has no rejection, the symbols `l` are among its references. -/
def RC (r : Result) (l : List String) : Prop := r.rejections.isEmpty = true → ∀ s ∈ l, s ∈ r.refs

theorem RC.nil (r : Result) : RC r [] := fun _ _ h => nomatch h

theorem RC.app {a b : Result} {la lb : List String} (ha : RC a la) (hb : RC b lb) : RC (a ++ b) (la ++ lb) := by
  intro h s hs
  rw [rej_append, isEmpty_append] at h
  show s ∈ a.refs ++ b.refs
  rcases List.mem_append.1 hs with hs | hs
  · exact Array.mem_append_left _ (ha h.1 s hs)
  · exact Array.mem_append_right _ (hb h.2 s hs)

theorem RC.skip {a b : Result} {l : List String} (hb : RC b l) : RC (a ++ b) l := by
  have := RC.app (RC.nil a) hb; simpa using this

theorem RC.skipR {a b : Result} {l : List String} (ha : RC a l) : RC (a ++ b) l := by
  have := RC.app ha (RC.nil b); simpa using this

theorem RC.sub {r : Result} {l l' : List String} (h : RC r l) (hs : ∀ s ∈ l', s ∈ l) : RC r l' :=
  fun hr s h' => h hr s (hs s h')

theorem RC.reject {id : String} {loc : SrcPos} {msg : String} (l : List String) : RC (reject id loc msg) l :=
  fun h => nomatch h

theorem RC.rejectApp {id : String} {loc : SrcPos} {msg : String} {a : Result} (l : List String) :
    RC (Slice.reject id loc msg ++ a) l :=
  fun h => by rw [VerifiedCC.Proof.Lower.SliceCheck.reject_append_ne] at h; cases h

theorem RC.refer (s : String) : RC (refer s) [s] := by
  intro _ x hx; rw [List.mem_singleton] at hx; subst hx; exact Array.mem_singleton.2 rfl

theorem RC.foldl {α : Type} (f : α → Result) (g : α → List String) (hf : ∀ x, RC (f x) (g x)) :
    ∀ (l : List α) (a : Result) (la : List String), RC a la →
      RC (l.foldl (fun acc x => acc ++ f x) a) (la ++ l.flatMap g)
  | [], a, la, ha => by simpa using ha
  | x :: l, a, la, ha => by
    have := RC.foldl f g hf l (a ++ f x) (la ++ g x) (ha.app (hf x))
    simpa [List.flatMap_cons, List.append_assoc] using this

/-- An expression of a form or type outside the slice is rejected, at
either flag `fl`. -/
theorem rc_mk {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d fl rd : Bool} {l : List String}
    (hv : ∀ x, n ≠ .var x) (hfc : ∀ v, n ≠ .floatConst v)
    (h : Slice.ExprNode.forbidden? n = none → RC (checkNode es loc ty rd n fl) l) :
    RC (checkExpr es (.mk n ty c loc) d fl rd) l := by
  cases fl with
  | false =>
    unfold checkExpr
    cases hf : Slice.ExprNode.forbidden? n with
    | some msg => exact RC.rejectApp l
    | none =>
      simp only
      split
      all_goals first
        | exact RC.skip (h hf)
        | exact h hf
        | split
          · exact h hf
          · exact RC.reject _
        | split
          · exact h hf
          · split
            · split
              · exact h hf
              · exact RC.reject _
            · next hc _ =>
              intro hr
              unfold checkTy at hr
              split at hr
              · next t ht => simp [ht] at hc
              · split at hr <;> (rw [rej_append] at hr; simp [reject] at hr)
  | true =>
    unfold checkExpr
    split
    · next v => exact absurd rfl (hfc v)
    · cases hf : Slice.ExprNode.forbidden? n with
      | some msg => exact RC.rejectApp l
      | none =>
        simp only
        split
        all_goals first
          | exact RC.skip (h hf)
          | exact h hf
          | split
            · exact h hf
            · exact RC.reject _
          | split
            · exact h hf
            · split
              · split
                · exact h hf
                · exact RC.reject _
              · next hc _ =>
                intro hr
                rw [rej_append, isEmpty_append] at hr
                replace hr := hr.1
                unfold checkTy at hr
                split at hr
                · next t ht => simp [ht] at hc
                · split at hr
                  · simp [reject] at hr
                  · split at hr
                    · split at hr
                      · next hs => simp [hs] at hc
                      · simp [reject] at hr
                    · simp [reject] at hr

/-- The size of `__builtin_memcpy` names no symbol. -/
theorem memcpyLen_refs {es : Array EnumInfo} {k : Expr} {v : Int} (h : memcpyLen? es k = some v) : C.exprRefs k = [] := by
  obtain ⟨nd, ty, c, l⟩ := k
  rcases (memcpyLen_shape h).2 with rfl | ⟨t, n, e, rfl, -⟩ | ⟨k, ity, ic, il, cf, fe, rp, rfl, -⟩ <;>
    simp [C.exprRefs, C.nodeRefs]

theorem memcpy_rc {es : Array LeanCFrontend.Ast.EnumInfo} {nm : String} {fe fl : Bool} {loc : SrcPos} {ty : QualType} {a b k : Expr}
    (ha : RC (checkMemcpyPtr es loc a fl) (C.exprRefs a)) (hb : RC (checkMemcpyPtr es loc b fl) (C.exprRefs b)) {rd : Bool} :
    RC (checkNode es loc ty rd (.builtin .memcpy ⟨[a, b, k]⟩ nm fe) fl) (C.nodeRefs (.builtin .memcpy ⟨[a, b, k]⟩ nm fe)) := by
  simp only [checkNode, C.nodeRefs, C.exprArrRefs, C.exprListRefs, List.append_nil]
  have hl : RC (if (memcpyLen? es k).isSome = true then ok else
      if (match k.node with | .sizeofType _ _ true | .alignofType _ _ true => true | _ => false) then
        reject "slice.vla" k.loc
          "a sizeof or alignof whose operand, which the frontend drops, had a variable length array declarator's size expression or a variably modified typeof operand (erasedVM) is outside the slice"
      else reject "slice.expr" loc
        "the size of __builtin_memcpy must be an integer literal (possibly cast) or a sizeof, from 0 to 4096, and a converted literal must have an integer type of the slice (an enumerated one of the slice included), not volatile; other constant expressions, such as 1 + 1, are refused")
      (C.exprRefs k) := by
    split
    · rename_i hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
      rw [memcpyLen_refs hv]; exact RC.nil _
    · split <;> (simp only [Bool.false_eq_true, ↓reduceIte]; exact RC.reject _)
  refine RC.sub (((RC.skip ha).app hb).app hl) ?_
  intro s h; simpa [List.append_assoc] using h

/-- A decay's operand that is no dereference refers to what it names
(`checkFnDesignator`). -/
theorem fnDesig_rc {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) (e : Expr) (fl : Bool)
    (hd : ∀ p sb t c l, e ≠ .mk (.deref p sb) t c l) :
    RC (checkFnDesignator es loc e fl) (C.exprRefs e) := by
  unfold checkFnDesignator
  split
  · exact RC.sub (RC.refer _) (by simp [C.nodeRefs, C.exprRefs])
  · exact RC.reject _
  · exact absurd rfl (hd _ _ _ _ _)
  · exact RC.reject _

mutual
theorem expr_rc {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (e : Expr) {d fl rd : Bool}, RC (checkExpr es e d fl rd) (C.exprRefs e)
  | .mk n ty c loc, d, fl, rd => node_rc n ty c loc d fl rd

theorem node_rc {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (n : ExprNode) (ty : QualType) (c : ValueCat) (loc : SrcPos) (d fl rd : Bool),
    RC (checkExpr es (.mk n ty c loc) d fl rd) (C.nodeRefs n)
  | .var (.global s), ty, c, loc, _, fl, _ => by
    cases fl <;> (unfold checkExpr; exact RC.skip (RC.refer s))
  | .var (.local _), ty, c, loc, _, _, _ => RC.nil _
  | .intConst _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.nil _
  | .floatConst _, _, _, _, _, _, _ => RC.nil _
  | .stringLit _, _, _, _, _, _, _ => RC.nil _
  | .conv k (.mk n t c' l') _ _ _, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    cases k
    case functionDecay =>
      simp only [checkNode]
      refine RC.skip ?_
      cases n
      case deref p sb _ =>
        simp only [checkFnDesignator]
        exact RC.sub (expr_rc p (fl := fl)) (by simp [C.nodeRefs, C.exprRefs])
      all_goals exact RC.sub (fnDesig_rc _ _ _ (fun _ _ _ _ _ h => by cases h)) (by simp [C.nodeRefs])
    all_goals simp only [checkNode]; exact RC.skip (expr_rc _)
  | .unary _ k e, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    cases fl <;> exact RC.skip (expr_rc e)
  | .logNot e, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => expr_rc e
  | .arith _ k a b _, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    cases fl <;> exact RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .cmp _ k a b _, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    cases fl <;> exact RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .ptrAdd a b _ _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .ptrDiff a b _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .logAnd a b, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.app (expr_rc a) (expr_rc b)
  | .logOr a b, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.app (expr_rc a) (expr_rc b)
  | .comma a b, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .assign a b, ty, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    rw [checkNode.eq_def]; dsimp only
    split
    · split
      · split
        · rename_i e _ _ _ _ _ _ _ _
          simpa [C.exprRefs, C.nodeRefs] using RC.app (expr_rc a) (expr_rc e)
        · exact RC.reject _
      · exact RC.reject _
    · exact RC.app (expr_rc a) (expr_rc b)
  | .cond a b d, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ =>
    RC.app (RC.app (expr_rc a) (expr_rc b)) (expr_rc d)
  | .deref e _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.skip (expr_rc e)
  | .addrOf (.mk n t c' l'), _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    simp only [checkNode]
    split
    · -- Of a function designator (fn-ptr F3b-i), as a decay's operand.
      refine RC.skip ?_
      cases n
      case deref q sb _ _ =>
        simp only [checkFnDesignator]
        exact RC.sub (expr_rc q (fl := fl)) (by simp [C.nodeRefs, C.exprRefs])
      all_goals exact RC.sub (fnDesig_rc _ _ _ (fun _ _ _ _ _ h => by cases h)) (by simp [C.nodeRefs])
    · exact RC.skip (RC.sub (expr_rc _) (by simp [C.nodeRefs]))
  | .member e _ _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.skip (expr_rc e)
  | .bitField _ _ _, _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .compoundAssign _ k a b _ _ _ _, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    cases fl <;> exact RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .ptrCompoundAssign a b _ _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ =>
    RC.app (RC.skip (expr_rc a)) (expr_rc b)
  | .incDec _ _ a _ _ _, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    cases fl <;> exact RC.skip (expr_rc a)
  | .ptrIncDec _ _ a _, _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.skip (expr_rc a)
  | .call fn ⟨args⟩ fty _, _, _, loc, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by
    refine RC.app ?_ (list_rc args)
    cases hd : calleeDirect fn
    · simp only [Bool.false_eq_true, if_false]; exact RC.skip (expr_rc fn)
    · simp only [if_true]; exact RC.skipR (callee_rc loc fn fty ⟨args⟩ hd)
  | .builtin bi ⟨args⟩ _ _, _, _, loc, _, _, _ => rc_mk (by simp) (by simp) fun _ => by
    cases bi
    case memcpy =>
      match args with
      | [a, b, k] => exact memcpy_rc (ptr_rc loc a) (ptr_rc loc b)
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp only [checkNode]; exact RC.reject _
    all_goals exact RC.skip (list_rc args)
  | .vaArg e, _, _, _, _, fl, _ => rc_mk (by simp) (by simp) fun _ => by cases fl <;> exact expr_rc e
  | .labelAddr .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .compoundLit _ _, _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .stmtExpr _ _ _, _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .sizeofType .., _, _, _, _, _, _ | .alignofType .., _, _, _, _, _, _ => rc_mk (by simp) (by simp) fun _ => RC.nil _
  | .complexConst .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .vlaSizeof .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.rejectApp _)
  | .vmPtrAdd .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.rejectApp _)
  | .vmPtrDiff .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.rejectApp _)
  | .vlaBoundExpr .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.rejectApp _)
  | .vmPtrCompoundAssign .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.rejectApp _)
  | .vmPtrIncDec .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.rejectApp _)
  | .var (.global _ (some _)), _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .complexPart .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .intPtrAddAssign .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicLoad .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicStore .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicExchange .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicRMW .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicCompareExchange .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicFence .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)
  | .atomicSignalFence .., _, _, _, _, fl, _ => by cases fl <;> (unfold checkExpr; exact RC.reject _)

theorem calleeDirect_inv {fn : Expr} (h : calleeDirect fn = true) :
    ∃ f x t c l cf fe rp t' c' l', fn = .mk (.conv .functionDecay (.mk (.var (.global f x)) t c l) cf fe rp) t' c' l' := by
  unfold calleeDirect at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · cases h

theorem callee_rc {es : Array EnumInfo} (loc : SrcPos) (fn : Expr) (fty : FunType) (args : Array Expr) {fl : Bool}
    (hd : calleeDirect fn = true) :
    RC (checkCallee es loc fn fty args fl) (C.exprRefs fn) := by
  obtain ⟨f, x, t, c, l, cf, fe, rp, t', c', l', rfl⟩ := calleeDirect_inv hd
  cases x with
  | none => unfold checkCallee; exact RC.skipR (RC.skipR (RC.skipR (RC.refer _)))
  | some n => unfold checkCallee; exact RC.reject _

theorem ptr_rc {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) : ∀ (e : Expr) {fl : Bool}, RC (checkMemcpyPtr es loc e fl) (C.exprRefs e)
  | .mk n ty c l, fl => by
    cases n with
    | conv k e =>
      cases k with
      | pointerToPointer =>
        simp only [checkMemcpyPtr]
        split
        · exact RC.reject _
        · split
          · exact RC.reject _
          · split
            · simpa [C.exprRefs, C.nodeRefs] using expr_rc e
            · exact RC.reject _
      | _ => simp only [checkMemcpyPtr]; exact RC.reject _
    | _ => simp only [checkMemcpyPtr]; exact RC.reject _

theorem list_rc {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ (xs : List Expr) {fl : Bool}, RC (checkExprList es xs fl) (C.exprListRefs xs)
  | [], _ => RC.nil _
  | e :: xs, _ => RC.app (expr_rc e) (list_rc xs)
end

/-! ### Statements -/

/-- The symbols of an initialisation step. -/
def stepRefs : InitStep → List String
  | .store _ e => C.exprRefs e
  | _ => []

theorem stepListRefs_eq : ∀ l : List InitStep, C.stepListRefs l = l.flatMap stepRefs
  | [] => rfl
  | .store _ e :: l => by simp [C.stepListRefs, stepRefs, stepListRefs_eq l]
  | .zero _ :: l => by simp [C.stepListRefs, stepRefs, stepListRefs_eq l]
  | .string _ _ _ :: l => by simp [C.stepListRefs, stepRefs, stepListRefs_eq l]

theorem step_rc {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) {fl : Bool} : ∀ st : InitStep, RC (checkInitStep es loc st fl) (stepRefs st)
  | .store _ e => RC.skip (expr_rc e)
  | .zero _ => RC.nil _
  | .string _ _ _ => RC.nil _

theorem steps_rc {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) {fl : Bool} (steps : Array InitStep) :
    RC (steps.foldl (fun acc st => acc ++ checkInitStep es loc st fl) ok) (C.stepArrRefs steps) := by
  obtain ⟨l⟩ := steps
  rw [← Array.foldl_toList]
  have := RC.foldl (checkInitStep es loc · fl) stepRefs (step_rc loc) l ok [] (RC.nil _)
  simpa [C.stepArrRefs, stepListRefs_eq] using this

/-- The operand of a `return x;` of a result returned in memory
(`retMemOperand`) refers to no symbol. -/
theorem retMemOperand_refs {e : Expr} (h : retMemOperand e = true) : C.exprRefs e = [] := by
  unfold retMemOperand at h
  split at h
  · simp [C.exprRefs, C.nodeRefs]
  · cases h

mutual
theorem stmt_rc {es : Array LeanCFrontend.Ast.EnumInfo} {fl mr : Bool} : ∀ (loc : SrcPos) (st : Stmt), RC (checkStmt es loc st fl mr) (C.stmtRefs st)
  | _, .expr e => by
    rw [checkStmt]
    split
    · next body hv =>
      exact RC.skip (RC.sub (stmts_rc e.loc body) fun s h => by rwa [C.stmtRefs, view_refs hv] at h)
    · exact RC.skip (expr_rc e)
  | loc, .init _ steps => by rw [checkStmt]; exact RC.skipR (RC.skipR (steps_rc loc steps))
  | loc, .block _ body => by rw [checkStmt]; exact stmts_rc loc body
  | _, .ite c t e => by rw [checkStmt]; exact RC.app (RC.app (expr_rc c) (stmt_rc _ t)) (stmt_rc _ e)
  | _, .while c b => by rw [checkStmt]; exact RC.app (expr_rc c) (stmt_rc _ b)
  | _, .ret (some e) => by
    rw [checkStmt]
    split
    · rename_i h
      intro _ s hs
      rw [C.stmtRefs, C.optRefs, retMemOperand_refs (Bool.and_eq_true _ _ ▸ h).2] at hs
      exact nomatch hs
    · exact RC.skip (expr_rc e)
  | _, .ret none => by rw [checkStmt]; exact RC.nil _
  | _, .null => by rw [checkStmt]; exact RC.nil _
  | _, .doWhile b c => by rw [checkStmt]; exact RC.app (stmt_rc _ b) (expr_rc c)
  | _, .for c st b _ => by
    cases c <;> cases st <;> rw [checkStmt] <;> refine RC.app (RC.app ?_ ?_) (stmt_rc _ b) <;>
      first | exact RC.skip (expr_rc _) | exact expr_rc _ | exact RC.nil _
  | _, .switch e b => by rw [checkStmt]; exact RC.skipR (RC.app (expr_rc e) (stmt_rc _ b))
  | loc, .case _ _ s => by rw [checkStmt]; exact stmt_rc loc s
  | loc, .default s => by rw [checkStmt]; exact stmt_rc loc s
  | loc, .label _ s => by rw [checkStmt]; exact stmt_rc loc s
  | _, .goto _ => by rw [checkStmt]; exact RC.nil _
  | _, .break => by rw [checkStmt]; exact RC.nil _
  | _, .continue => by rw [checkStmt]; exact RC.nil _
  | _, .vlaExit .. => by rw [checkStmt]; exact RC.skipR (RC.skip (RC.reject _))
  | _, .vlaBound .. | _, .vlaAlloc .. => by rw [checkStmt]; exact RC.rejectApp _
  | _, .vlaFree _ | _, .vmDecl _ | _, .vmStatic ..
  | _, .asm .. | _, .pragma _ | _, .computedGoto _ => by rw [checkStmt]; exact RC.reject _
  termination_by _ st => sizeOf st
  decreasing_by all_goals first | exact Frontend.Stmt.voidStmtExpr?_sizeOf ‹_› | decreasing_tactic

theorem stmts_rc {es : Array LeanCFrontend.Ast.EnumInfo} {fl mr : Bool} : ∀ (loc : SrcPos) (ss : Array Stmt), RC (checkStmts es loc ss fl mr) (C.stmtArrRefs ss)
  | loc, ⟨ss⟩ => by rw [checkStmts]; exact stmtList_rc loc ss
  termination_by _ ss => sizeOf ss

theorem stmtList_rc {es : Array LeanCFrontend.Ast.EnumInfo} {fl mr : Bool} : ∀ (loc : SrcPos) (ss : List Stmt), RC (checkStmtList es loc ss fl mr) (C.stmtListRefs ss)
  | _, [] => by rw [checkStmtList]; exact RC.nil _
  | loc, st :: ss => by rw [checkStmtList]; exact RC.app (stmt_rc _ st) (stmtList_rc _ ss)
  termination_by _ ss => sizeOf ss
end

/-! ### Programs -/

theorem RC.foldlIf {α : Type} (c : α → Bool) (f : α → Result) (g : α → List String)
    (hf : ∀ x, c x = true → RC (f x) (g x)) :
    ∀ (l : List α) (a : Result) (la : List String), RC a la →
      RC (l.foldl (fun acc x => if c x then acc ++ f x else acc) a) (la ++ (l.filter c).flatMap g)
  | [], a, la, ha => by simpa using ha
  | x :: l, a, la, ha => by
    by_cases hc : c x = true
    · have := RC.foldlIf c f g hf l (a ++ f x) (la ++ g x) (ha.app (hf x hc))
      simpa [hc, List.filter_cons, List.flatMap_cons, List.append_assoc] using this
    · have := RC.foldlIf c f g hf l a la ha
      simpa [hc, List.filter_cons] using this

/-- The symbols the body of a function definition refers to. -/
def bodyRefs (f : FunctionDecl) : List String :=
  match f.body with
  | some b => C.stmtRefs b.body
  | none => []

/-- The symbols the initialiser of an object definition takes the address of. -/
def addrRefs : DataItem → List String
  | .addr s _ => [s]
  | _ => []

/-- The symbols the initialiser of an object definition refers to: the
addresses of its flattened form and the names of its typed form. -/
def initRefs (g : GlobalVar) : List String :=
  if g.status = .declaration then [] else match g.init with
    | some i => i.flat.toList.flatMap addrRefs ++ C.staticInitRefs i.typed
    | none => []

theorem filterMap_addr : ∀ l : List DataItem, (l.filterMap fun
      | .addr s _ => some s
      | _ => none) = l.flatMap addrRefs
  | [] => rfl
  | d :: l => by cases d <;> simp [List.filterMap_cons, addrRefs, filterMap_addr l]

theorem usedSyms_eq (p : Program) :
    C.usedSyms p = p.functions.toList.flatMap bodyRefs ++ p.globals.toList.flatMap initRefs := by
  unfold C.usedSyms bodyRefs initRefs
  congr 1
  congr 1; funext g
  by_cases h : g.status = .declaration
  · simp [h]
  · simp only [h, if_false]
    cases g.init with
    | none => rfl
    | some i => exact congrArg (· ++ C.staticInitRefs i.typed) (filterMap_addr _)

theorem function_rc {es : Array LeanCFrontend.Ast.EnumInfo} (f : FunctionDecl) {fl mr : Bool} : RC (checkFunction es f fl mr) (bodyRefs f) := by
  unfold checkFunction bodyRefs
  cases f.body with
  | none => exact RC.nil _
  | some b => exact RC.skip (RC.skipR (RC.skip (stmt_rc _ _)))

theorem dataItem_rc (d : DataItem) : RC (DataItem.refs d) (addrRefs d) := by
  cases d <;> first | exact RC.refer _ | exact RC.nil _

mutual
/-- The slice's check of a typed static initialiser refers to its names. -/
theorem staticInit_rc {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) {fl : Bool} : ∀ i : StaticInit, RC (checkStaticInit es loc i fl) (C.staticInitRefs i)
  | .scalar e => by unfold checkStaticInit C.staticInitRefs; exact RC.skipR (expr_rc e)
  | .array ⟨is⟩ => by
    unfold checkStaticInit C.staticInitRefs C.staticArrRefs; exact staticInits_rc loc is
  | .struct ⟨is⟩ => by
    unfold checkStaticInit C.staticInitRefs C.staticArrRefs; exact staticInits_rc loc is
  | .union _ i => by unfold checkStaticInit C.staticInitRefs; exact staticInit_rc loc i
  | .zero => by unfold checkStaticInit C.staticInitRefs; exact RC.nil _
  | .string _ => by unfold checkStaticInit C.staticInitRefs; exact RC.nil _

theorem staticInits_rc {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) {fl : Bool} :
    ∀ is : List StaticInit, RC (checkStaticInits es loc is fl) (C.staticListRefs is)
  | [] => by unfold checkStaticInits C.staticListRefs; exact RC.nil _
  | i :: is => by
    unfold checkStaticInits C.staticListRefs; exact RC.app (staticInit_rc loc i) (staticInits_rc loc is)
end

theorem global_rc {es : Array LeanCFrontend.Ast.EnumInfo} (g : GlobalVar) {fl : Bool} (hd : (g.status == .declaration) = false) :
    RC (checkGlobal es g fl) (initRefs g) := by
  have hd' : g.status ≠ .declaration := by intro h; rw [h] at hd; cases hd
  unfold checkGlobal initRefs
  simp only [hd', if_false]
  cases g.init with
  | none => exact RC.nil _
  | some i =>
    refine RC.skip ?_
    dsimp only
    rw [← Array.foldl_toList]
    have hf := RC.foldl DataItem.refs addrRefs dataItem_rc i.flat.toList ok [] (RC.nil _)
    simp only [List.nil_append] at hf
    refine RC.sub (RC.app (RC.skipR (RC.skipR (RC.skipR (staticInit_rc g.loc i.typed)))) hf) ?_
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact List.mem_append_right _ hs
    · exact List.mem_append_left _ hs

/-- The definitions' own checks in `Slice.checkAt fl`, before the static
declarations'. -/
def defs₀Of (fl : Bool) (p : Program) : Result :=
  p.globals.toList.foldl (fun acc g => if g.status == .declaration then acc else acc ++ checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g) ok ++
  p.functions.toList.foldl (fun acc f =>
      if f.body.isSome || f.definition != .none then acc ++ checkFunction p.enums f fl (retMemDefOk p f) ++ checkCovered p f ++
        checkVaUses p f else acc) ok

/-- The definitions' part of `Slice.checkAt fl`. -/
def defsOf (fl : Bool) (p : Program) : Result :=
  defs₀Of fl p ++
  p.functions.toList.foldl (fun acc f => acc ++ checkStaticDecl (C.usedSyms p ++ (defs₀Of fl p).refs.toList) f) ok

theorem result_append_assoc (a b c : Result) : a ++ b ++ c = a ++ (b ++ c) := by
  cases a; cases b; cases c
  simp only [HAppend.hAppend, Append.append, Result.mk.injEq]
  exact ⟨Array.append_assoc .., Array.append_assoc ..⟩

theorem covered_rc (p : Program) (f : FunctionDecl) : RC (checkCovered p f) [] := RC.nil _

/-- The declarations' part of `Slice.checkAt fl`. -/
def declsOf (fl : Bool) (p : Program) : Result :=
  p.globals.toList.foldl (fun acc g =>
    if g.status == .declaration && (defsOf fl p).refs.toList.contains g.symbol then acc ++ checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g else acc) ok ++
  p.functions.toList.foldl (fun acc f =>
    if f.body.isNone && f.definition == .none && (defsOf fl p).refs.toList.contains f.symbol then acc ++ checkFunction p.enums f fl
    else acc) ok

theorem check_parts {fl : Bool} {p : Program} (h : InSliceAt fl p) :
    (defsOf fl p).rejections.isEmpty = true ∧ (declsOf fl p).rejections.isEmpty = true := by
  unfold InSliceAt checkAt at h
  simp only [isEmpty_append] at h
  exact ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩

/-- **The slice's references cover the used symbols.** -/
theorem used_refs {fl : Bool} {p : Program} (h : InSliceAt fl p) : ∀ s ∈ C.usedSyms p, s ∈ (defsOf fl p).refs := by
  have hd := (check_parts h).1
  have hg := RC.foldlIf (fun g : GlobalVar => !(g.status == .declaration))
    (fun g => checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g) initRefs
    (fun g hc => RC.skipR (global_rc g (by simpa using hc))) p.globals.toList ok [] (RC.nil _)
  have hf := RC.foldlIf (fun f : FunctionDecl => f.body.isSome || f.definition != .none)
    (fun f => checkFunction p.enums f fl (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f) bodyRefs
    (fun f _ => RC.skipR (RC.skipR (function_rc f))) p.functions.toList ok [] (RC.nil _)
  have hg' : RC (p.globals.toList.foldl (fun acc g => if g.status == .declaration then acc else
        acc ++ checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g) ok)
      ((p.globals.toList.filter fun g : GlobalVar => !(g.status == .declaration)).flatMap initRefs) := by
    have e : (fun acc g => if g.status == .declaration then acc else
          acc ++ checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g) =
        (fun acc (g : GlobalVar) => if !(g.status == .declaration) then
          acc ++ (checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g) else acc) := by
      funext acc g; cases g.status == .declaration <;> simp [result_append_assoc]
    rw [e]; simpa using hg
  have hf' : RC (p.functions.toList.foldl (fun acc f => if f.body.isSome || f.definition != .none then
        acc ++ checkFunction p.enums f fl (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f else acc) ok)
      ((p.functions.toList.filter fun f : FunctionDecl => f.body.isSome || f.definition != .none).flatMap bodyRefs) := by
    simpa [result_append_assoc] using hf
  have hall := RC.skipR (b := p.functions.toList.foldl (fun acc f =>
    acc ++ checkStaticDecl (C.usedSyms p ++ (defs₀Of fl p).refs.toList) f) ok) (RC.app hg' hf') hd
  intro s hs
  rw [usedSyms_eq] at hs
  apply hall
  rcases List.mem_append.1 hs with hs | hs
  · apply List.mem_append_right
    obtain ⟨f, hf, hsf⟩ := List.mem_flatMap.1 hs
    refine List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨hf, ?_⟩, hsf⟩
    unfold bodyRefs at hsf
    cases hb : f.body with
    | none => rw [hb] at hsf; exact nomatch hsf
    | some b => simp
  · apply List.mem_append_left
    obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
    refine List.mem_flatMap.2 ⟨g, List.mem_filter.2 ⟨hg, ?_⟩, hsg⟩
    unfold initRefs at hsg
    cases hs : g.status <;> simp_all <;> rfl

open VerifiedCC.Proof.Lower.SliceCheck (foldl_empty)

/-- **A function the unit uses and does not define is checked**
(`checkFunction`): by the definitions' part if it has a definition
status, otherwise by the declarations' part, since the definitions refer
to it (`used_refs`). -/
theorem used_decl_checked {fl : Bool} {p : Program} (h : InSliceAt fl p) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hu : f.symbol ∈ C.usedSyms p) :
    (checkFunction p.enums f fl (retMemDefOk p f)).rejections.isEmpty = true := by
  obtain ⟨hd, hdc⟩ := check_parts h
  by_cases hc : (f.body.isSome || f.definition != .none) = true
  · unfold defsOf defs₀Of at hd
    rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hd
    have hfs := hd.1.2
    have := (foldl_empty _ (fun f => if f.body.isSome || f.definition != .none then
      (checkFunction p.enums f fl (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f).rejections else #[])
      (fun acc f => by split <;> simp [rej_append]) _ _ hfs).2 f hf
    simp only [hc, if_true, rej_append, isEmpty_append] at this
    exact this.1.1
  · have hr := used_refs h _ hu
    unfold declsOf at hdc
    rw [rej_append, isEmpty_append] at hdc
    have hfs := hdc.2
    have := (foldl_empty _ (fun f => if f.body.isNone && f.definition == .none && (defsOf fl p).refs.toList.contains f.symbol
      then (checkFunction p.enums f fl).rejections else #[]) (fun acc f => by split <;> simp [rej_append]) _ _ hfs).2 f hf
    have hc' : (f.body.isNone && f.definition == .none && (defsOf fl p).refs.toList.contains f.symbol) = true := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      obtain ⟨h1, h2⟩ := hc
      simp only [Bool.and_eq_true, List.contains_iff_mem, Array.mem_toList_iff]
      refine ⟨⟨by simpa using h1, by revert h2; cases f.definition <;> decide⟩, hr⟩
    rw [ite_eq_left hc'] at this
    have hm : retMemDefOk p f = false := by
      simp only [Bool.and_eq_true] at hc'
      simp [retMemDefOk, Option.isNone_iff_eq_none.1 hc'.1.1]
    rw [hm]; exact this

theorem checkFunction_prototyped {es : Array LeanCFrontend.Ast.EnumInfo} {f : FunctionDecl} {fl mr : Bool} (h : (checkFunction es f fl mr).rejections.isEmpty = true) :
    f.type.prototyped = true ∨ f.body.isSome = true ∨ unprotoDeclOk f.type = true := by
  unfold checkFunction at h
  simp only [rej_append, isEmpty_append] at h
  have := h.1.1.1.1.2
  split at this
  · next hc => simpa only [Bool.or_eq_true, or_assoc] using hc
  · exact nomatch this

/-- **A function the unit uses and does not define has a prototype, or
no parameter list and no ellipsis** (`T f();`, `unprotoDeclOk`). -/
theorem used_decl_prototyped {fl : Bool} {p : Program} (h : InSliceAt fl p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hu : f.symbol ∈ C.usedSyms p) (hb : f.body = none) :
    f.type.prototyped = true ∨ (f.type.params.isEmpty = true ∧ f.type.variadic = false) := by
  rcases checkFunction_prototyped (used_decl_checked h hf hu) with hp | hs | hn
  · exact .inl hp
  · simp [hb] at hs
  · simp only [unprotoDeclOk, Bool.and_eq_true, Bool.not_eq_true'] at hn
    exact .inr ⟨hn.1.1, hn.1.2⟩

/-- **A used function without external linkage is defined** (`checkStaticDecl`). -/
theorem linkage_defined {fl : Bool} {p : Program} (h : InSliceAt fl p) {f : FunctionDecl} (hf : f ∈ p.functions.toList)
    (hl : f.linkage ≠ .external) (hu : f.symbol ∈ C.usedSyms p) : f.body.isSome = true := by
  have hd := (check_parts h).1
  unfold defsOf defs₀Of at hd
  rw [rej_append, isEmpty_append] at hd
  have hfs := hd.2
  have := (foldl_empty _ (fun f => (checkStaticDecl (C.usedSyms p ++ (defs₀Of fl p).refs.toList) f).rejections)
    (fun acc f => rfl) _ _ hfs).2 f hf
  unfold checkStaticDecl at this
  split at this
  · exact nomatch this
  · next hc =>
    cases hb : f.body with
    | some _ => rfl
    | none =>
      exfalso; apply hc
      simp only [hb, Option.isNone_none, Bool.and_true, List.contains_iff_mem.2 (List.mem_append_left _ hu)]
      revert hl; cases f.linkage <;> decide

open VerifiedCC.Proof.Lower.SliceCheck (foldl_empty) in
/-- **The slice has no `const` common definition**: an object a unit in
the slice defines is not a common definition of a `const` type
(`Slice.checkGlobal` refuses one, `slice.const-common`). -/
theorem slice_noConstCommon {fl : Bool} {p : Program} (h : InSliceAt fl p) {g : GlobalVar}
    (hg : g ∈ p.globals.toList) (hd : g.status ≠ .declaration) :
    (g.isCommonDef && VerifiedCC.C.constObj g.type) = false := by
  have hdf := (check_parts h).1
  unfold defsOf at hdf
  rw [rej_append, isEmpty_append] at hdf
  have hdf := hdf.1
  unfold defs₀Of at hdf
  rw [rej_append, isEmpty_append] at hdf
  have hgs := hdf.1
  have := (foldl_empty _ (fun g => if g.status == .declaration then #[] else
      (checkGlobal p.enums g fl ++ checkGlobalEnumStr p.composites p.enums g).rejections)
    (fun acc g => by split <;> simp [rej_append, Array.append_assoc]) _ _ hgs).2 g hg
  have hd' : (g.status == .declaration) = false := by
    revert hd; cases g.status <;> decide
  simp only [hd', Bool.false_eq_true, ite_false, rej_append, isEmpty_append] at this
  replace this := this.1
  unfold checkGlobal at this
  simp only [rej_append, isEmpty_append] at this
  cases hc : (g.isCommonDef && VerifiedCC.C.constObj g.type)
  · rfl
  · simp [hc, reject] at this

end VerifiedCC.Proof.Lower.SliceRefs
