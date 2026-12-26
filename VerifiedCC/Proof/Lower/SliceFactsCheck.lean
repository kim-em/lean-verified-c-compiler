/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Stmt
import VerifiedCC.Frontend.ElemFacts
import VerifiedCC.Proof.Lower.Syms
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Proof.CStep.Size

/-!
# The first slice's facts: what `Slice.check` says of definitions

`lower` succeeds only on units that `Slice.check` accepts. This file
extracts from an empty list of rejections what the facts of the first
slice (`SliceFacts.lean`) take of each function definition:

* `checkFunction_paramsAt`: each parameter is an object of the slice,
  passed with a type of the same slice type as its declared one (for a
  K&R definition, as its declared one without its volatile qualifiers);
* `object_size`: an object type of the slice has a positive size.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Frontend.Slice

namespace SliceCheck

theorem rej_append (a b : Result) : (a ++ b).rejections = a.rejections ++ b.rejections := rfl

theorem isEmpty_append {α : Type} {a b : Array α} :
    (a ++ b).isEmpty = true ↔ a.isEmpty = true ∧ b.isEmpty = true := by
  simp only [Array.isEmpty_iff_size_eq_zero, Array.size_append]; omega

/-- A fold that appends each element's rejections has none only if no
element has any. -/
theorem foldl_empty {α : Type} (st : Result → α → Result) (r : α → Array Rejection)
    (hst : ∀ acc x, (st acc x).rejections = acc.rejections ++ r x) :
    ∀ (l : List α) (init : Result), (l.foldl st init).rejections.isEmpty = true →
      init.rejections.isEmpty = true ∧ ∀ x ∈ l, (r x).isEmpty = true
  | [], _, h => ⟨h, by simp⟩
  | x :: l, init, h => by
    obtain ⟨h1, h2⟩ := foldl_empty st r hst l (st init x) h
    rw [hst, isEmpty_append] at h1
    refine ⟨h1.1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1.2
    · exact h2 y hy

/-- `foldl_empty` with each element's rejections those of one step from
no rejections. -/
theorem foldl_empty' {α : Type} (st : Result → α → Result)
    (hst : ∀ acc x, (st acc x).rejections = acc.rejections ++ (st ok x).rejections) (l : List α) (init : Result)
    (h : (l.foldl st init).rejections.isEmpty = true) : ∀ x ∈ l, (st ok x).rejections.isEmpty = true :=
  (foldl_empty st (fun x => (st ok x).rejections) hst l init h).2

theorem reject_ne (id : String) (loc : SrcPos) (msg : String) : (reject id loc msg).rejections.isEmpty = false :=
  rfl

/-- A result beginning with a rejection has a rejection (a VLA node's
refusal, with its operands' checks beside it, `checkExpr`). -/
theorem reject_append_ne (id : String) (loc : SrcPos) (msg : String) (a : Result) :
    (reject id loc msg ++ a).rejections.isEmpty = false := by
  show (#[_] ++ a.rejections).isEmpty = false
  simp

theorem reject_append_ne' (id : String) (loc : SrcPos) (msg : String) (a : Result) :
    (reject id loc msg ++ a).rejections ≠ #[] := by
  intro h
  have := reject_append_ne id loc msg a
  rw [h] at this
  cases this

/-- A result ending in a rejection has a rejection. -/
theorem append_reject_ne (a : Result) (id : String) (loc : SrcPos) (msg : String) :
    (a ++ reject id loc msg).rejections.isEmpty = false := by
  cases h : (a ++ reject id loc msg).rejections.isEmpty
  · rfl
  · rw [rej_append] at h
    have := (isEmpty_append.1 h).2
    rw [reject_ne] at this
    cases this

/-- A `vlaExit` statement is refused (`slice.vla`), its jump's checks beside
the refusal. -/
theorem vlaExit_ne {es : Array LeanCFrontend.Ast.EnumInfo} (loc : SrcPos) (names : Array String) (j : Stmt) (fl : Bool)
    {mr : Bool} : (checkStmt es loc (.vlaExit names j) fl mr).rejections.isEmpty = false := by
  cases h : (checkStmt es loc (.vlaExit names j) fl mr).rejections.isEmpty
  · rfl
  · simp only [checkStmt] at h
    rw [rej_append, isEmpty_append] at h
    have := h.1
    rw [append_reject_ne] at this
    cases this

/-- A structure or union, or an array of them, has no scalar size. -/
theorem compObject_sizeOf {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {c n : Nat} (h : QualType.compObject? q = some (c, n)) :
    C.sizeOf Target.x86_64_linux es q.ty = none := by
  rcases compObject_cases h with ⟨h1, -, -⟩ | ⟨e, k, m, h1, -, -, he, -⟩
  · rw [h1]; rfl
  · rw [h1]
    obtain ⟨et, eq, ew⟩ := e
    rcases compObject_ty he with h2 | ⟨_, _, h2⟩ <;> simp only [QualType.ty] at h2 <;> subst h2 <;> rfl

/-- **No incomplete entry with members** in a unit the intake accepts
(`Slice.checkIncomplete`): an incomplete structure or union of its table
lists no members. -/
theorem check_incompleteAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) :
    ∀ e ∈ p.composites.toList, e.complete = false → e.members = #[] := by
  simp only [checkAt, rej_append, isEmpty_append] at h
  have hi := h.1.1.1.2
  intro e he hc
  simp only [checkIncomplete, rej_append, isEmpty_append] at hi
  have hi := hi.1.1
  split at hi
  · simp at hi
  · rename_i hn
    have := List.find?_eq_none.1 hn e he
    simp only [hc, Bool.not_false, Bool.true_and, Bool.not_eq_true'] at this
    simpa using this

/-- **No linked forward entry** in a unit the intake accepts
(`Slice.checkIncomplete`, lean-c-frontend#495): no entry of its table
lists completions of other units (`Composite.linkedForward`), so no two
of its composite types are compatible by `Compatible.linkedTag` that way
(`check_linkedCompatibleAt` rules out the other). -/
theorem check_linkedForwardAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) :
    ∀ e ∈ p.composites.toList, e.linkedForward = #[] := by
  simp only [checkAt, rej_append, isEmpty_append] at h
  have hi := h.1.1.1.2
  intro e he
  simp only [checkIncomplete, rej_append, isEmpty_append] at hi
  have hi := hi.1.2
  split at hi
  · simp at hi
  · rename_i hn
    have := List.find?_eq_none.1 hn e he
    simp only [Bool.not_eq_true', Array.isEmpty_iff] at this
    simpa using this

/-- **No linked compatible entry** in a unit the intake accepts
(`Slice.checkIncomplete`, lean-c-frontend#619): no entry of its table
lists compatible definitions of other units (`Composite.linkedCompatible`),
so no two of its composite types are compatible by `Compatible.linkedTag`
that way either. -/
theorem check_linkedCompatibleAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) :
    ∀ e ∈ p.composites.toList, e.linkedCompatible = #[] := by
  simp only [checkAt, rej_append, isEmpty_append] at h
  have hi := h.1.1.1.2
  intro e he
  simp only [checkIncomplete, rej_append, isEmpty_append] at hi
  have hi := hi.2
  split at hi
  · simp at hi
  · rename_i hn
    have := List.find?_eq_none.1 hn e he
    simp only [Bool.not_eq_true', Array.isEmpty_iff] at this
    simpa using this

/-- `check_function'` at the flag `fl` of the floats slice. -/
theorem check_functionAt' {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hb : f.body.isSome = true) :
    (checkFunction p.enums f fl (retMemDefOk p f)).rejections.isEmpty = true ∧ (checkCovered p f).rejections.isEmpty = true := by
  simp only [checkAt, defsCheck, rej_append, isEmpty_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, ⟨-, hfs⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have h₁ := (foldl_empty _ (fun f => if f.body.isSome || f.definition != .none then
    (checkFunction p.enums f fl (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f).rejections else #[])
    (fun acc f => by split <;> simp [rej_append]) _ _ hfs).2 f hf
  simp only [hb, Bool.true_or, ite_true, rej_append, isEmpty_append] at h₁
  exact ⟨h₁.1.1, h₁.1.2⟩

/-- `checkVaUses` of a definition, at the flag `fl` of the floats slice. -/
theorem check_vaUsesAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hb : f.body.isSome = true) : (checkVaUses p f).rejections.isEmpty = true := by
  simp only [checkAt, defsCheck, rej_append, isEmpty_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, ⟨-, hfs⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have h₁ := (foldl_empty _ (fun f => if f.body.isSome || f.definition != .none then
    (checkFunction p.enums f fl (retMemDefOk p f) ++ checkCovered p f ++ checkVaUses p f).rejections else #[])
    (fun acc f => by split <;> simp [rej_append]) _ _ hfs).2 f hf
  simp only [hb, Bool.true_or, ite_true, rej_append, isEmpty_append] at h₁
  exact h₁.2

/-- `check_function` at the flag `fl` of the floats slice. -/
theorem check_functionAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hb : f.body.isSome = true) :
    (checkFunction p.enums f fl (retMemDefOk p f)).rejections.isEmpty = true :=
  (check_functionAt' h hf hb).1

/-- A fold appending each element's result, from `acc`, has `acc`'s
rejections then the fold's from `ok`. -/
theorem foldl_append_rej {α : Type} (g : α → Result) :
    ∀ (l : List α) (acc : Result), (l.foldl (fun acc x => acc ++ g x) acc).rejections =
      acc.rejections ++ (l.foldl (fun acc x => acc ++ g x) ok).rejections
  | [], acc => by simp [ok]
  | x :: l, acc => by
    simp only [List.foldl_cons]
    rw [foldl_append_rej g l (acc ++ g x), foldl_append_rej g l (ok ++ g x)]
    simp [rej_append, ok, Array.append_assoc]

/-- **No member access of a definition's body is rooted at a global
with a volatile part** (`checkVolMembers`), at the flag `fl`. -/
theorem check_volMembersAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    {b : FunctionBody} (hf : f ∈ p.functions.toList) (hb : f.body = some b) {e : Expr}
    (he : e ∈ stmtMems b.body) : (volMemberRoot p b e).rejections.isEmpty = true := by
  simp only [checkAt, rej_append, isEmpty_append] at h
  have hv := h.1.2
  unfold checkVolMembers at hv
  have hfs := (foldl_empty _ (fun f => match f.body with
      | some b => ((stmtMems b.body).foldl (fun acc e => acc ++ volMemberRoot p b e) ok).rejections
      | none => #[])
    (fun acc f => by
      cases f.body with
      | none => simp
      | some b => exact foldl_append_rej _ _ _) _ _ hv).2 f hf
  simp only [hb] at hfs
  exact (foldl_empty _ (fun e => (volMemberRoot p b e).rejections) (fun acc e => rej_append _ _) _ _ hfs).2 e he

/-- A type the intake checks (`checkTy`) is no structure or union. -/
theorem checkTy_notComp {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType} {fl : Bool}
    (h : (checkTy es loc w q fl).rejections.isEmpty = true) : ∀ c, q.ty ≠ .composite c := by
  intro c hc
  have h1 : Slice.QualType.sliceP? es q = none := by
    have hn : (Slice.volPtrTy q || CType.isFnPtr q.ty) = false := by
      revert hc; obtain ⟨t, qs, wr⟩ := q; intro hc; simp only [QualType.ty] at hc; subst hc; rfl
    unfold Slice.QualType.sliceP?
    rw [hn]; exact slice_comp hc
  have h2 : CType.fnTyOut es q.ty = false := by rw [hc]; rfl
  have h3 : Slice.QualType.flt? q = none := by
    revert hc; obtain ⟨t, qs, wr⟩ := q; intro hc; simp only [QualType.ty] at hc; subst hc; rfl
  unfold checkTy at h
  rw [h1] at h
  cases fl <;> simp [h2, h3, typeReject_ne, reject] at h

/-- A function type the intake checks (`checkFunType`) without `memRes`
has a result that is no structure or union. -/
theorem checkFunType_notComp {es : Array EnumInfo} {loc : SrcPos} {name : String} {f : FunType} {fl : Bool}
    (h : (checkFunType es loc name f fl).rejections.isEmpty = true) : ∀ c, f.ret.ty ≠ .composite c := by
  intro c hc
  unfold checkFunType at h
  simp only [rej_append, isEmpty_append] at h
  have hv : isVoidTy f.ret = false := by
    revert hc; obtain ⟨t, qs, wr⟩ := f.ret; intro hc; simp only [QualType.ty] at hc; subst hc; rfl
  simp only [hv, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
  exact checkTy_notComp h.1 c hc

/-- A function the intake checks without `memRes` returns no structure or
union. -/
theorem checkFunction_notComp {es : Array EnumInfo} {f : FunctionDecl} {fl : Bool} (h : (checkFunction es f fl).rejections.isEmpty = true) :
    ∀ c, f.type.ret.ty ≠ .composite c := by
  unfold checkFunction at h
  simp only [rej_append, isEmpty_append] at h
  exact checkFunType_notComp h.1.1.1.1.1.1

/-- **A definition the intake admits returns no structure or union, or
passes the admission of a result returned in memory** (`retMemDefOk`). -/
theorem check_retAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hb : f.body.isSome = true) :
    (∀ c, f.type.ret.ty ≠ .composite c) ∨ retMemDefOk p f = true := by
  cases hm : retMemDefOk p f
  · have := check_functionAt h hf hb
    rw [hm] at this
    exact .inl (checkFunction_notComp this)
  · exact .inr rfl

/-- A definition whose result is no structure or union is not one
`retMemDefOk` admits. -/
theorem retMemDefOk_of_notComp {p : Program} {f : FunctionDecl} (h : ∀ c, f.type.ret.ty ≠ .composite c) :
    retMemDefOk p f = false := by
  unfold retMemDefOk
  cases ht : f.type.ret.ty with
  | composite c => exact absurd ht (h c)
  | _ => simp

/-- What `retMemDefOk` asks of the result: a structure or union that
`copyOk` admits. -/
theorem retMemDefOk_copyOk {p : Program} {f : FunctionDecl} (h : retMemDefOk p f = true) :
    ∃ c, f.type.ret.ty = .composite c ∧ copyOk p.composites p.enums c = true ∧ f.type.ret.quals.volatile = false ∧
      f.type.prototyped = true ∧ f.type.variadic = false ∧
      VerifiedCC.C.retInMem Target.x86_64_linux p.composites p.enums f.type.ret.ty = true := by
  unfold retMemDefOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨-, hp⟩, hv⟩, hq⟩, hc⟩ := h
  have hq' : f.type.ret.quals.volatile = false := by
    revert hq; generalize f.type.ret.quals = q; intro hq
    obtain ⟨a, v, r, n, m⟩ := q
    cases v
    · rfl
    · cases a <;> exact absurd hq (by simp [BEq.beq, instBEqQuals.beq])
  split at hc
  · rename_i c hc'
    exact ⟨c, hc', (Bool.and_eq_true _ _ ▸ hc).2, hq', hp, hv, hc' ▸ (Bool.and_eq_true _ _ ▸ hc).1⟩
  · cases hc

/-- `check_covered` at the flag `fl` of the floats slice. -/
theorem check_coveredAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    {b : FunctionBody} (hf : f ∈ p.functions.toList) (hb : f.body = some b) :
    C.DefCovered Target.x86_64_linux p.composites p.enums (namedType f.type) b = true := by
  have h₁ := (check_functionAt' h hf (by simp [hb])).2
  simp only [checkCovered, hb, rej_append, isEmpty_append] at h₁
  have h₂ := h₁.2
  split at h₂
  · assumption
  · exact absurd h₂ (by simp [reject_ne])

/-- A prototyped definition of a unit the slice accepts at the flag `fl`
(`checkProtoParams`, fn-ptr F3e): each parameter's declared type has its
type's parameter's `sliceV?` and floating types, or the declared type,
or the type's parameter, has neither
(`WellTyped.func_of` rules the last two out from its typing facts). -/
theorem check_protoParamsAt {fl : Bool} {p : Program} (h : (checkAt fl p).isEmpty = true) {f : FunctionDecl}
    {b : FunctionBody} (hf : f ∈ p.functions.toList) (hb : f.body = some b) (hp : f.type.prototyped = true) :
    ∀ x ∈ b.params.toList.zip f.type.params, (QualType.sliceV? p.enums x.1.var.type = QualType.sliceV? p.enums x.2 ∧
      QualType.flt? x.1.var.type = QualType.flt? x.2) ∨
      (QualType.sliceV? p.enums x.1.var.type = none ∧ QualType.flt? x.1.var.type = none) ∨
      (QualType.sliceV? p.enums x.2 = none ∧ QualType.flt? x.2 = none) := by
  have h₁ := (check_functionAt' h hf (by simp [hb])).2
  simp only [checkCovered, hb, rej_append, isEmpty_append] at h₁
  have h₂ := h₁.1
  simp only [checkProtoParams, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h₂
  split at h₂
  · rename_i hc
    intro x hx
    have := List.all_eq_true.1 hc x hx
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
      or_assoc] using this
  · exact absurd h₂ (by simp [reject_ne])

/-- The definitions of a unit accepted without floats pass `checkFunction`
and `checkCovered` (`check_functionAt'` at `false`). -/
theorem check_function' {p : Program} (h : (checkAt false p).isEmpty = true) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hb : f.body.isSome = true) :
    (checkFunction p.enums f false (retMemDefOk p f)).rejections.isEmpty = true ∧
      (checkCovered p f).rejections.isEmpty = true :=
  check_functionAt' h hf hb

/-- The definitions of a unit accepted without floats pass `checkFunction`. -/
theorem check_function {p : Program} (h : (checkAt false p).isEmpty = true) {f : FunctionDecl}
    (hf : f ∈ p.functions.toList) (hb : f.body.isSome = true) :
    (checkFunction p.enums f false (retMemDefOk p f)).rejections.isEmpty = true :=
  check_functionAt h hf hb

/-- The definitions of a unit accepted without floats are in the ABI
relation's domain (`check_coveredAt` at `false`). -/
theorem check_covered {p : Program} (h : (checkAt false p).isEmpty = true) {f : FunctionDecl} {b : FunctionBody}
    (hf : f ∈ p.functions.toList) (hb : f.body = some b) :
    C.DefCovered Target.x86_64_linux p.composites p.enums (namedType f.type) b = true :=
  check_coveredAt h hf hb

/-- **The facts of a definition's parameters** that `checkFunction`
checks, at the flag `fl`: with `floats`, a parameter's received type has
also the declared type's floating type. -/
theorem checkFunction_paramsAt {es : Array LeanCFrontend.Ast.EnumInfo} {fl mr : Bool} {f : FunctionDecl} {b : FunctionBody} (hb : f.body = some b)
    (h : (checkFunction es f fl mr).rejections.isEmpty = true) :
    ∀ p ∈ b.params.toList, (checkLocal es f.name p.var fl).rejections.isEmpty = true ∧
      QualType.slice? es p.incoming = QualType.slice? es (if b.knr && !f.type.prototyped then QualType.unVol p.var.type else p.var.type) ∧
      (fl = true → QualType.flt? p.incoming = QualType.flt? p.var.type) := by
  simp only [checkFunction, hb, rej_append, isEmpty_append] at h
  obtain ⟨-, ⟨⟨⟨⟨-, hps⟩, -⟩, -⟩, -⟩⟩ := h
  rw [← Array.foldl_toList] at hps
  intro p hp
  have := foldl_empty' _ (fun acc p => by simp [rej_append, ok]) _ _ hps p hp
  simp only [rej_append, isEmpty_append] at this
  refine ⟨this.1.1.1.2, ?_⟩
  have h2 := this.1.2
  cases fl with
  | false =>
    simp only at h2
    generalize (if b.knr && !f.type.prototyped then QualType.unVol p.var.type else p.var.type) = dt at h2 ⊢
    split at h2
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨beq_iff_eq.1 hc.1, fun h => by cases h⟩
    · simp [reject_ne] at h2
  | true =>
    simp only at h2
    generalize (if b.knr && !f.type.prototyped then QualType.unVol p.var.type else p.var.type) = dt at h2 ⊢
    split at h2
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hfk : ∀ a b : Option FloatKind, (a == b) = true → a = b := by
        intro a b; rcases a with _ | ⟨_ | _ | _⟩ <;> rcases b with _ | ⟨_ | _ | _⟩ <;> decide
      exact ⟨beq_iff_eq.1 hc.1.1, fun _ => hfk _ _ hc.1.2⟩
    · simp [reject_ne] at h2

/-- **A parameter's received type is its declared type up to typedef
names and qualifiers** (`CType.erase`), at the flag `fl`: the passing
check of `checkFunction`. -/
theorem checkFunction_paramsErase {es : Array LeanCFrontend.Ast.EnumInfo} {fl mr : Bool} {f : FunctionDecl} {b : FunctionBody} (hb : f.body = some b)
    (h : (checkFunction es f fl mr).rejections.isEmpty = true) :
    ∀ p ∈ b.params.toList, p.incoming.ty.erase = p.var.type.ty.erase := by
  simp only [checkFunction, hb, rej_append, isEmpty_append] at h
  obtain ⟨-, ⟨⟨⟨⟨-, hps⟩, -⟩, -⟩, -⟩⟩ := h
  rw [← Array.foldl_toList] at hps
  intro p hp
  have := foldl_empty' _ (fun acc p => by simp [rej_append, ok]) _ _ hps p hp
  simp only [rej_append, isEmpty_append] at this
  have h2 := this.1.2
  cases fl with
  | false =>
    simp only at h2
    generalize (if b.knr && !f.type.prototyped then QualType.unVol p.var.type else p.var.type) = dt at h2
    split at h2
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    · simp [reject_ne] at h2
  | true =>
    simp only at h2
    generalize (if b.knr && !f.type.prototyped then QualType.unVol p.var.type else p.var.type) = dt at h2
    split at h2
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    · simp [reject_ne] at h2

/-- **The parts of `checkLocal`** (the third volatile flip): its type
check (`checkObjTyV`), its refusals of an object with a volatile part
that is `const` at an array level (R2) or whose innermost elements are
not volatile (N2), and its alignment check. -/
theorem checkLocal_parts {es : Array EnumInfo} {fn : String} {v : LocalVar} {fl : Bool}
    (h : (checkLocal es fn v fl).rejections.isEmpty = true) :
    (checkObjTyV es v.loc (localDesc fn v) v.type fl).rejections.isEmpty = true ∧
    (VerifiedCC.C.hasVolatile v.type = true →
      (VerifiedCC.C.arrayQuals v.type).const = false ∧ (leafQuals v.type).volatile = true) ∧
    (checkAlign es v.loc (localDesc fn v) v.type v.align fl).rejections.isEmpty = true := by
  simp only [checkLocal, rej_append, isEmpty_append] at h
  obtain ⟨⟨⟨⟨-, hobj⟩, hr2⟩, hn2⟩, hal⟩ := h
  refine ⟨hobj, fun hv => ⟨?_, ?_⟩, hal⟩
  · cases hc : (VerifiedCC.C.arrayQuals v.type).const
    · rfl
    · simp [hv, hc, reject_ne] at hr2
  · cases hc : (leafQuals v.type).volatile
    · simp [hv, hc, reject_ne] at hn2
    · rfl

/-- An object `checkLocal` admits with a volatile part is an automatic
volatile object of the slice (`autoVolTy`). -/
theorem checkLocal_autoVol {es : Array EnumInfo} {fn : String} {v : LocalVar} {fl : Bool}
    (h : (checkLocal es fn v fl).rejections.isEmpty = true) (hv : VerifiedCC.C.hasVolatile v.type = true) :
    autoVolTy v.type = true := by
  obtain ⟨hobj, hq, -⟩ := checkLocal_parts h
  obtain ⟨hc, hl⟩ := hq hv
  unfold checkObjTyV at hobj
  simp only [hv, ↓reduceIte] at hobj
  cases hvo : volObjTy v.type
  · simp only [hvo, Bool.false_eq_true, ↓reduceIte] at hobj
    simp [reject_append_ne] at hobj
  · simp [autoVolTy, hvo, hc, hl]

/-- An object `checkLocal` admits with no volatile part has a type of
`checkObjTy`. -/
theorem checkLocal_noVol {es : Array EnumInfo} {fn : String} {v : LocalVar} {fl : Bool}
    (h : (checkLocal es fn v fl).rejections.isEmpty = true) (hv : VerifiedCC.C.hasVolatile v.type = false) :
    (checkObjTy es v.loc (localDesc fn v) v.type fl).rejections.isEmpty = true := by
  have hobj := (checkLocal_parts h).1
  unfold checkObjTyV at hobj
  simpa [hv] using hobj

/-- A volatile object of the slice with volatile innermost elements is no
object type of the first slice. -/
theorem object_none_of_volObj {es : Array EnumInfo} : ∀ {q : QualType}, volObjTy q = true →
    (leafQuals q).volatile = true → QualType.object? es q = none
  | .mk (.array e (.fixed n)) qs w, h, hl => by
    have he : volObjTy e = true := by simp only [volObjTy, Bool.and_eq_true] at h; exact h.2
    have ih := object_none_of_volObj (es := es) he (by simpa [leafQuals] using hl)
    rw [QualType.object?.eq_3 es e n qs w (fun _ _ he' => by subst he'; simp [volObjTy] at he)
      (fun _ _ he' => by subst he'; simp [volObjTy] at he), ih]
    simp
  | .mk (.int k) qs w, _, hl => by
    simp only [leafQuals] at hl
    simp [QualType.object?, QualType.slice?, sliceQuals, hl]
  | .mk (.array _ .incomplete) _ _, h, _ | .mk (.array _ (.variable _)) _ _, h, _
  | .mk (.array _ .unspecified) _ _, h, _ | .mk .void _ _, h, _ | .mk (.enum _) _ _, h, _
  | .mk (.float _) _ _, h, _ | .mk (.complex _) _ _, h, _ | .mk (.pointer _) _ _, h, _
  | .mk (.function _) _ _, h, _ | .mk (.composite _) _ _, h, _ | .mk .nullptr _ _, h, _
  | .mk (.atomic ..) _ _, h, _ => by simp [volObjTy] at h

/-- An automatic volatile object of the slice (`autoVolTy`) is no object
type of the first slice, no floating type and no type of `sliceP?`. -/
theorem autoVol_none {es : Array EnumInfo} {q : QualType} (h : autoVolTy q = true) :
    QualType.object? es q = none ∧ QualType.flt? q = none ∧ QualType.sliceP? es q = none := by
  simp only [autoVolTy, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hv, -⟩, hl⟩ := h
  refine ⟨object_none_of_volObj hv hl, ?_, ?_⟩
  · obtain ⟨t, qs, w⟩ := q
    cases t <;> simp_all [volObjTy, QualType.flt?]
  · obtain ⟨t, qs, w⟩ := q
    cases t with
    | int k =>
      simp only [leafQuals] at hl
      simp [QualType.sliceP?, volPtrTy, CType.isFnPtr, QualType.ty, QualType.slice?, sliceQuals, hl]
    | array e len =>
      simp [QualType.sliceP?, volPtrTy, CType.isFnPtr, QualType.ty, QualType.slice?, CType.slice?]
    | _ => simp [volObjTy] at hv

/-- The alignment `checkLocal` admits for an object of the slice, at
either flag. -/
theorem check_align_object {es : Array EnumInfo} {fl : Bool} {fn : String} {v : LocalVar} {t : Ty} {n : Nat}
    (h : (checkLocal es fn v fl).rejections.isEmpty = true) (ho : QualType.object? es v.type = some (t, n)) :
    v.align = t.size ∨ (n > 1 ∧ t.size * n ≥ 16) ∧ v.align = 16 := by
  cases hv : VerifiedCC.C.hasVolatile v.type
  case true => rw [(autoVol_none (es := es) (checkLocal_autoVol h hv)).1] at ho; cases ho
  simp only [checkLocal, rej_append, isEmpty_append, checkAlign, hv, Bool.false_eq_true, ↓reduceIte, ho] at h
  have h2 := h.2
  split at h2
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc
  · simp [reject_ne] at h2

/-- A floating type of the floats slice is no object type of the first
slice. -/
theorem object_none_of_flt {es : Array EnumInfo} {q : QualType} {k : FloatKind} (h : QualType.flt? q = some k) : QualType.object? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | array e n =>
    unfold QualType.flt? at h
    split at h <;> simp_all
  | _ =>
    simp only [QualType.object?]
    cases hs : QualType.slice? es (.mk _ qs w) with
    | none => rfl
    | some τ =>
      exfalso
      unfold QualType.flt? at h
      unfold QualType.slice? at hs
      split at h <;> split at hs <;> simp_all [CType.slice?]

/-- A floating type of the floats slice is no type of `sliceP?`. -/
theorem sliceP_none_of_flt {es : Array EnumInfo} {q : QualType} {k : FloatKind} (h : QualType.flt? q = some k) : QualType.sliceP? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  unfold QualType.flt? at h
  split at h <;>
    simp_all [QualType.sliceP?, volPtrTy, CType.isFnPtr, QualType.ty, QualType.slice?, CType.slice?]

/-- With `floats`, `checkLocal` admits a floating object only at its
type's alignment (`fltAlign`). -/
theorem check_align_flt {es : Array EnumInfo} {fn : String} {v : LocalVar} {k : FloatKind} (h : (checkLocal es fn v true).rejections.isEmpty = true)
    (hk : QualType.flt? v.type = some k) : v.align = fltAlign k := by
  cases hv : VerifiedCC.C.hasVolatile v.type
  case true => rw [(autoVol_none (es := es) (checkLocal_autoVol h hv)).2.1] at hk; cases hk
  simp only [checkLocal, rej_append, isEmpty_append, checkAlign, hv, Bool.false_eq_true, ↓reduceIte, object_none_of_flt hk, hk,
    sliceP_none_of_flt hk] at h
  have h2 := h.2
  split at h2
  · rename_i hc; exact beq_iff_eq.1 hc
  · simp [reject_ne] at h2

/-- A local `checkLocal` admits of a type of `sliceP?` that is no object
type of the first slice (a pointer to volatile, or to a function over
one, #1190 (a)) has that type's alignment. -/
theorem check_align_sliceP {es : Array EnumInfo} {fl : Bool} {fn : String} {v : LocalVar} {t : Ty}
    (h : (checkLocal es fn v fl).rejections.isEmpty = true) (ho : QualType.object? es v.type = none)
    (hp : QualType.sliceP? es v.type = some t) : v.align = t.size := by
  cases hv : VerifiedCC.C.hasVolatile v.type
  case true => rw [(autoVol_none (es := es) (checkLocal_autoVol h hv)).2.2] at hp; cases hp
  simp only [checkLocal, rej_append, isEmpty_append, checkAlign, hv, Bool.false_eq_true, ↓reduceIte, ho, hp] at h
  have h2 := h.2
  split at h2
  · rename_i hc; exact beq_iff_eq.1 hc
  · simp [reject_ne] at h2

/-- **A unit of the slice has `Progress.IncomingOK`** (unfolded here):
its definitions' parameters are received at types that slice as the
declared ones (for a K&R definition of a function without a prototype,
as the declared ones without their volatile qualifiers, `QualType.unVol`),
as floating types too, and are the declared ones up to typedef spellings
and top-level qualifiers, nested qualifiers kept (`CType.erase` of `.ty`;
`checkFunction` at `true`). -/
theorem incomingOK_of_inSlice {p : Program} (h : InSlice p) :
    ∀ d ∈ p.functions.toList, ∀ b, d.body = some b → ∀ q ∈ b.params.toList,
      QualType.slice? p.enums q.incoming = QualType.slice? p.enums (if b.knr && !d.type.prototyped then QualType.unVol q.var.type else q.var.type) ∧
        QualType.flt? q.incoming = QualType.flt? q.var.type ∧
        q.incoming.ty.erase = q.var.type.ty.erase := by
  intro f hf b hb q hq
  have hc := check_functionAt (fl := true) h hf (by simp [hb])
  have := checkFunction_paramsAt hb hc q hq
  exact ⟨this.2.1, this.2.2 rfl, checkFunction_paramsErase hb hc q hq⟩

/-- A slice type's size, with any composite table. -/
theorem slice_objSize {es : Array EnumInfo} {q : QualType} {t : Ty} (h : QualType.slice? es q = some t) (cs : Array Composite) :
    C.objSize Target.x86_64_linux cs es q.ty = some t.size := by
  obtain ⟨t', qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl | ⟨e, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · rfl
  · show C.objSize _ _ _ (.enum e) = _; simp [C.objSize, C.scalarSize, Frontend.Slice.enumSliceKind?_enumKind hes]; rfl
  · rfl

/-- An object type of the slice has a positive size, with any composite table: its
scalar elements' size times their number (`QualType.object?` flattens an
array of arrays to its scalar elements). -/
theorem object_size {es : Array EnumInfo} : ∀ {q : QualType} {t : Ty} {n : Nat}, QualType.object? es q = some (t, n) →
    0 < n ∧ ∀ cs, C.objSize Target.x86_64_linux cs es q.ty = some (n * t.size)
  | .mk (.array ⟨et, eq, ew⟩ (.fixed k)) qs w, t, n, h => by
    -- An array of `float` or `double` (#869): `k` elements of `Ty.flt`.
    by_cases hf : (∃ fk, et = .float fk ∧ fk ≠ .longDouble)
    · obtain ⟨fk, rfl, hfk⟩ := hf
      cases fk
      all_goals first | exact absurd rfl hfk | skip
      all_goals
        simp only [QualType.object?] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          cases h
          exact ⟨hc.2, fun cs => rfl⟩
        · cases h
    have hrec : QualType.object? es (.mk (.array ⟨et, eq, ew⟩ (.fixed k)) qs w) =
        if Slice.sliceQuals qs && decide (k > 0) then
          (QualType.object? es ⟨et, eq, ew⟩).map (fun (t, m) => (t, k * m)) else none := by
      cases et with
      | float fk => cases fk <;> simp_all [QualType.object?]
      | _ => simp [QualType.object?]
    rw [hrec] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨t', m⟩, he, heq⟩ := Option.map_eq_some_iff.1 h
      cases heq
      obtain ⟨hm, hs⟩ := object_size he
      refine ⟨Nat.mul_pos hc.2 hm, fun cs => ?_⟩
      simp only [QualType.ty, C.objSize] at hs ⊢
      rw [hs cs]; simp [Nat.mul_assoc]
    · cases h
  | .mk (.array _ .incomplete) _ _, _, _, h | .mk (.array _ (.variable _)) _ _, _, _, h
  | .mk (.array _ .unspecified) _ _, _, _, h => by
    simp [QualType.object?, QualType.slice?, CType.slice?] at h
  | .mk .void _ _, _, _, h | .mk (.int _) _ _, _, _, h | .mk (.enum _) _ _, _, _, h
  | .mk (.float _) _ _, _, _, h | .mk (.complex _) _ _, _, _, h | .mk (.pointer _) _ _, _, _, h
  | .mk (.function _) _ _, _, _, h | .mk (.composite _) _ _, _, _, h | .mk .nullptr _ _, _, _, h
  | .mk (.atomic ..) _ _, _, _, h => by
    simp only [QualType.object?] at h
    obtain ⟨t', hs, heq⟩ := Option.map_eq_some_iff.1 h
    cases heq
    exact ⟨by omega, fun cs => by rw [Nat.one_mul]; exact slice_objSize hs cs⟩

/-- A slice type's size. -/
theorem slice_size {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {t : Ty} (h : QualType.slice? es q = some t) :
    C.sizeOf Target.x86_64_linux es q.ty = some t.size := by
  obtain ⟨t', qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl | ⟨e, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · rfl
  · show C.sizeOf _ _ (.enum e) = _; simp [C.sizeOf, C.scalarSize, Frontend.Slice.enumSliceKind?_enumKind hes]; rfl
  · rfl

theorem ty_size_pos (t : Ty) : 0 < t.size := by
  cases t with
  | int k =>
    cases k <;> first | decide |
      (rename_i w; show 0 < (Target.x86_64_linux.intLayout (.bits _ w)).size
       simp only [Target.x86_64_linux]; (repeat' split) <;> decide)
  | ptr => simp [Ty.size]
  | comp => simp [Ty.size]
  | void => simp [Ty.size]
  | fn => simp [Ty.size]
  | arr => simp [Ty.size]
  | flt k => cases k <;> decide
  | vla => simp [Ty.size]

/-- A slice type is its object type, of one element. -/
theorem object_of_slice {es : Array EnumInfo} {q : QualType} {t : Ty} (h : QualType.slice? es q = some t) :
    QualType.object? es q = some (t, 1) := by
  obtain ⟨t', qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl | ⟨e, rfl, -⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;> simp [QualType.object?, h]

end SliceCheck

end VerifiedCC.Proof.Lower
