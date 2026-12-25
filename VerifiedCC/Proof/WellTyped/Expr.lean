/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.ExprBase
import VerifiedCC.Frontend.IdentityCastFacts
import VerifiedCC.Proof.WellTyped.Program

/-!
# `Typed` from `WellTyped`: expressions

Each node of a well-typed expression of the slice (`Setting`, `SOk`) has
`Typed`'s facts (`Res`): one lemma per node, from its operands' facts,
and `res_expr`, by recursion on the expression, for all of them.

The judgement and `Typed` mostly ask the same of a node, the judgement
of types up to typedef names (`CType.erase`), `Typed` of slice types; the
slice's checks give the rest (`Slice.checkNode`: the integer kinds, the
conversions, the byte swap's type; `Slice.compExpr`: the element size of
pointer arithmetic on a structure). A call asks more: its callee is
compatible, as `C.funCompat` has it, with the unit's declaration of the
function. The judgement gives that the designator's type is compatible
(`Compatible`) with the declaration's; on the slice's signatures,
compatible types are the same up to typedef names and the qualifiers of
their parameters (`fun_erase`, `sigErase`), and so
`C.funCompat` (`funCompat_of_erase`). The declaration is a function
(not an object of function type, `ObjTy.not_fun`) and has a signature of
the slice because the unit uses it (`Setting`, `SOk.refs`).

An expression whose value is discarded (an operand of a cast to `void`,
a comma's left operand) has `Typed.expr` (`res_disc`): its checks are
those of its value, except for `__builtin_memcpy`, which the slice admits
only there and whose `void *` value has no `Res` (`res_memcpy`; its
pointer operands are conversions, whose operands `res_inners` reaches).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy checkExpr checkNode compExpr compNode)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne)

variable {Γ : Env} {X : Typed.Ctx}

theorem Res.rv {e : Expr} (hc : e.cat = .rvalue) (h : Typed.expr X e true false true = true) (hv : ValTy X.P.enums e.ty) : Res true X e :=
  ⟨fun _ => ⟨h, .inl hv⟩, fun h' => by rw [hc] at h'; cases h'⟩

theorem Res.rvV {e : Expr} (hc : e.cat = .rvalue) (h : Typed.expr X e true false true = true) (hv : ValTyV X.P.enums true e.ty) : Res true X e :=
  ⟨fun _ => ⟨h, hv⟩, fun h' => by rw [hc] at h'; cases h'⟩

theorem Res.lv {e : Expr} (hc : e.cat = .lvalue) (h : Typed.lvalue X e true false true = true) (hv : ObjTyV X.P.enums true e.ty) : Res true X e :=
  ⟨fun h' => (by rw [hc] at h'; cases h'), fun _ => ⟨h, hv⟩⟩

/-- Pointer arithmetic the slice admits is not on a pointer to a function
(`Slice.checkNoVoidArith`). -/
theorem noVoidArith_nf {es : Array EnumInfo} {loc : SrcPos} {p : Expr} (h : (Slice.checkNoVoidArith es loc p).rejections.isEmpty = true) :
    ∀ r ps, Slice.QualType.sliceV? es p.ty ≠ some (.ptr (.fn r ps)) := by
  intro r ps hq
  unfold Slice.checkNoVoidArith at h
  rw [← Lower.slicePG_eq, sliceP_fn hq] at h; simp [reject_ne] at h

/-- A comparison of pointers to functions the slice admits is `==` or
`!=` (`Slice.checkFnCmp`). -/
theorem fnCmp_eq {es : Array EnumInfo} {loc : SrcPos} {op : CmpOp} {a : Expr} (h : (Slice.checkFnCmp es loc op a).rejections.isEmpty = true)
    {r : Ty} {ps : Slice.TyList} (hq : Slice.QualType.sliceV? es a.ty = some (.ptr (.fn r ps))) :
    (op == .eq) = true ∨ (op == .ne) = true := by
  unfold Slice.checkFnCmp at h
  rw [← Lower.slicePG_eq, sliceP_fn hq] at h
  cases op <;> first | (left; decide) | (right; decide) | simp [reject_ne] at h

/-- A type whose slice type is a pointer to a function (`Ty.fn`) is a
pointer to a function type (the converse needs the slice's signature and
qualifier conditions). -/
theorem fnPtr_shape {es : Array EnumInfo} {q : QualType} {r : Ty} {ps : Slice.TyList} (h : Slice.QualType.slice? es q = some (.ptr (.fn r ps))) :
    ∃ f qs w, q.ty = .pointer (.mk (.function f) qs w) := by
  have h' := Lower.isFnPtr_slice h
  simp only [Slice.Ty.isFnPtr] at h'
  revert h'
  unfold Compile.Lower.isFnPtr
  split
  · rename_i f qs w heq; intro; exact ⟨f, qs, w, heq⟩
  · intro h'; cases h'

theorem ValTy.of_mk {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {rd : Bool}
    (h : (checkExpr es (.mk n ty c loc) false true rd).rejections.isEmpty = true) (hn : ¬ Desig n)
    (hd : ¬ ScalV es ty) (hf : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) : ValTy es ty :=
  (((checkExpr_mk h hf).2.2.resolve_left fun h => hn h.1).2).resolve_right hd

/-- A value the slice admits has a type of `ValTyV true`: a value type of
the slice, or a scalar of `ScalV`. -/
theorem ValTyV.of_mk {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {rd : Bool}
    (h : (checkExpr es (.mk n ty c loc) false true rd).rejections.isEmpty = true) (hn : ¬ Desig n)
    (hf : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) : ValTyV es true ty :=
  (((checkExpr_mk h hf).2.2.resolve_left fun h => hn h.1).2).imp id fun h => ⟨rfl, h⟩

theorem qIsInt_of {ty : QualType} {P : Program} (hv : ValTy P.enums ty) (hT : ty.ty = .int .int) : Typed.qIsInt P.enums ty = true := by
  have := slice_int_of (k := .int) hv (P := P) (by simp [hT, intKindOf])
  simp [Typed.qIsInt, this]

theorem res_logNot (_hS : Setting Γ X) {x : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.logNot x) ty c loc)) (hs : SOk X (.mk (.logNot x) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x) : Res true X (.mk (.logNot x) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode] at hn
  simp only [compNode] at hc
  cases hw with
  | logNot hC hok hx =>
    obtain ⟨hcat, hxc, hxs, hT⟩ := hok
    have hv := ValTy.of_mk hs.check (by simp [Desig]) (not_scalV_of (by simp [hT]))
    obtain ⟨hxe, hxv⟩ := (ih hx (hs.child (by va_kid hs) hn hc (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hxc
    refine Res.rv hcat ?_ hv
    have hi := qIsInt_of (P := X.P) hv hT
    cases hxf : Typed.isFlt x
    · vo_simp [Typed.expr, Typed.fltNode, hxf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
      exact ⟨⟨hxe, by simpa [Typed.isScalar, Typed.tyOf] using isScalarV_of hxv hxs hxf⟩, hi⟩
    · vo_simp [Typed.expr, Typed.fltNode, hxf, ↓reduceIte, Typed.nodeF, hxe, hi, Bool.and_self]

theorem ObjTy.of_mk {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {rd : Bool}
    (h : (checkExpr es (.mk n ty c loc) false true rd).rejections.isEmpty = true) (hn : Desig n) : ObjTyV es true ty :=
  ((checkExpr_mk h fun v hv => by subst hv; exact hn.elim).2.2.resolve_right fun h => h.1 hn).2.imp id
    (Or.imp (fun h => ⟨rfl, h⟩) fun h => ⟨rfl, h⟩)

theorem ObjTy.not_void {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) : q.ty ≠ .void := by
  obtain ⟨t, qs, w⟩ := q
  intro hv; simp only [QualType.ty] at hv; subst hv
  rcases h with h | h | h <;> simp [Slice.QualType.object?, Slice.QualType.compObject?, Slice.QualType.slice?, Slice.QualType.flt?,
    Slice.CType.slice?] at h

theorem ObjTy.not_fun {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) (f : FunType) : q.ty ≠ .function f := by
  obtain ⟨t, qs, w⟩ := q
  intro hv; simp only [QualType.ty] at hv; subst hv
  rcases h with h | h | h <;> simp [Slice.QualType.object?, Slice.QualType.compObject?, Slice.QualType.slice?, Slice.QualType.flt?,
    Slice.CType.slice?] at h

theorem ObjTyV.not_fun {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ObjTyV es vo q) (f : FunType) : q.ty ≠ .function f := by
  rcases h with h | ⟨-, -, h⟩ | ⟨-, h⟩
  · exact h.not_fun f
  · obtain ⟨t, qs, w⟩ := q
    intro hv; simp only [QualType.ty] at hv; subst hv; simp [Slice.volObjTy] at h
  · obtain ⟨p, hp⟩ := h.ptr; rw [hp]; intro h; cases h

theorem isFnPtr_erase (t : CType) : Compile.Lower.isFnPtr t.erase = Compile.Lower.isFnPtr t := by
  cases t
  case pointer p => obtain ⟨pt, pq, pw⟩ := p; cases pt <;> rfl
  all_goals rfl

/-- A type whose `sliceV?` type is a pointer to a function is a pointer to
a function type. -/
theorem fnPtr_shapeV {es : Array EnumInfo} {q : QualType} {r : Ty} {ps : Slice.TyList}
    (h : Slice.QualType.sliceV? es q = some (.ptr (.fn r ps))) :
    ∃ f qs w, q.ty = .pointer (.mk (.function f) qs w) := by
  have h' := Lower.isFnPtr_sliceV h
  simp only [Slice.Ty.isFnPtr] at h'
  revert h'
  unfold Compile.Lower.isFnPtr
  split
  · rename_i f qs w heq; intro; exact ⟨f, qs, w, heq⟩
  · intro h'; cases h'


/-! ### Floating types

A value or designator of a floating type has, in the floats slice, an
unqualified `float` or `double` (`Slice.QualType.flt?`): the floating
types the judgement relates up to typedef names are its floating types. -/

theorem erase_float {t : CType} {k : FloatKind} (h : t.erase = .float k) : t = .float k := by
  cases t <;> simp_all [CType.erase]

/-- A type whose floating form is a floating type of the slice. -/
def FltTy (q : QualType) : Prop := ∀ k, q.ty = .float k → Slice.QualType.flt? q = some k

theorem ValTy.fltTy {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : FltTy q := by
  intro k ht
  rcases h.cases with h' | ⟨_, h', -⟩ | ⟨_, _, h', -⟩ | ⟨k', h', hf, -⟩ | ⟨_, _, h', -⟩ <;> rw [ht] at h' <;> cases h'
  exact hf

theorem ObjTy.fltTy {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) : FltTy q := by
  intro k ht
  rcases h with h | h | h
  · obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at ht; subst ht
    simp [Slice.QualType.object?, Slice.QualType.slice?, Slice.CType.slice?] at h
  · obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at ht; subst ht
    simp [Slice.QualType.compObject?] at h
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h
    have := (flt_parts hk').2.1
    rw [ht] at this; cases this; exact hk'

/-- **Floating types up to typedef names**: two types of the slice whose
erasures agree have one floating type. -/
theorem flt_eq_of_erase {a b : QualType} (ha : FltTy a) (hb : FltTy b) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.flt? a = Slice.QualType.flt? b := by
  by_cases hfa : ∃ k, a.ty = .float k
  · obtain ⟨k, hk⟩ := hfa
    have hbk : b.ty = .float k := erase_float (by rw [← h, hk]; rfl)
    rw [ha k hk, hb k hbk]
  · have hfb : ∀ k, b.ty ≠ .float k := fun k hk => hfa ⟨k, erase_float (by rw [h, hk]; rfl)⟩
    rw [flt_none (fun k hk => hfa ⟨k, hk⟩), flt_none hfb]

/-- A type of the slice that is not a floating type of the slice has no
floating form. -/
theorem not_float_of {q : QualType} (h : FltTy q) (hf : (Slice.QualType.flt? q).isSome = false) :
    ∀ k, q.ty ≠ .float k := fun k hk => by rw [h k hk] at hf; cases hf

/-- The floating kind and arithmetic of a floating type of the slice. -/
theorem fltArith_of {P : Program} {fk : FloatKind} {k : ArithKind}
    (ha : arithKindOf Target.x86_64_linux P (.float fk) = some k) (hfk : fk ≠ .longDouble) :
    Typed.fltArithOk k (some fk) = true ∧ Slice.fltKind k = true ∧ Slice.intKind k = false := by
  cases fk
  · simp only [arithKindOf, Option.some.injEq] at ha; subst ha; decide
  · simp only [arithKindOf, Option.some.injEq] at ha; subst ha; decide
  · exact absurd rfl hfk

/-- A floating arithmetic of the slice is that of a floating type. -/
theorem float_of_fltKind {P : Program} {t : CType} {k : ArithKind}
    (ha : arithKindOf Target.x86_64_linux P t = some k) (hk : Slice.fltKind k = true) : ∃ fk, t = .float fk := by
  cases t
  case float fk => exact ⟨fk, rfl⟩
  all_goals
    simp only [arithKindOf] at ha
    obtain ⟨ik, -, rfl⟩ := Option.map_eq_some_iff.1 ha
    split at hk <;> simp [Slice.fltKind] at hk

theorem kind_complexOf {k : ArithKind} (hk : (Slice.intKind k || Slice.fltKind k) = true) : k.complexOf? = none := by
  cases k <;> simp_all [Slice.intKind, Slice.fltKind, ArithKind.complexOf?]

theorem res_varLocal (hS : Setting Γ X) {x : String} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.var (.local x)) ty c loc)) (hs : SOk X (.mk (.var (.local x)) ty c loc)) :
    Res true X (.mk (.var (.local x)) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have ho := ObjTy.of_mk hs.check trivial
  cases hw with
  | varLocal hC hcat hsc hvm hvn hT =>
    refine Res.lv hcat ?_ ho
    vo_simp [Typed.lvalue, Typed.Ctx.varTy, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hS.vars ▸ hvm, by simp [hvn]⟩

theorem res_varGlobal (hS : Setting Γ X) {s : String} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.var (.global s)) ty c loc)) (hs : SOk X (.mk (.var (.global s)) ty c loc)) :
    Res true X (.mk (.var (.global s)) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have ho := ObjTy.of_mk hs.check trivial
  cases hw with
  | varGlobal hC hcat hg hgs hq hcomp =>
    exact Res.lv hcat (by simpa [Typed.lvalue] using declLinkage_of_global (hS.prog ▸ hg) hgs) ho
  | varFunction hC hcat hf hfs hq hcomp =>
    exact Res.lv hcat (by simpa [Typed.lvalue] using declLinkage_of_fun (hS.prog ▸ hf) hfs) ho

theorem res_stringLit (hS : Setting Γ X) {s : String} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.stringLit s) ty c loc)) (hs : SOk X (.mk (.stringLit s) ty c loc)) :
    Res true X (.mk (.stringLit s) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have ho := ObjTy.of_mk hs.check trivial
  cases hw with
  | stringLit hC hcat hsd hsym _ =>
    rw [hS.prog] at hsd
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hsd
    have hk := Slice.strOk_of_stringsOk hS.strs hi
    simp only [Slice.strOk, Bool.and_eq_true, hsym] at hk
    refine Res.lv hcat ?_ ho
    vo_simp [Typed.lvalue, hk.1.1.1.1, Bool.true_and]
    exact List.any_eq_true.2 ⟨_, hsd, by simp [hsym]⟩ |> (Array.any_toList ▸ ·)

theorem constOk_of {es : Array EnumInfo} {ty : QualType} {k : IntKind} {v : Int} (hk : Slice.QualType.slice? es ty = some (.int k))
    (h : Representable Target.x86_64_linux k v) : (Typed.qIsIntTy es ty && Typed.constOk es ty v) = true := by
  simp only [Typed.qIsIntTy, Typed.constOk, hk, Bool.true_and, decide_eq_true_eq]
  exact inRange_of_representable h

theorem typed_intConst (hS : Setting Γ X) {v : Int} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.intConst v) ty c loc)) (hv : ValTy X.P.enums ty) :
    Typed.expr X (.mk (.intConst v) ty c loc) true false true = true := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  cases hw with
  | intConst hC hok =>
    obtain ⟨-, hm⟩ := hok
    vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node']
    rcases ValTy.cases hv with h | ⟨k, hk, hsk⟩ | ⟨p, τ, hp, -⟩ | ⟨fk, hp, -⟩ | ⟨_, _, hp, -, hsk⟩
    · rw [h] at hm; simp [intKindOf] at hm
    · rw [hk] at hm; simp only [intKindOf] at hm
      exact constOk_of hsk hm
    · rw [hp] at hm; simp [intKindOf] at hm
    · rw [hp] at hm; simp [intKindOf] at hm
    · have hik := intKindOf_of_slice hsk
      rw [hp] at hm hik; simp only [hik] at hm
      exact constOk_of hsk hm

theorem res_intConst (hS : Setting Γ X) {v : Int} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.intConst v) ty c loc)) (hs : SOk X (.mk (.intConst v) ty c loc)) :
    Res true X (.mk (.intConst v) ty c loc) := by
  have hv := ValTy.of_mk hs.check (by simp [Desig]) (not_scalV_of fun p hp => by
    cases hw with
    | intConst hC hok => obtain ⟨-, hm⟩ := hok; rw [hp] at hm; simp [intKindOf] at hm)
  have hcat : ExprWT Γ (.mk (.intConst v) ty c loc) → c = .rvalue := by
    intro hw; cases hw with
    | intConst hC hok => exact hok.1
  exact Res.rv (hcat hw) (typed_intConst hS hw hv) hv

theorem typed_sizeofType (hS : Setting Γ X) {A : QualType} {v : Nat} {e : Bool} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.sizeofType A v e) ty c loc)) (hv : ValTy X.P.enums ty) :
    Typed.expr X (.mk (.sizeofType A v e) ty c loc) true false true = true := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  cases hw with
  | sizeofType hC hok =>
    obtain ⟨-, hT, -, -, -, hr⟩ := hok
    vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node']
    exact constOk_of (slice_int_of hv (P := X.P) (by simp [hT, intKindOf])) hr

theorem res_sizeofType (hS : Setting Γ X) {A : QualType} {v : Nat} {e : Bool} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.sizeofType A v e) ty c loc)) (hs : SOk X (.mk (.sizeofType A v e) ty c loc)) :
    Res true X (.mk (.sizeofType A v e) ty c loc) := by
  have hv := ValTy.of_mk hs.check (by simp [Desig]) (not_scalV_of fun p hp => by
    cases hw with
    | sizeofType hC hok => obtain ⟨-, hT, -⟩ := hok; rw [hp] at hT; simp at hT)
  have hcat : ExprWT Γ (.mk (.sizeofType A v e) ty c loc) → c = .rvalue := by
    intro hw; cases hw with
    | sizeofType hC hok => exact hok.1
  exact Res.rv (hcat hw) (typed_sizeofType hS hw hv) hv

theorem res_alignofType (hS : Setting Γ X) {A : QualType} {v : Nat} {e : Bool} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.alignofType A v e) ty c loc)) (hs : SOk X (.mk (.alignofType A v e) ty c loc)) :
    Res true X (.mk (.alignofType A v e) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  cases hw with
  | alignofType hC hok =>
    obtain ⟨hcat, hT, -, -, -, hr⟩ := hok
    have hv := ValTy.of_mk hs.check (by simp [Desig]) (not_scalV_of fun p hp => by rw [hp] at hT; simp at hT)
    refine Res.rv hcat ?_ hv
    vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node']
    exact constOk_of (slice_int_of hv (P := X.P) (by simp [hT, intKindOf])) hr

theorem res_logic (_hS : Setting Γ X) {a b : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (and : Bool)
    (hw : ExprWT Γ (.mk (if and then .logAnd a b else .logOr a b) ty c loc))
    (hs : SOk X (.mk (if and then .logAnd a b else .logOr a b) ty c loc))
    (iha : ExprWT Γ a → SOk X a → Res true X a) (ihb : ExprWT Γ b → SOk X b → Res true X b) :
    Res true X (.mk (if and then .logAnd a b else .logOr a b) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have hv := fun hT : ty.ty = .int .int => ValTy.of_mk hs.check (by cases and <;> simp [Desig])
    (not_scalV_of (by simp [hT])) (by cases and <;> intro _ h <;> cases h)
  have hn := (checkExpr_mk hs.check (by cases and <;> intro _ h <;> cases h)).2.1
  have hc := compNode_of hs.comp
  cases and <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hw hs hn hc ⊢ <;>
    simp only [checkNode, compNode, rej_append, isEmpty_append] at hn hc
  · cases hw with
    | logOr hC hok ha hb =>
      obtain ⟨hcat, hac, hbc, has, hbs, hT⟩ := hok
      obtain ⟨hae, hav⟩ := (iha ha (hs.child (by va_kid hs) hn.1 hc.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hac
      obtain ⟨hbe, hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hbc
      replace hv := hv hT
      refine Res.rv hcat ?_ hv
      have hi := qIsInt_of (P := X.P) hv hT
      cases hf : (Typed.isFlt a || Typed.isFlt b)
      · simp only [Bool.or_eq_false_iff] at hf
        vo_simp [Typed.expr, Typed.fltNode, hf.1, hf.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Typed.node', Bool.and_eq_true]
        exact ⟨⟨⟨⟨hae, hbe⟩, by simpa [Typed.isScalar, Typed.tyOf] using isScalarV_of hav has hf.1⟩,
          by simpa [Typed.isScalar, Typed.tyOf] using isScalarV_of hbv hbs hf.2⟩, hi⟩
      · have h1 : (Typed.isScalar X.P.enums a true || Typed.isFlt a) = true := by
          simpa [Typed.isScalar, Typed.tyOf, Typed.isFlt, Typed.fltOf] using isScalarFV_of hav has
        have h2 : (Typed.isScalar X.P.enums b true || Typed.isFlt b) = true := by
          simpa [Typed.isScalar, Typed.tyOf, Typed.isFlt, Typed.fltOf] using isScalarFV_of hbv hbs
        vo_simp [Typed.expr, Typed.fltNode, hf, ↓reduceIte, Typed.nodeF, hae, hbe, h1, h2, hi, Bool.and_self]
  · cases hw with
    | logAnd hC hok ha hb =>
      obtain ⟨hcat, hac, hbc, has, hbs, hT⟩ := hok
      obtain ⟨hae, hav⟩ := (iha ha (hs.child (by va_kid hs) hn.1 hc.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hac
      obtain ⟨hbe, hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hbc
      replace hv := hv hT
      refine Res.rv hcat ?_ hv
      have hi := qIsInt_of (P := X.P) hv hT
      cases hf : (Typed.isFlt a || Typed.isFlt b)
      · simp only [Bool.or_eq_false_iff] at hf
        vo_simp [Typed.expr, Typed.fltNode, hf.1, hf.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Typed.node', Bool.and_eq_true]
        exact ⟨⟨⟨⟨hae, hbe⟩, by simpa [Typed.isScalar, Typed.tyOf] using isScalarV_of hav has hf.1⟩,
          by simpa [Typed.isScalar, Typed.tyOf] using isScalarV_of hbv hbs hf.2⟩, hi⟩
      · have h1 : (Typed.isScalar X.P.enums a true || Typed.isFlt a) = true := by
          simpa [Typed.isScalar, Typed.tyOf, Typed.isFlt, Typed.fltOf] using isScalarFV_of hav has
        have h2 : (Typed.isScalar X.P.enums b true || Typed.isFlt b) = true := by
          simpa [Typed.isScalar, Typed.tyOf, Typed.isFlt, Typed.fltOf] using isScalarFV_of hbv hbs
        vo_simp [Typed.expr, Typed.fltNode, hf, ↓reduceIte, Typed.nodeF, hae, hbe, h1, h2, hi, Bool.and_self]

/-- The pointer a dereference designates through, at the view with the
pointers to volatile (`sliceV?`): an object pointer, or a pointer to a
function. -/
theorem isPtrFnV_ofV {es : Array EnumInfo} {p : Expr} (h : ValTyV es true p.ty) (hp : isPointerTy p.ty.ty = true) :
    (Typed.isPtr es p true || (Slice.QualType.sliceV? es p.ty).any Slice.Ty.isFnPtr) = true := by
  rcases h with h | ⟨-, h | h⟩
  · rw [isPtr_vo h.sliceV, h.sliceV]
    have := isPtrFn_of h hp
    simpa [Typed.qIsPtr, Typed.qIsFnPtr, Typed.isPtr, Typed.tyOf] using this
  · simp [h.isPtr]
  · obtain ⟨hf, hs, -⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
    have := (Lower.isFnPtr_sliceV hτ).symm.trans hf
    simp [hτ, this]

/-- `isPtrFnV_ofV` at `Typed`'s function-pointer view at `vol := true`
(`Typed.isFnPtrE`). -/
theorem isPtrFnV_of {es : Array EnumInfo} {p : Expr} (h : ValTyV es true p.ty) (hp : isPointerTy p.ty.ty = true) :
    (Typed.isPtr es p true || Typed.isFnPtrE es p true) = true :=
  isPtrFnV_ofV h hp

theorem isPtrFnV_of' {es : Array EnumInfo} {q : QualType} (h : ValTyV es true q) (hp : Check.isPointerTy q.ty = true) :
    (Typed.qIsPtr es q true || Typed.qIsFnPtr es q true) = true := by
  obtain ⟨τ, hτ⟩ := ptrV_of h hp
  cases τ <;> simp [Typed.qIsPtr, Typed.qIsFnPtr, hτ, Slice.Ty.isFnPtr]

theorem res_deref (_hS : Setting Γ X) {x : Expr} {sb : Bool} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.deref x sb) ty c loc)) (hs : SOk X (.mk (.deref x sb) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x) : Res true X (.mk (.deref x sb) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have ho := ObjTy.of_mk hs.check trivial
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode] at hc
  cases hw with
  | deref hC hok hx =>
    obtain ⟨hcat, hxc, -, hm⟩ := hok
    obtain ⟨hxe, hxv⟩ := (ih hx (hs.child (by va_kid hs) hn.2 hc (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hxc
    refine Res.lv hcat ?_ ho
    simp only [Typed.lvalue, Bool.and_eq_true]
    refine ⟨hxe, isPtrFnV_of hxv ?_⟩
    split at hm
    · rename_i q hq; simp [hq, isPointerTy]
    · cases hm

/-- **The address of a function designator** the slice admits is a
pointer to the function's type, at `sliceV?` (C17 6.5.3.2p3). -/
theorem addrOf_fn_sigV {es : Array LeanCFrontend.Ast.EnumInfo} {loc : SrcPos} {ty : QualType} {x : Expr} {f : FunType} {rd : Bool} (hx : x.ty.ty = .function f)
    (h : (checkNode es loc ty rd (.addrOf x) true).rejections.isEmpty = true) :
    ∃ r ps, Slice.QualType.sliceV? es ty = some (.ptr (.fn r ps)) ∧
      Slice.CType.sliceV? es (.pointer x.ty) = some (.ptr (.fn r ps)) := by
  simp only [checkNode, hx, rej_append, isEmpty_append] at h
  obtain ⟨⟨-, hk⟩, -⟩ := h
  split at hk
  · rename_i r ps hr
    split at hk
    · rename_i he
      simp only [beq_iff_eq] at he
      exact ⟨r, ps, Lower.sliceV_of_sliceP hr, he⟩
    · simp [reject_ne] at hk
  · simp [reject_ne] at hk

/-- **A function designator's decay** the slice admits is a pointer to
the function's type, at `sliceV?` (C17 6.3.2.1p4). -/
theorem fnDecay_sigV {es : Array EnumInfo} {loc : SrcPos} {src dst : QualType} {fl n : Bool}
    (h : (Slice.checkConv es loc .functionDecay src dst fl (nullSrc := n)).rejections.isEmpty = true) :
    ∃ r ps, Slice.QualType.sliceV? es dst = some (.ptr (.fn r ps)) ∧
      Slice.CType.sliceV? es (.pointer src) = some (.ptr (.fn r ps)) := by
  simp only [Slice.checkConv] at h
  split at h
  · rename_i r ps hr
    split at h
    · rename_i he
      simp only [beq_iff_eq] at he
      exact ⟨r, ps, Lower.sliceV_of_sliceP hr, he⟩
    · simp [reject_ne] at h
  · simp [reject_ne] at h

theorem res_addrOf (hS : Setting Γ X) {x : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.addrOf x) ty c loc)) (hs : SOk X (.mk (.addrOf x) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x)
    (ihp : ∀ p sb, x.node = .deref p sb → ExprWT Γ p → SOk X p → Res true X p) : Res true X (.mk (.addrOf x) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have hxnv := addrOf_vol (volForbidden_none (checkExpr_mk hs.check).1)
  have hn0 := (checkExpr_mk hs.check).2.1
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  replace hc := hc.2
  have hsub : ∀ s ∈ C.exprRefs x, s ∈ C.exprRefs (.mk (.addrOf x) ty c loc) := by
    intro s h; simp [C.exprRefs, C.nodeRefs, h]
  cases hw with
  | addrOf hC hok hreg hx =>
    obtain ⟨hcat, hxc, -, -, hT⟩ := hok
    refine Res.rvV hcat ?_ hv
    vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
    split at hn
    · -- Of a function designator (`&f`, `&*fp`; fn-ptr F3b-i), as its decay.
      rename_i f hfun
      simp only [rej_append, isEmpty_append] at hn
      obtain ⟨-, hd⟩ := hn
      have hT' : Typed.qIsFnPtr X.P.enums ty true = true ∧ Slice.QualType.sliceV? X.P.enums ty = Slice.CType.sliceV? X.P.enums (.pointer x.ty) := by
        obtain ⟨r, ps, h1, h2⟩ := addrOf_fn_sigV hfun hn0
        exact ⟨by simp [Typed.qIsFnPtr, h1, Slice.Ty.isFnPtr], h1.trans h2.symm⟩
      have hl : Typed.lvalue X x true false true = true ∧ Typed.fnDesignator x = true := by
        obtain ⟨xn, xt, xc, xl⟩ := x
        cases xn
        case var v =>
          rcases v with x | ⟨f, _ | n⟩
          · simp [Slice.checkFnDesignator, reject_ne] at hd
          · refine ⟨?_, rfl⟩
            cases hx with
            | varGlobal hC' hcat' hg hgs hq hcomp =>
              simpa [Typed.lvalue] using declLinkage_of_global (hS.prog ▸ hg) hgs
            | varFunction hC' hcat' hf hfs hq hcomp =>
              simpa [Typed.lvalue] using declLinkage_of_fun (hS.prog ▸ hf) hfs
          · simp [Slice.checkFnDesignator, reject_ne] at hd
        case deref p sb =>
          simp only [Slice.checkFnDesignator] at hd
          refine ⟨?_, rfl⟩
          cases hx with
          | deref hC' hok' hp =>
            obtain ⟨-, hpc, -, hm⟩ := hok'
            have hcp := compNode_of hc
            simp only [compNode] at hcp
            have hsp : SOk X p := ⟨⟨_, hd⟩, hcp, fun s h => hs.refs s (hsub s (by
              simp [C.exprRefs, C.nodeRefs, h])), by va_kid hs⟩
            obtain ⟨hpe, hpv⟩ := (ihp p sb rfl hp hsp).1 hpc
            simp only [Typed.lvalue, Bool.and_eq_true]
            refine ⟨hpe, isPtrFnV_of hpv ?_⟩
            split at hm
            · rename_i q hq; simp [hq, isPointerTy]
            · cases hm
        all_goals simp [Slice.checkFnDesignator, reject_ne] at hd
      refine ⟨⟨hl.1, ?_⟩, hxnv⟩
      simp [hl.2, hT'.1, hT'.2]
    · -- Of an object.
      rename_i hnf
      simp only [rej_append, isEmpty_append] at hn
      obtain ⟨hxl, hxo⟩ := (ih hx (hs.child (by va_kid hs) hn.2 hc (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).2 hxc
      obtain ⟨τ, hτ⟩ := ptrV_of hv (by rw [← isPointerTy_erase, hT]; rfl)
      refine ⟨⟨hxl, Bool.or_eq_true_iff.2 (.inl ?_)⟩, hxnv⟩
      cases τ with
      | fn r ps =>
        exfalso
        -- The pointee is no function: `x` designates an object.
        have hf0 := isFnPtr_of_sliceV_fn hτ
        obtain ⟨f, qs, w, hf⟩ : ∃ f qs w, ty.ty = .pointer (.mk (.function f) qs w) := by
          revert hf0; unfold Slice.CType.isFnPtr; split
          · rename_i f qs w heq; intro; exact ⟨f, qs, w, heq⟩
          · intro h; cases h
        rw [hf] at hT
        generalize x.ty = xty at hxo hT
        obtain ⟨xt, xq, xw⟩ := xty
        simp only [CType.erase, QualType.erase, CType.pointer.injEq, QualType.mk.injEq] at hT
        cases xt <;> simp [CType.erase] at hT
        exact ObjTyV.not_fun hxo _ rfl
      | _ => simp [Typed.qIsPtr, hτ]

theorem res_member (_hS : Setting Γ X) {x : Expr} {cc i : Nat} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.member x cc i) ty c loc)) (hs : SOk X (.mk (.member x cc i) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x) : Res true X (.mk (.member x cc i) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  replace ih := fun hw hs' hp => (ih hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  have ho := ObjTy.of_mk hs.check trivial
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | member hC hok hx =>
    obtain ⟨hcat, hxt, -⟩ := hok
    have hr := ih hx (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))
      (not_scalV_of fun p hp => by rw [hp] at hxt; cases hxt)
    cases c with
    | rvalue =>
      obtain ⟨-, hxv⟩ := hr.1 hcat.symm
      rcases ValTy.cases hxv with h | ⟨k, h, -⟩ | ⟨p, τ, h, -⟩ | ⟨k, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [h] at hxt <;> cases hxt
    | lvalue =>
      obtain ⟨hxl, -⟩ := hr.2 hcat.symm
      refine Res.lv rfl ?_ ho
      vo_simp [Typed.lvalue, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hxl, hcat.symm⟩, ?_⟩
      have hm := hc.1
      unfold Slice.checkMember at hm
      split at hm
      · split at hm
        · rename_i mb hmb
          split at hm
          · rename_i hlt
            simp only [Typed.memberOk, hmb, decide_eq_true_eq]
            exact of_decide_eq_true hlt
          · simp [reject_ne] at hm
        · simp [reject_ne] at hm
      · simp [reject_ne] at hm

theorem intKind_complexOf {k : ArithKind} (hk : Slice.intKind k = true) : k.complexOf? = none := by
  cases k <;> simp_all [Slice.intKind, ArithKind.complexOf?]

theorem slice_eq_val {es : Array EnumInfo} {a b : QualType} (ha : ValTy es a) (hb : ValTy es b) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.slice? es a = Slice.QualType.slice? es b := ValTy.slice_eq ha hb h

/-- The slice type of a value of a promoted integer kind of the slice, by
its judgement's arithmetic kind. -/
theorem slice_of_arithKind {q : QualType} {k : ArithKind} {P : Program} (hv : ValTy P.enums q)
    (ha : arithKindOf Target.x86_64_linux P q.ty = some k) (hf : ∀ fk, q.ty ≠ .float fk) :
    ∃ ik, Slice.QualType.slice? P.enums q = some (.int ik) := by
  rcases ValTy.cases hv with h | ⟨ik, h, hs⟩ | ⟨p, τ, h, -⟩ | ⟨fk, h, -⟩ | ⟨_, ik, -, -, hs⟩
  · rw [h] at ha; simp [arithKindOf, intKindOf] at ha
  · exact ⟨ik, hs⟩
  · rw [h] at ha; simp [arithKindOf, intKindOf] at ha
  · exact absurd h (hf fk)
  · exact ⟨ik, hs⟩

theorem not_float_erase {a b : QualType} (h : a.ty.erase = b.ty.erase) (hb : ∀ k, b.ty ≠ .float k) :
    ∀ k, a.ty ≠ .float k := fun k hk => hb k (erase_float (by rw [← h, hk]; rfl))

theorem not_ptr_erase {a b : QualType} (h : a.ty.erase = b.ty.erase) (hb : ∀ p, b.ty ≠ .pointer p) :
    ∀ p, a.ty ≠ .pointer p := fun p hp => by
  rw [hp] at h; simp only [CType.erase] at h
  obtain ⟨p', hp'⟩ := erase_pointer h.symm
  exact hb p' hp'

theorem arith_not_ptr {T : Target} {P : Program} {t : CType} {k : ArithKind} (h : arithKindOf T P t = some k) :
    ∀ p, t ≠ .pointer p := by
  intro p hp; subst hp; simp [arithKindOf, intKindOf] at h

theorem isFlt_of_ty {e : Expr} (h : ∀ k, e.ty.ty ≠ .float k) : Typed.isFlt e = false := by
  simp [Typed.isFlt, Typed.fltOf, flt_none h]

/-- A floating comparison of the slice is made in its operands' type. -/
theorem fltCmp_of {P : Program} {fk : FloatKind} {k : CmpKind}
    (ha : (arithKindOf Target.x86_64_linux P (.float fk)).map cmpKindOf = some k) (hfk : fk ≠ .longDouble) :
    Typed.fltCmpOk k (some fk) = true := by
  cases fk
  · simp only [arithKindOf, Option.map_some, Option.some.injEq] at ha; subst ha; decide
  · simp only [arithKindOf, Option.map_some, Option.some.injEq] at ha; subst ha; decide
  · exact absurd rfl hfk

theorem res_unary (hS : Setting Γ X) {op : UnaryArith} {k : ArithKind} {x : Expr} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} (hw : ExprWT Γ (.mk (.unary op k x) ty c loc)) (hs : SOk X (.mk (.unary op k x) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x) : Res true X (.mk (.unary op k x) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  replace ih := fun hw hs' hp => (ih hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  have hv := fun hd => ValTy.of_mk hs.check (by simp [Desig]) hd
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode] at hc
  have hk : (Slice.intKind k || op == .neg && Slice.fltKind k) = true := ite_ok hn.1
  have hk2 : (Slice.intKind k || Slice.fltKind k) = true := by
    revert hk; cases Slice.intKind k <;> cases Slice.fltKind k <;> simp
  cases hw with
  | unary hC hok hx =>
    obtain ⟨hcat, hxc, -, hm⟩ := hok
    rw [kind_complexOf hk2] at hm
    obtain ⟨-, hTe, -, hak, -⟩ := hm
    replace hv := hv (not_scalV_of (arith_not_ptr hak))
    obtain ⟨hxe, hxv⟩ := (ih hx (hs.child (by va_kid hs) hn.2 hc (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))
      (not_scalV_of (not_ptr_erase hTe.symm (arith_not_ptr hak)))).1 hxc
    refine Res.rv hcat ?_ hv
    cases hxf : Typed.isFlt x
    · have hnt := not_float_erase hTe (not_float_of hxv.fltTy hxf)
      have hik : Slice.intKind k = true := by
        cases hi : Slice.intKind k
        · rw [hi, Bool.false_or, Bool.and_eq_true] at hk
          obtain ⟨fk, hfk⟩ := float_of_fltKind hak hk.2
          exact absurd hfk (hnt fk)
        · rfl
      obtain ⟨ik, hik'⟩ := slice_of_arithKind hv hak hnt
      have heq : Slice.QualType.slice? X.P.enums ty = Slice.QualType.slice? X.P.enums x.ty := slice_eq_val hv hxv hTe
      vo_simp [Typed.expr, Typed.fltNode, hxf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Typed.tyOf, Typed.isIntTy, beq_iff_eq]
      exact ⟨⟨⟨heq ▸ arithOk_of hik' hak hik, hxe⟩, isIntTy_of_slice (heq ▸ hik')⟩, heq⟩
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hxf
      obtain ⟨-, hxt, hfk'⟩ := flt_parts hfk
      have hty : ty.ty = .float fk := erase_float (hTe.trans (by rw [hxt]; rfl))
      rw [hty] at hak
      obtain ⟨hfa, -, hil⟩ := fltArith_of hak hfk'
      have hop : op = .neg := by
        cases op
        · rfl
        · exfalso; revert hk; rw [hil, (fltArith_of hak hfk').2.1]; decide
      subst hop
      have hfty : Slice.QualType.flt? ty = some fk := hv.fltTy fk hty
      vo_simp [Typed.expr, Typed.fltNode, hxf, ↓reduceIte, Typed.nodeF, hfk, hfty, hxe, hfa, beq_self_eq_true,
        Bool.and_self]

theorem erase_parts {a b : QualType} (h : a.erase = b.erase) : a.ty.erase = b.ty.erase ∧ a.quals = b.quals := by
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [QualType.erase, QualType.mk.injEq] at h
  exact ⟨h.1, h.2.1⟩

theorem discarded_rvalue {e : Expr} (h : (Slice.checkDiscarded e).rejections.isEmpty = true) : e.cat = .rvalue := by
  unfold Slice.checkDiscarded at h
  split at h
  · assumption
  · simp [reject_ne] at h

theorem res_arith (hS : Setting Γ X) {op : ArithOp} {k : ArithKind} {a b : Expr} {fe : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.arith op k a b fe) ty c loc)) (hs : SOk X (.mk (.arith op k a b fe) ty c loc))
    (iha : ExprWT Γ a → SOk X a → Res true X a) (ihb : ExprWT Γ b → SOk X b → Res true X b) :
    Res true X (.mk (.arith op k a b fe) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  replace iha := fun hw hs' hp => (iha hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  replace ihb := fun hw hs' hp => (ihb hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  have hv := fun hd => ValTy.of_mk hs.check (by simp [Desig]) hd
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  have hk : (Slice.intKind k || Slice.fltKind k && Slice.fltOp op) = true := ite_ok hn.1.1
  have hk2 : (Slice.intKind k || Slice.fltKind k) = true := by
    revert hk; cases Slice.intKind k <;> cases Slice.fltKind k <;> simp
  cases hw with
  | arith hC hok ha hb =>
    obtain ⟨hcat, hac, hbc, hm⟩ := hok
    rw [kind_complexOf hk2] at hm
    obtain ⟨-, -, -, hak, hlT, hr, -⟩ := hm
    replace hv := hv (not_scalV_of (arith_not_ptr hak))
    obtain ⟨hae, hav⟩ := (iha ha (hs.child (by va_kid hs) hn.1.2 hc.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))
      (not_scalV_of (not_ptr_erase hlT (arith_not_ptr hak)))).1 hac
    have hbp : ¬ ScalV X.P.enums b.ty := not_scalV_of fun p hp => by
      cases hsh : op.isShift <;> simp only [hsh, ite_true, ite_false, Bool.false_eq_true] at hr
      · exact not_ptr_erase (hr.trans hlT.symm) (not_ptr_erase hlT (arith_not_ptr hak)) p hp
      · rw [hp] at hr; simp [isIntegerTy, intKindOf] at hr
    obtain ⟨hbe, hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h])) hbp).1 hbc
    refine Res.rv hcat ?_ hv
    cases haf : Typed.isFlt a
    · have hnt := not_float_erase hlT.symm (not_float_of hav.fltTy haf)
      have hik : Slice.intKind k = true := by
        cases hi : Slice.intKind k
        · rw [hi, Bool.false_or, Bool.and_eq_true] at hk
          obtain ⟨fk, hfk⟩ := float_of_fltKind hak hk.1
          exact absurd hfk (hnt fk)
        · rfl
      obtain ⟨ik, hik'⟩ := slice_of_arithKind hv hak hnt
      have heq : Slice.QualType.slice? X.P.enums ty = Slice.QualType.slice? X.P.enums a.ty := slice_eq_val hv hav hlT.symm
      have hro : Typed.rightOk X.P.enums op a b = true := by
        cases op <;> simp only [ArithOp.isShift, ite_true, ite_false, Bool.false_eq_true, ite_false] at hr <;>
          simp only [Typed.rightOk, Typed.tyOf, beq_iff_eq, Typed.isIntTy]
        all_goals first
          | exact isIntTy_of hbv hr.2
          | exact slice_eq_val hbv hav (hr.trans hlT.symm)
      vo_simp [Typed.expr, Typed.fltNode, haf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Typed.tyOf, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨heq ▸ arithOk_of hik' hak hik, hae⟩, hbe⟩, isIntTy_of_slice (heq ▸ hik')⟩, hro⟩, heq⟩
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 haf
      obtain ⟨-, hat, hfk'⟩ := flt_parts hfk
      have hty : ty.ty = .float fk := erase_float (hlT.symm.trans (by rw [hat]; rfl))
      rw [hty] at hak
      obtain ⟨hfa, hfl, hil⟩ := fltArith_of hak hfk'
      have hop : Slice.fltOp op = true := by
        rw [hil, hfl, Bool.false_or, Bool.true_and] at hk; exact hk
      have hns : op.isShift = false := by cases op <;> simp_all [Slice.fltOp, ArithOp.isShift]
      rw [hns] at hr
      simp only [Bool.false_eq_true, ite_false] at hr
      have hbt : b.ty.ty = .float fk := erase_float (hr.trans (by rw [hty]; rfl))
      have hfb : Typed.fltOf b = some fk := hbv.fltTy fk hbt
      have hfty : Slice.QualType.flt? ty = some fk := hv.fltTy fk hty
      vo_simp [Typed.expr, Typed.fltNode, haf, ↓reduceIte, Typed.nodeF, hfk, hfb, hfty, hop, hfa, hae, hbe,
        beq_self_eq_true, Bool.and_self]

theorem cmpOk_of {q : QualType} {ik : IntKind} {k : CmpKind} {P : Program}
    (hq : Slice.QualType.slice? P.enums q = some (.int ik)) (hp : isPromotedArith Target.x86_64_linux q.ty = true)
    (hk : (arithKindOf Target.x86_64_linux P q.ty).map cmpKindOf = some k) :
    Typed.cmpOk k (Slice.QualType.slice? P.enums q) = true := by
  obtain he : q.ty = .int ik := by
    rcases slice_ty_eq hq with he | ⟨_, he, -⟩
    · exact he
    · rw [he] at hp; simp [isPromotedArith] at hp
  rw [he] at hp hk
  rw [hq]
  simp only [arithKindOf, intKindOf, Option.map_some, Option.some.injEq] at hk
  have hb : ik ≠ .bool := by
    intro h; subst h; revert hp; decide
  simp only [Typed.cmpOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by cases ik <;> first | rfl | exact absurd rfl hb, ?_⟩
  rw [← hk]; split <;> rfl

theorem res_cmp (hS : Setting Γ X) {op : CmpOp} {k : CmpKind} {a b : Expr} {fe : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.cmp op k a b fe) ty c loc)) (hs : SOk X (.mk (.cmp op k a b fe) ty c loc))
    (iha : ExprWT Γ a → SOk X a → Res true X a) (ihb : ExprWT Γ b → SOk X b → Res true X b) :
    Res true X (.mk (.cmp op k a b fe) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  have hk : (Slice.cmpKind k || Slice.fltCmpKind k) = true := ite_ok hn.1.1.1
  have hfc := hn.1.1.2
  cases hw with
  | cmp hC hok ha hb =>
    obtain ⟨hcat, hac, hbc, hT, -, -, hab, hm⟩ := hok
    have hv := ValTy.of_mk hs.check (by simp [Desig]) (not_scalV_of (by simp [hT]))
    obtain ⟨hae, hav⟩ := (iha ha (hs.child (by va_kid hs) hn.1.2 hc.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hac
    obtain ⟨hbe, hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hbc
    refine Res.rv hcat ?_ hv
    have hi : Typed.qIsInt X.P.enums ty = true := qIsInt_of (P := X.P) hv hT
    cases k
    case pointer =>
      simp only [ite_true] at hm
      have hpa : isPointerTy a.ty.ty = true := by
        rcases hav with hav | ⟨-, hsa⟩
        · rcases ValTy.cases hav with h | ⟨k, h, -⟩ | ⟨p, τ, h, -⟩ | ⟨k, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [h] at hm ⊢ <;>
            simp_all [isPointerTy]
        · obtain ⟨p, hp⟩ := hsa.ptr; simp [hp, isPointerTy]
      have hpb : isPointerTy b.ty.ty = true := by rw [← isPointerTy_erase, ← hab, isPointerTy_erase]; exact hpa
      obtain ⟨τ, hτ⟩ := ptrV_of hav hpa
      obtain ⟨σ, hσ⟩ := ptrV_of hbv hpb
      have hfe : (Slice.Ty.ptr τ).isFnPtr = (Slice.Ty.ptr σ).isFnPtr := by
        rw [← Lower.isFnPtr_sliceV hτ, ← Lower.isFnPtr_sliceV hσ, ← isFnPtr_erase, hab, isFnPtr_erase]
      have haf : Typed.isFlt a = false := isFlt_of_ty fun k h => by rw [h] at hpa; cases hpa
      vo_simp [Typed.expr, Typed.fltNode, haf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true]
      refine ⟨⟨⟨hae, hbe⟩, ?_⟩, hi⟩
      cases τ <;> cases σ <;> simp only [Slice.Ty.isFnPtr, Bool.false_eq_true, reduceCtorEq] at hfe
      case fn.fn r ps r' ps' =>
        refine .inr ⟨⟨fnCmp_eq hfc hτ, ?_⟩, ?_⟩
        · simp [Typed.isFnPtrE, Typed.tyOf, hτ, Slice.Ty.isFnPtr]
        · simp [Typed.isFnPtrE, Typed.tyOf, hσ, Slice.Ty.isFnPtr]
      all_goals exact .inl ⟨by simp [Typed.isPtr, Typed.tyOf, hτ], by simp [Typed.isPtr, Typed.tyOf, hσ]⟩
    all_goals first
      | (simp [Slice.cmpKind, Slice.fltCmpKind] at hk; done)
      | skip
    all_goals
      simp only [reduceCtorEq, ite_false, CmpKind.complexOf?] at hm
      obtain ⟨hp, hak⟩ := hm
      have hnp : ∀ p, a.ty.ty ≠ .pointer p := fun p h => by rw [h] at hp; simp [isPromotedArith] at hp
      replace hav := hav.strict (not_scalV_of hnp)
      replace hbv := hbv.strict (not_scalV_of (not_ptr_erase hab.symm hnp))
      rcases ValTy.cases hav with h | ⟨ik, h, hik⟩ | ⟨p, τ, h, -⟩ | ⟨fk, h, hfk, -⟩ | ⟨_, _, h, -⟩
      · rw [h] at hp; simp [isPromotedArith] at hp
      · have hba : Slice.QualType.slice? X.P.enums b.ty = Slice.QualType.slice? X.P.enums a.ty := slice_eq_val hbv hav hab.symm
        have haf : Typed.isFlt a = false := isFlt_of_ty fun k h' => by rw [h] at h'; cases h'
        vo_simp [Typed.expr, Typed.fltNode, haf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
          Typed.tyOf, beq_iff_eq]
        exact ⟨⟨⟨⟨⟨cmpOk_of hik hp hak, hae⟩, hbe⟩, isIntTy_of_slice hik⟩, hba⟩, hi⟩
      · rw [h] at hp; simp [isPromotedArith] at hp
      · have haf : Typed.isFlt a = true := by simp [Typed.isFlt, Typed.fltOf, hfk]
        have hbt : b.ty.ty = .float fk := erase_float (hab.symm.trans (by rw [h]; rfl))
        have hfb : Typed.fltOf b = some fk := hbv.fltTy fk hbt
        have hfa : Typed.fltOf a = some fk := hfk
        rw [h] at hak
        have hcok := fltCmp_of hak (flt_parts hfk).2.2
        vo_simp [Typed.expr, Typed.fltNode, haf, ↓reduceIte, Typed.nodeF, hfa, hfb, hcok, hae, hbe, hi,
          beq_self_eq_true, Bool.and_self]
      · rw [h] at hp; simp [isPromotedArith] at hp

/-- The value a store to `l` has: of `l`'s slice type, which the result
type `ty` of the store shares. -/
theorem store_slice {es : Array EnumInfo} {l : Expr} {ty : QualType} (hv : ValTy es ty) (hlo : ObjTy es l.ty) (hTe : ty.ty.erase = l.ty.ty.erase)
    (hf : ∀ k, l.ty.ty ≠ .float k) :
    Slice.QualType.slice? es ty = Slice.QualType.slice? es l.ty ∧ (Slice.QualType.slice? es l.ty).isSome = true := by
  have h1 : Slice.QualType.slice? es ty = Slice.QualType.slice? es l.ty := slice_eq_of_erase hv.quals hlo.quals hTe
  have hsome : (Slice.QualType.slice? es ty).isSome = true :=
    hv.slice (fun h => hlo.not_void (erase_eq_void (hTe.symm.trans (by rw [h]; rfl))))
      (flt_of_ty (not_float_erase hTe hf))
  exact ⟨h1, h1 ▸ hsome⟩

/-- A value of a slice type, a floating type or `void` is no structure or
union. -/
theorem ValTy.not_comp {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : ∀ k, q.ty ≠ .composite k := by
  intro k hk
  rcases ValTy.cases h with h | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [h] at hk <;> cases hk

/-- The checks of an assignment of no structure or union type: its
operands'. -/
theorem checkNode_assign_nc {es : Array LeanCFrontend.Ast.EnumInfo} {loc : SrcPos} {ty : QualType} {a b : Expr} {fl rd : Bool}
    (h : ∀ k, ty.ty ≠ .composite k) :
    checkNode es loc ty rd (.assign a b) fl = checkExpr es a (floats := fl) ++ checkExpr es b (floats := fl) := by
  rw [checkNode.eq_def]
  dsimp only
  split
  · rename_i k hk; exact absurd hk (h k)
  · rfl

theorem res_assign (_hS : Setting Γ X) {l r : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.assign l r) ty c loc)) (hs : SOk X (.mk (.assign l r) ty c loc))
    (ihl : ExprWT Γ l → SOk X l → Res true X l) (ihr : ExprWT Γ r → SOk X r → Res true X r) :
    Res true X (.mk (.assign l r) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  rw [checkNode_assign_nc hv.not_comp] at hn
  simp only [rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | assign hC hok hconst hl hr =>
    obtain ⟨hcat, ⟨hlc, -, -⟩, hrc, hre, -, hTe⟩ := hok
    obtain ⟨hll, hlo⟩ := (ihl hl (hs.child (by va_kid hs) hn.1 hc.1.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).2 hlc
    obtain ⟨hre', hrv⟩ := (ihr hr (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hrc
    refine Res.rvV hcat ?_ hv
    rcases hlo with hlo | ⟨-, -, hlv⟩ | ⟨-, hlp⟩
    rotate_left
    · -- A store to a volatile object (`Slice.volObjTy`): an integer
      -- other than `_Bool`, of its value's slice type.
      replace hv := hv.strict (not_scalV_of (not_ptr_erase hTe (volObjTy_np hlv)))
      replace hrv := hrv.strict (not_scalV_of (not_ptr_erase hre (volObjTy_np hlv)))
      have hlf : Typed.isFlt l = false := by simp [Typed.isFlt, Typed.fltOf, volObjTy_flt hlv]
      obtain ⟨h1, hsome⟩ := volRead hlv hv hTe
      have h2 := (volRead hlv hrv hre).1
      simp only [Typed.expr, Typed.fltNode, hlf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true, Typed.tyOf, beq_iff_eq, Typed.isScalar]
      exact ⟨hll, .inl ⟨⟨⟨hsome, hre'⟩, h2⟩, h1⟩⟩
    · -- A store to a pointer to volatile (#1190 (a)): of its value's
      -- `sliceV?` type.
      have hsty : ScalV X.P.enums ty := by
        rcases hv with hv | ⟨-, hv⟩
        · exact absurd (hlp.of_erase hv.quals hTe.symm) hv.not_scalV
        · exact hv
      have hsr : ScalV X.P.enums r.ty := by
        rcases hrv with hrv | ⟨-, hrv⟩
        · exact absurd (hlp.of_erase hrv.quals hre.symm) hrv.not_scalV
        · exact hrv
      obtain ⟨τ, hτ⟩ := hlp.sliceV
      have hlf : Typed.isFlt l = false := isFlt_of_ty fun k h => by
        obtain ⟨p, hp⟩ := hlp.ptr; rw [hp] at h; cases h
      have h1 : Slice.QualType.sliceV? X.P.enums ty = Slice.QualType.sliceV? X.P.enums l.ty :=
        sliceV_eq_of_isSome (by obtain ⟨σ, hσ⟩ := hsty.sliceV; simp [hσ]) (by simp [hτ]) hTe
      have h2 : Slice.QualType.sliceV? X.P.enums r.ty = Slice.QualType.sliceV? X.P.enums l.ty :=
        sliceV_eq_of_isSome (by obtain ⟨σ, hσ⟩ := hsr.sliceV; simp [hσ]) (by simp [hτ]) hre
      simp only [Typed.expr, Typed.fltNode, hlf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true, Typed.tyOf, beq_iff_eq, Typed.isScalar]
      exact ⟨hll, .inl ⟨⟨⟨by simp [hτ], hre'⟩, h2⟩, h1⟩⟩
    have hnl := hlo.not_scalV
    replace hv := hv.strict fun h => hnl (h.of_erase hlo.quals hTe)
    replace hrv := hrv.strict fun h => hnl (h.of_erase hlo.quals hre)
    cases hlf : Typed.isFlt l
    · obtain ⟨h1, hsome⟩ := store_slice hv hlo hTe (not_float_of hlo.fltTy hlf)
      have h2 : Slice.QualType.slice? X.P.enums r.ty = Slice.QualType.slice? X.P.enums l.ty := slice_eq_of_erase hrv.quals hlo.quals hre
      vo_simp [Typed.expr, Typed.fltNode, hlf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true, Typed.tyOf, beq_iff_eq, Typed.isScalar]
      exact ⟨hll, .inl ⟨⟨⟨hsome, hre'⟩, h2⟩, h1⟩⟩
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hlf
      have hlt := (flt_parts hfk).2.1
      have hfr : Typed.fltOf r = some fk := hrv.fltTy fk (erase_float (hre.trans (by rw [hlt]; rfl)))
      have hft : Slice.QualType.flt? ty = some fk := hv.fltTy fk (erase_float (hTe.trans (by rw [hlt]; rfl)))
      vo_simp [Typed.expr, Typed.fltNode, hlf, ↓reduceIte, Typed.nodeF, hll, hre', hfk, hfr, hft, beq_self_eq_true,
        Bool.and_self]

/-- **A structure assignment whose value is discarded** (`Slice.isAggAssign`;
the right operand an lvalue conversion of a designator `e`, whose facts
`ihm` gives): `Typed.aggAssignOk`. Another assignment's checks are those
of its value (`res_assign`). -/
theorem res_assignD (hS : Setting Γ X) {l r : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.assign l r) ty c loc)) (hs : SOk X (.mk (.assign l r) ty c loc) true)
    (hcat : c = .rvalue)
    (ihl : ExprWT Γ l → SOk X l → Res true X l) (ihr : ExprWT Γ r → SOk X r → Res true X r)
    (ihm : ∀ k p f g rp, r.node = .conv k p f g rp → ExprWT Γ p → SOk X p → Res true X p) :
    Typed.expr X (.mk (.assign l r) ty c loc) true false true = true := by
  cases Γ; obtain rfl := hS.prog
  cases ha : Slice.isAggAssign ty (.assign l r)
  · exact ((res_assign hS hw (hs.undisc rfl ha) ihl ihr).1 hcat).1
  obtain ⟨k, hk⟩ : ∃ k, ty.ty = .composite k := by
    simp only [Slice.isAggAssign] at ha
    split at ha
    · exact ⟨_, by assumption⟩
    · cases ha
  have hn : (checkNode X.P.enums loc ty hs.rd (.assign l r) true).rejections.isEmpty = true := by
    have h := hs.check
    have hf := forbidden_none hs.check
    unfold checkExpr at h
    simp only [hf, ha, if_true] at h
    split at h
    · exact h
    · simpa using h
  have hc := compNode_of hs.comp
  simp only [compNode, rej_append, isEmpty_append] at hc
  rw [checkNode.eq_def] at hn
  dsimp only at hn
  rw [hk] at hn
  dsimp only at hn
  obtain ⟨rn, rty, rc, rl⟩ := r
  cases rn
  case conv ck e cf fe rp =>
    cases ck
    case lvalue =>
      dsimp only at hn
      split at hn
      · rename_i hsh
        simp only [rej_append, isEmpty_append] at hn
        cases hw with
        | assign hC hok hconst hl hr =>
          obtain ⟨-, ⟨hlc, -, -⟩, -, -, -, -⟩ := hok
          have hll := ((ihl hl (hs.child (by va_kid hs) hn.1 hc.1.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).2 hlc).1
          cases hr with
          | conv _ _ hcv _ _ hp =>
            obtain ⟨-, hec, -⟩ := hcv
            have hrc := compNode_of hc.2
            simp only [compNode] at hrc
            have hel := ((ihm _ e cf fe rp rfl hp (hs.child (by va_kid hs) hn.2 hrc (by
              intro s h; simp [C.exprRefs, C.nodeRefs, h]))).2 hec).1
            have hlk : l.ty.ty = .composite k := by
              unfold Slice.aggAssignShape at hsh
              rw [hk] at hsh
              split at hsh
              · rename_i c₀ c₁ c₂ c₃ h₀ h₁ h₂ h₃
                cases h₀
                simp only [Bool.and_eq_true, beq_iff_eq] at hsh
                rw [h₁, hsh.1.1.1.1]
              · cases hsh
            have hcp : Slice.copyOk X.P.composites X.P.enums k = true := by
              have := hc.1.1
              unfold Slice.checkAggAssign at this
              rw [hlk] at this
              dsimp only at this
              split at this
              · assumption
              · simp [reject_ne] at this
            have hnf : Typed.isFlt l = false := by
              obtain ⟨ln, ⟨t, q, w⟩, lc, ll⟩ := l
              simp only [Expr.ty, QualType.ty] at hlk
              subst hlk
              rfl
            vo_simp [Typed.expr, Typed.fltNode, hnf, Bool.false_eq_true, ↓reduceIte, Typed.node',
              Bool.and_eq_true, Bool.or_eq_true]
            refine ⟨hll, .inr ?_⟩
            simp only [Typed.aggAssignOk, hlk, Bool.and_eq_true]
            exact ⟨⟨hel, hsh⟩, hcp⟩
      · simp [reject_ne] at hn
    all_goals simp [reject_ne] at hn
  all_goals simp [reject_ne] at hn

/-- Of two values of `ValTyV true` of one erased type, one is a scalar of
`ScalV` exactly when the other is. -/
theorem ValTyV.scalV_iff {es : Array EnumInfo} {a b : QualType} (ha : ValTyV es true a) (hb : ValTyV es true b) (h : a.ty.erase = b.ty.erase) :
    ScalV es a ↔ ScalV es b := by
  constructor
  · intro hsa
    rcases hb with hb | ⟨-, hb⟩
    · exact absurd (hsa.of_erase hb.quals h) hb.not_scalV
    · exact hb
  · intro hsb
    rcases ha with ha | ⟨-, ha⟩
    · exact absurd (hsb.of_erase ha.quals h.symm) ha.not_scalV
    · exact ha

theorem res_comma (_hS : Setting Γ X) {a b : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.comma a b) ty c loc)) (hs : SOk X (.mk (.comma a b) ty c loc))
    (iha : ExprWT Γ a → SOk X a true → a.cat = .rvalue → Typed.expr X a true false true = true)
    (ihb : ExprWT Γ b → SOk X b → Res true X b) :
    Res true X (.mk (.comma a b) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | comma hC hok ha hb =>
    obtain ⟨hcat, _hac, hbc, hTe⟩ := hok
    have hae := iha ha (hs.child (by va_kid hs) hn.1.2 hc.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h])) (discarded_rvalue hn.1.1)
    obtain ⟨hbe, hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hbc
    refine Res.rvV hcat ?_ hv
    obtain ⟨hte, hq⟩ := erase_parts hTe
    by_cases hsc : ScalV X.P.enums ty
    · -- A pointer to volatile, or to a function over one (#1190 (a)).
      have hsb := (hv.scalV_iff hbv hte).1 hsc
      have htf : (Slice.QualType.flt? ty).isSome = false := by
        obtain ⟨p, hp⟩ := hsc.ptr; obtain ⟨t, qs, w⟩ := ty; simp only [QualType.ty] at hp; subst hp
        simp [Slice.QualType.flt?]
      obtain ⟨τ, hτ⟩ := hsc.sliceV
      obtain ⟨σ, hσ⟩ := hsb.sliceV
      have he := sliceV_eq_of_isSome (es := X.P.enums) (by simp [hσ]) (by simp [hτ]) hte.symm
      vo_simp [Typed.expr, Typed.fltNode, htf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true, Typed.tyOf, beq_iff_eq]
      exact ⟨⟨hae, hbe⟩, .inr ⟨by simp [hτ], he⟩⟩
    replace hbv := hbv.strict fun h => hsc ((hv.scalV_iff hbv hte).2 h)
    replace hv := hv.strict hsc
    have hfe : Typed.fltOf b = Slice.QualType.flt? ty := flt_eq_of_erase hbv.fltTy hv.fltTy hte.symm
    have hse := slice_eq_val hbv hv hte.symm
    cases htf : (Slice.QualType.flt? ty).isSome
    · vo_simp [Typed.expr, Typed.fltNode, htf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true, Typed.tyOf, beq_iff_eq]
      refine ⟨⟨hae, hbe⟩, ?_⟩
      rcases hv with hvv | hvs | hvf
      · exact .inl ⟨hvv, void_of_erase (hq ▸ (void_quals hvv).1) hvv hte.symm⟩
      · exact .inr ⟨hvs, hse⟩
      · rw [hvf] at htf; cases htf
    · vo_simp [Typed.expr, Typed.fltNode, htf, ↓reduceIte, Typed.nodeF, hae, hbe, hfe, beq_self_eq_true,
        Bool.and_self]

theorem res_cond (_hS : Setting Γ X) {x a b : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.cond x a b) ty c loc)) (hs : SOk X (.mk (.cond x a b) ty c loc))
    (ihx : ExprWT Γ x → SOk X x → Res true X x)
    (iha : ExprWT Γ a → SOk X a → Res true X a) (ihb : ExprWT Γ b → SOk X b → Res true X b) :
    Res true X (.mk (.cond x a b) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | cond hC hok hx ha hb =>
    obtain ⟨hcat, hxc, hxs, hac, hbc, -, hae, hbe, -⟩ := hok
    obtain ⟨hxe, hxv⟩ := (ihx hx (hs.child (by va_kid hs) hn.1.1 hc.1.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hxc
    obtain ⟨hae', hav⟩ := (iha ha (hs.child (by va_kid hs) hn.1.2 hc.1.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hac
    obtain ⟨hbe', hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hbc
    refine Res.rvV hcat ?_ hv
    have hxs' : (Typed.isScalar X.P.enums x true || Typed.isFlt x) = true := by
      simpa [Typed.isScalar, Typed.tyOf, Typed.isFlt, Typed.fltOf] using isScalarFV_of hxv hxs
    by_cases hsc : ScalV X.P.enums ty
    · -- Of a pointer to volatile, or to a function over one (#1190 (a)).
      have hsa := (hav.scalV_iff hv hae).2 hsc
      have hsb := (hbv.scalV_iff hv hbe).2 hsc
      have htf : (Slice.QualType.flt? ty).isSome = false := by
        obtain ⟨p, hp⟩ := hsc.ptr; obtain ⟨t, qs, w⟩ := ty; simp only [QualType.ty] at hp; subst hp
        simp [Slice.QualType.flt?]
      obtain ⟨τ, hτ⟩ := hsc.sliceV
      obtain ⟨σa, hσa⟩ := hsa.sliceV
      obtain ⟨σb, hσb⟩ := hsb.sliceV
      have hea := sliceV_eq_of_isSome (es := X.P.enums) (by simp [hσa]) (by simp [hτ]) hae
      have heb := sliceV_eq_of_isSome (es := X.P.enums) (by simp [hσb]) (by simp [hτ]) hbe
      have hty : (isVoidTy ty && isVoidTy a.ty && isVoidTy b.ty ||
          (Slice.QualType.sliceV? X.P.enums ty).isSome && Typed.tyOf X.P.enums a true == Slice.QualType.sliceV? X.P.enums ty &&
            Typed.tyOf X.P.enums b true == Slice.QualType.sliceV? X.P.enums ty) = true := by
        simp [Typed.tyOf, hea, heb, hτ]
      cases hf : Typed.isFlt x
      · vo_simp [Typed.expr, Typed.fltNode, hf, htf, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Typed.node',
          Bool.and_eq_true]
        rw [hf, Bool.or_false] at hxs'
        exact ⟨⟨⟨⟨hxe, hxs'⟩, hae'⟩, hbe'⟩, hty⟩
      · vo_simp [Typed.expr, Typed.fltNode, hf, ↓reduceIte, Typed.nodeF, hxe, hae', hbe', hxs', Bool.and_self,
          Bool.true_and]
        simp [Typed.tyOf, hea, heb, hτ]
    replace hav := hav.strict fun h => hsc ((hav.scalV_iff hv hae).1 h)
    replace hbv := hbv.strict fun h => hsc ((hbv.scalV_iff hv hbe).1 h)
    replace hv := hv.strict hsc
    have hty : ((isVoidTy ty && isVoidTy a.ty && isVoidTy b.ty ||
        (Slice.QualType.slice? X.P.enums ty).isSome && Typed.tyOf X.P.enums a == Slice.QualType.slice? X.P.enums ty &&
          Typed.tyOf X.P.enums b == Slice.QualType.slice? X.P.enums ty)) = true ∨ (Slice.QualType.flt? ty).isSome = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Typed.tyOf, beq_iff_eq]
      have hsa := slice_eq_val hav hv hae
      have hsb := slice_eq_val hbv hv hbe
      rcases hv with hvv | hvs | hvf
      · have ht := (void_quals hvv).2
        exact .inl (.inl ⟨⟨hvv, hav.void (erase_eq_void (by rw [hae, ht]; rfl))⟩,
          hbv.void (erase_eq_void (by rw [hbe, ht]; rfl))⟩)
      · exact .inl (.inr ⟨⟨hvs, hsa⟩, hsb⟩)
      · exact .inr hvf
    cases hf : (Typed.isFlt x || (Slice.QualType.flt? ty).isSome)
    · simp only [Bool.or_eq_false_iff] at hf
      vo_simp [Typed.expr, Typed.fltNode, hf.1, hf.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Typed.node',
        Bool.and_eq_true]
      rw [hf.1, Bool.or_false] at hxs'
      rw [hf.2] at hty
      exact ⟨⟨⟨⟨hxe, hxs'⟩, hae'⟩, hbe'⟩, hty.resolve_right Bool.false_ne_true⟩
    · vo_simp [Typed.expr, Typed.fltNode, hf, ↓reduceIte, Typed.nodeF, hxe, hae', hbe', hxs', Bool.and_self,
        Bool.true_and]
      rcases hty with hty | hty
      · rw [hty, Bool.true_or]
      · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hty
        have ht := (flt_parts hfk).2.1
        have hfa : Typed.fltOf a = some fk := hav.fltTy fk (erase_float (by rw [hae, ht]; rfl))
        have hfb : Typed.fltOf b = some fk := hbv.fltTy fk (erase_float (by rw [hbe, ht]; rfl))
        simp only [hfk, hfa, hfb, Option.isSome_some, beq_self_eq_true, Bool.and_self, Bool.or_true]

theorem intLayout_size_pos (k : IntKind) : 0 < (Target.x86_64_linux.intLayout k).size := by
  cases k with
  | bits _ w => simp only [Target.x86_64_linux]; split <;> (try split) <;> (try split) <;> (try split) <;> decide
  | _ => decide

/-- An enumerated type's size in the frontend's layout, where it has one,
is positive. -/
theorem enum_sizeOf_pos {P : Program} {e : EnumId} {s : Nat}
    (hs : sizeOfTy Target.x86_64_linux P (.enum e) = some s) : 0 < s := by
  simp only [sizeOfTy] at hs
  split at hs
  · split at hs
    · cases hs; exact intLayout_size_pos _
    · cases hs
  · cases hs

/-- An element type of the slice (`Slice.QualType.elem?`: a slice type,
or an array of a positive length of them, to any depth, or since the
arrays-of-structures unblocker an array of structures or unions) has a
positive size in the frontend's layout, where it has one, if the
structure or union it holds does (`checkPtrComp`'s `compOk`). -/
theorem elem_size_pos {P : Program} : ∀ {q : QualType} {τ : Ty} {s : Nat}, Slice.QualType.elem? P.enums q = some τ →
    (∀ c s, Slice.QualType.heldComp? q = some c → sizeOfTy Target.x86_64_linux P (.composite c) = some s → 0 < s) →
    sizeOfTy Target.x86_64_linux P q.ty = some s → 0 < s
  | .mk (.array e (.fixed n)) qs w, τ, s, h, hcs, hs => by
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · rw [Slice.elem_arr_comp] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [QualType.ty, sizeOfTy] at hs
        obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hs
        exact Nat.mul_pos hc.1.2 (hcs c s' (by simp [Slice.QualType.heldComp?, Slice.CType.heldComp?]) hs')
      · cases h
    rw [Slice.elem_arr hnc] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨τ', he, -⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨et, eq, ew⟩ := e
      simp only [QualType.ty, sizeOfTy] at hs
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hs
      refine Nat.mul_pos hc.2 (elem_size_pos (q := .mk et eq ew) he (fun c s hh => hcs c s ?_) hs')
      simpa [Slice.QualType.heldComp?, Slice.CType.heldComp?] using hh
    · cases h
  | .mk (.array _ .incomplete) _ _, _, _, h, _, _ | .mk (.array _ (.variable _)) _ _, _, _, h, _, _
  | .mk (.array _ .unspecified) _ _, _, _, h, _, _ => by
    simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.int k) _ _, _, _, h, _, hs => by
    simp only [QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs
    cases k <;> first | decide | simp_all [Slice.QualType.elem?, Slice.CType.slice?, Slice.intKindOk]
  | .mk (.pointer _) _ _, _, _, _, _, hs => by
    simp only [QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs; decide
  -- `float` and `double` (#869).
  | .mk (.float k) _ _, _, _, _, _, hs => by
    simp only [QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs; cases k <;> decide
  | .mk (.enum _) _ _, _, _, _, _, hs => enum_sizeOf_pos hs
  | .mk .void _ _, _, _, h, _, _
  | .mk (.complex _) _ _, _, _, h, _, _ | .mk (.function _) _ _, _, _, h, _, _
  | .mk (.composite _) _ _, _, _, h, _, _ | .mk .nullptr _ _, _, _, h, _, _ | .mk (.atomic ..) _ _, _, _, h, _, _ => by
    simp [Slice.QualType.elem?, Slice.CType.slice?] at h

theorem elemSize_pos {P : Program} {e : Expr} {τ : Ty} {sz : Nat} {loc : SrcPos}
    (hq : Slice.QualType.slice? P.enums e.ty = some (.ptr τ))
    (hc : (Slice.checkPtrComp P.composites P.enums loc e).rejections.isEmpty = true)
    (hs : ptrElemSize Target.x86_64_linux P e.ty.ty = some sz) (hnf : ∀ r ps, τ ≠ .fn r ps) : 0 < sz := by
  obtain ⟨t, qs, w, he, -, ht⟩ := Lower.slice_ty hq
  unfold Slice.checkPtrComp at hc
  rw [he] at hc hs
  simp only [QualType.ty] at hs
  cases t
  all_goals try (simp [Slice.CType.slice?] at ht; done)
  rename_i p
  obtain ⟨pt, pq, pw⟩ := p
  cases pt
  case composite c =>
    simp only at hc
    have hok : Slice.compOk P.composites P.enums c = true := ite_ok hc
    obtain ⟨s, hsz, hpos⟩ := compOk_size hok
    simp only [ptrElemSize, QualType.ty, sizeOfTy] at hs
    unfold C.compSize at hsz
    cases h : P.composites[c]? <;> rw [h] at hs hsz <;> simp_all
  case int k =>
    simp only [ptrElemSize, QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs
    cases k <;> first | decide | simp_all [Slice.QualType.slice?, Slice.QualType.elem?, Slice.CType.slice?, Slice.intKindOk]
  case pointer =>
    simp only [ptrElemSize, QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs; decide
  case void =>
    simp only [ptrElemSize, QualType.ty, Option.some.injEq] at hs
    subst hs; decide
  case function =>
    exfalso
    have h' := Lower.isFnPtr_slice hq
    rw [he] at h'
    cases τ with
    | fn r ps => exact hnf r ps rfl
    | _ => simp [Slice.Ty.isFnPtr, Compile.Lower.isFnPtr, QualType.ty] at h'
  case float k =>
    simp only [ptrElemSize, QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs; cases k <;> decide
  case enum e =>
    simp only [ptrElemSize, QualType.ty] at hs
    exact enum_sizeOf_pos hs
  case array e n =>
    simp only [Slice.CType.slice?, Option.map_eq_some_iff, Ty.ptr.injEq] at ht
    obtain ⟨τ', hτ', -⟩ := ht
    simp only [ptrElemSize, QualType.ty] at hs
    refine elem_size_pos (q := .mk (.array e n) pq pw) hτ' (fun c s hh hs' => ?_) hs
    simp only [Slice.QualType.heldComp?, Slice.CType.heldComp?] at hh
    simp only [hh] at hc
    have hok : Slice.compOk P.composites P.enums c = true := ite_ok hc
    obtain ⟨s'', hsz, hpos⟩ := compOk_size hok
    simp only [sizeOfTy] at hs'
    unfold C.compSize at hsz
    cases h : P.composites[c]? <;> rw [h] at hs' hsz <;> simp_all
  all_goals simp_all [Slice.QualType.slice?, Slice.QualType.elem?, Slice.CType.slice?]

theorem isPointerTy_of_elemSize {T : Target} {P : Program} {t : CType} {sz : Nat}
    (h : ptrElemSize T P t = some sz) : isPointerTy t = true := by
  cases t <;> simp_all [ptrElemSize, isPointerTy]

/-- A type the strict `Slice.QualType.slice?` recognises is not volatile
(`sliceQuals`; `sliceV?` admits a volatile one): the read-modify-write
arms' last conjunct (`Typed.node'`). -/
theorem nonvol_of_slice {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    (!q.quals.volatile) = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  simp [Lower.slice_nonvol hτ]

/-- A slice type of a pointer type is a pointer slice type. -/
theorem ptr_of_slice {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) (hp : isPointerTy q.ty = true) :
    ∃ τ, Slice.QualType.slice? es q = some (.ptr τ) := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
  rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨p, τ', rfl, rfl⟩
  · cases hp
  · cases hp
  · exact ⟨τ', hτ⟩

/-- A slice type of a real type is an integer slice type. -/
theorem int_of_slice {q : QualType} {T : Target} {P : Program} (h : (Slice.QualType.slice? P.enums q).isSome = true)
    (hr : isRealTy T P q.ty = true) : ∃ k, Slice.QualType.slice? P.enums q = some (.int k) := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
  rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨p, τ', rfl, rfl⟩
  · exact ⟨k, hτ⟩
  · exact ⟨k, hτ⟩
  · simp [isRealTy, isIntegerTy, intKindOf, QualType.ty] at hr

/-- A volatile object of the slice has a positive size. -/
theorem volObjTy_sizeOf {P : Program} : ∀ {q : QualType} {n : Nat}, Slice.volObjTy q = true →
    sizeOfTy Target.x86_64_linux P q.ty = some n → 0 < n
  | .mk (.array (.mk e eq ew) (.fixed m)) _ _, n, h, hs => by
    simp only [Slice.volObjTy, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [QualType.ty, sizeOfTy, Option.map_eq_some_iff] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    exact Nat.mul_pos h.1.2 (volObjTy_sizeOf (q := .mk e eq ew) h.2 hk)
  | .mk (.int k) _ _, n, h, hs => by
    simp only [QualType.ty, sizeOfTy, Option.some.injEq] at hs
    subst hs; cases k <;> first | decide | simp_all [Slice.volObjTy, Slice.intKindOk]
  | .mk (.array _ .incomplete) _ _, _, h, _ | .mk (.array _ (.variable _)) _ _, _, h, _
  | .mk (.array _ .unspecified) _ _, _, h, _
  | .mk .void _ _, _, h, _ | .mk (.enum _) _ _, _, h, _ | .mk (.float _) _ _, _, h, _
  | .mk (.complex _) _ _, _, h, _
  | .mk (.function _) _ _, _, h, _ | .mk (.composite _) _ _, _, h, _ | .mk .nullptr _ _, _, h, _
  | .mk (.pointer _) _ _, _, h, _ | .mk (.atomic ..) _ _, _, h, _ => by simp [Slice.volObjTy] at h

/-- Pointer arithmetic on a pointer to a volatile object has a positive
element size. -/
theorem volPtr_elemSize_pos {P : Program} {q : QualType} {sz : Nat} (h : VolPtrTy q)
    (hs : ptrElemSize Target.x86_64_linux P q.ty = some sz) : 0 < sz := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case pointer pq =>
    obtain ⟨pt, pqs, pw⟩ := pq
    simp only [QualType.ty, ptrElemSize] at hs
    cases pt
    case void | function => simp at hs; omega
    case pointer => simp [sizeOfTy] at hs; subst hs; decide
    all_goals
      simp only [VolPtrTy, Lower.volPtrG, Bool.and_eq_true, Bool.or_eq_true] at h
      exact volObjTy_sizeOf (q := .mk _ pqs pw) (h.2.resolve_right (by simp)).2 hs
  all_goals simp [VolPtrTy, Lower.volPtrG] at h

/-- A pointer to a function of `FnPtrV` is one of `sliceV?`'s. -/
theorem FnPtrV.sliceV_fn {es : Array EnumInfo} {q : QualType} (h : FnPtrV es q) :
    ∃ r ps, Slice.QualType.sliceV? es q = some (.ptr (.fn r ps)) := by
  obtain ⟨hf, hs, -⟩ := h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
  have h' := Lower.isFnPtr_sliceV hτ
  obtain ⟨t, qs, w⟩ := q
  obtain ⟨p, hp⟩ : ∃ p, t = .pointer p := by
    cases t <;> simp_all [Slice.CType.isFnPtr, QualType.ty]
  subst hp
  obtain ⟨pt, pq, pw⟩ := p
  cases pt <;> simp [Slice.CType.isFnPtr, QualType.ty] at hf
  cases τ with
  | ptr σ => cases σ with
    | fn r ps => exact ⟨r, ps, hτ⟩
    | _ => simp [Compile.Lower.isFnPtr, Slice.Ty.isFnPtr, QualType.ty] at h'
  | _ => simp [Compile.Lower.isFnPtr, Slice.Ty.isFnPtr, QualType.ty] at h'

/-- Pointer arithmetic the slice admits, on a pointer of the slice or a
pointer to volatile, has a positive element size. -/
theorem elemSizeV_pos {P : Program} {e : Expr} {τ : Ty} {sz : Nat} {loc : SrcPos}
    (h : ValTy P.enums e.ty ∨ ScalV P.enums e.ty) (hq : Slice.QualType.sliceV? P.enums e.ty = some (.ptr τ))
    (hc : (Slice.checkPtrComp P.composites P.enums loc e).rejections.isEmpty = true)
    (hs : ptrElemSize Target.x86_64_linux P e.ty.ty = some sz) (hnf : ∀ r ps, τ ≠ .fn r ps) : 0 < sz := by
  rcases h with h | h | h
  · rw [h.sliceV] at hq; exact elemSize_pos hq hc hs hnf
  · exact volPtr_elemSize_pos h hs
  · obtain ⟨r, ps, h⟩ := h.sliceV_fn
    rw [hq] at h; cases h; exact absurd rfl (hnf r ps)

/-- An object pointer of `sliceV?` is one of `Typed.isPtr` at `true`. -/
theorem isPtrV_of {es : Array EnumInfo} {e : Expr} {τ : Ty} (hq : Slice.QualType.sliceV? es e.ty = some (.ptr τ))
    (hnf : ∀ r ps, τ ≠ .fn r ps) : Typed.isPtr es e true = true := by
  cases τ with
  | fn r ps => exact absurd rfl (hnf r ps)
  | _ => simp [Typed.isPtr, Typed.tyOf, hq]

/-- A store of a pointer value to a pointer object, of the slice or a
pointer to volatile (#1190 (a)): the value's `sliceV?` type is the
object's, the object pointer of `sliceV?`, and the object not itself
volatile. -/
theorem store_ptrV {es : Array EnumInfo} {l : Expr} {ty : QualType} (hv : ValTyV es true ty) (hlo : ObjTyV es true l.ty)
    (hTe : ty.ty.erase = l.ty.ty.erase) (hp : isPointerTy l.ty.ty = true) :
    Slice.QualType.sliceV? es ty = Slice.QualType.sliceV? es l.ty ∧
      (ValTy es l.ty ∨ ScalV es l.ty) ∧ (∃ τ, Slice.QualType.sliceV? es l.ty = some (.ptr τ)) ∧
      (!l.ty.quals.volatile) = true := by
  rcases hlo with hlo | ⟨-, -, hlv⟩ | ⟨-, hlp⟩
  · have hnl := hlo.not_scalV
    have hv' := hv.strict fun h => hnl (h.of_erase hlo.quals hTe)
    obtain ⟨h1, hsome⟩ := store_slice hv' hlo hTe fun k h => by rw [h] at hp; cases hp
    obtain ⟨τ, hτ⟩ := ptr_of_slice hsome hp
    refine ⟨by rw [Lower.sliceV?_of_slice? (h1.trans hτ), Lower.sliceV?_of_slice? hτ],
      .inl (.inr (.inl hsome)), ⟨τ, Lower.sliceV?_of_slice? hτ⟩, nonvol_of_slice hsome⟩
  · exfalso
    revert hp
    cases h : l.ty.ty <;> simp [isPointerTy]
    exact volObjTy_np hlv _ h
  · have hsty : ScalV es ty := by
      rcases hv with hv | ⟨-, hv⟩
      · exact absurd (hlp.of_erase hv.quals hTe.symm) hv.not_scalV
      · exact hv
    obtain ⟨τ, hτ⟩ := hlp.sliceV
    obtain ⟨σ, hσ⟩ := hsty.sliceV
    have hq := hlp.quals
    simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨sliceV_eq_of_isSome (es := es) (by simp [hσ]) (by simp [hτ]) hTe, .inr hlp, ⟨τ, hτ⟩, by simp [hq.1.1]⟩

theorem res_ptrAdd (hS : Setting Γ X) {p i : Expr} {sz : Nat} {sub : Bool} {ty : QualType} {c : ValueCat}
    {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.ptrAdd p i sz sub) ty c loc)) (hs : SOk X (.mk (.ptrAdd p i sz sub) ty c loc))
    (ihp : ExprWT Γ p → SOk X p → Res true X p) (ihi : ExprWT Γ i → SOk X i → Res true X i) :
    Res true X (.mk (.ptrAdd p i sz sub) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  replace ihi := fun hw hs' hp => (ihi hw hs').strictIn hs (by simp [freeOps]) hp
  have hvV := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | ptrAdd hC hok hp hi =>
    obtain ⟨hcat, hpc, hic, -, -, hTe, hii, -, hsz⟩ := hok
    obtain ⟨hpe, hpv⟩ := (ihp hp (hs.child (by va_kid hs) hn.1.2 hc.1.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hpc
    obtain ⟨hie, hiv⟩ := (ihi hi (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))
      (not_scalV_of fun q h => by rw [h] at hii; simp [isIntegerTy, intKindOf] at hii)).1 hic
    refine Res.rvV hcat ?_ hvV
    have hpp := isPointerTy_of_elemSize hsz
    have hpt : isPointerTy ty.ty = true := by rw [← isPointerTy_erase, hTe, isPointerTy_erase]; exact hpp
    -- The pointer operand: of the slice, or a pointer to volatile
    -- (#1190 (a)); no pointer to a function (`Slice.checkNoVoidArith`).
    have hnf := noVoidArith_nf hn.1.1
    obtain ⟨τ, hτ⟩ := ptrV_of hpv hpp
    obtain ⟨τ', hτ'⟩ := ptrV_of hvV hpt
    have heq := sliceV_eq_of_isSome (es := X.P.enums) (by simp [hτ']) (by simp [hτ]) hTe
    have hsz0 : 0 < sz := by
      rcases hpv with hpv | ⟨-, hpv | hpv⟩
      · obtain ⟨σ, hσ⟩ := ptr_of hpv hpp
        exact elemSize_pos hσ hc.1.1.1 hsz fun r ps h => hnf r ps (by rw [Lower.sliceV?_of_slice? hσ, h])
      · exact volPtr_elemSize_pos hpv hsz
      · obtain ⟨r, ps, h⟩ := hpv.sliceV_fn; exact absurd h (hnf r ps)
    have hP : Typed.isPtr X.P.enums p true = true := by
      cases τ with
      | fn r ps => exact absurd hτ (hnf r ps)
      | _ => simp [Typed.isPtr, Typed.tyOf, hτ]
    have hty : Typed.qIsPtr X.P.enums ty true = true := by
      rw [heq] at hτ'
      cases τ with
      | fn r ps => exact absurd hτ (hnf r ps)
      | _ => simp [Typed.qIsPtr, heq, hτ]
    simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hpe, hie⟩, hP⟩, by rw [isIntTy_vo hiv.sliceV]; exact isIntTy_of hiv hii⟩, hty⟩, hsz0⟩

/-- Pointer subtraction: the frontend's `PtrDiffOK` gives the pointer
operands, the result `ptrdiff_t` (`long` on x86-64) and the positive
element size; the slice check gives the bound below `2 ^ 63`
(`Slice.ptrDiffScaleOk`). -/
theorem res_ptrDiff (hS : Setting Γ X) {a b : Expr} {sz : Nat} {ty : QualType} {c : ValueCat}
    {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.ptrDiff a b sz) ty c loc)) (hs : SOk X (.mk (.ptrDiff a b sz) ty c loc))
    (iha : ExprWT Γ a → SOk X a → Res true X a) (ihb : ExprWT Γ b → SOk X b → Res true X b) :
    Res true X (.mk (.ptrDiff a b sz) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  have hsc : Slice.ptrDiffScaleOk sz = true := ite_ok hn.1.1.2
  cases hw with
  | ptrDiff hC hok ha hb =>
    obtain ⟨hcat, hac, hbc, hT, hsa, hsb, hsz, -⟩ := hok
    obtain ⟨hae, hav⟩ := (iha ha (hs.child (by va_kid hs) hn.1.2 hc.1.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hac
    obtain ⟨hbe, hbv⟩ := (ihb hb (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hbc
    replace hv := hv.strict (not_scalV_of fun p h => by rw [h] at hT; cases hT)
    refine Res.rv hcat ?_ hv
    have hpa := isPointerTy_of_elemSize hsa
    have hpb := isPointerTy_of_elemSize hsb
    obtain ⟨τa, hτa⟩ := ptrV_of hav hpa
    obtain ⟨τb, hτb⟩ := ptrV_of hbv hpb
    have hnfa := noVoidArith_nf hn.1.1.1.1.2
    have hnfb := noVoidArith_nf hn.1.1.1.2
    have hl : Slice.QualType.slice? X.P.enums ty = some (.int .long) :=
      slice_int_of hv (P := X.P) (by simp [hT, Check.intKindOf]; rfl)
    vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, decide_eq_true_eq, hl, hT, beq_self_eq_true, and_true, true_and]
    exact ⟨⟨⟨⟨⟨hae, hbe⟩, isPtrV_of hτa fun r ps h => hnfa r ps (h ▸ hτa)⟩,
      isPtrV_of hτb fun r ps h => hnfb r ps (h ▸ hτb)⟩, hsz⟩, hsc⟩

theorem res_ptrCompoundAssign (hS : Setting Γ X) {l i : Expr} {sz : Nat} {sub : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.ptrCompoundAssign l i sz sub) ty c loc))
    (hs : SOk X (.mk (.ptrCompoundAssign l i sz sub) ty c loc))
    (ihl : ExprWT Γ l → SOk X l → Res true X l) (ihi : ExprWT Γ i → SOk X i → Res true X i) :
    Res true X (.mk (.ptrCompoundAssign l i sz sub) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  replace ihi := fun hw hs' hp => (ihi hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | ptrCompoundAssign hC hok hconst hl hi =>
    obtain ⟨hcat, ⟨hlc, -, -⟩, hic, hii, -, hsz, -, hTe⟩ := hok
    obtain ⟨hll, hlo⟩ := (ihl hl (hs.child (by va_kid hs) hn.1.2 hc.1.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).2 hlc
    obtain ⟨hie, hiv⟩ := (ihi hi (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))
      (not_scalV_of fun q h => by rw [h] at hii; simp [isIntegerTy, intKindOf] at hii)).1 hic
    refine Res.rvV hcat ?_ hv
    have hpp := isPointerTy_of_elemSize hsz
    obtain ⟨h1, hlv, ⟨τ, hτ⟩, hnv⟩ := store_ptrV hv hlo hTe hpp
    have hnf : ∀ r ps, τ ≠ .fn r ps := fun r ps h => noVoidArith_nf hn.1.1 r ps (h ▸ hτ)
    simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨hll, isPtrV_of hτ hnf⟩, hie⟩, by rw [isIntTy_vo hiv.sliceV]; exact isIntTy_of hiv hii⟩,
      by simpa [Typed.tyOf] using h1⟩, elemSizeV_pos hlv hτ hc.1.1.1 hsz hnf⟩, hnv⟩

theorem res_ptrIncDec (_hS : Setting Γ X) {pre inc : Bool} {l : Expr} {sz : Nat} {ty : QualType}
    {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.ptrIncDec pre inc l sz) ty c loc))
    (hs : SOk X (.mk (.ptrIncDec pre inc l sz) ty c loc))
    (ihl : ExprWT Γ l → SOk X l → Res true X l) :
    Res true X (.mk (.ptrIncDec pre inc l sz) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  cases hw with
  | ptrIncDec hC hok hconst hl =>
    obtain ⟨hcat, ⟨hlc, -, -⟩, hsz, -, hTe⟩ := hok
    obtain ⟨hll, hlo⟩ := (ihl hl (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).2 hlc
    refine Res.rvV hcat ?_ hv
    have hpp := isPointerTy_of_elemSize hsz
    obtain ⟨h1, -, ⟨τ, hτ⟩, hnv⟩ := store_ptrV hv hlo hTe hpp
    have hnf : ∀ r ps, τ ≠ .fn r ps := fun r ps h => noVoidArith_nf hn.1 r ps (h ▸ hτ)
    simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hll, isPtrV_of hτ hnf⟩, by simpa [Typed.tyOf] using h1⟩, hnv⟩

/-- A `_Bool` of the slice is one with `volatile` admitted too (`sliceV?`). -/
theorem sliceV?_of_slice?_bool {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.slice? es q = some (.int .bool)) :
    Slice.QualType.sliceV? es q = some (.int .bool) := by
  obtain ⟨t, qs, a⟩ := q
  simp only [Slice.QualType.slice?, Slice.QualType.sliceV?] at h ⊢
  split at h
  · rename_i hq
    rw [if_pos (by simp_all [Slice.sliceQuals, Slice.sliceQualsAt])]
    cases t
    case int k =>
      simp only [Slice.CType.slice?, Slice.CType.sliceV?] at h ⊢
      split at h <;> simp_all
    case pointer x =>
      exfalso
      unfold Slice.CType.slice? at h
      split at h <;> (try split at h) <;> (try split at h) <;> simp_all
    all_goals simp [Slice.CType.slice?] at h <;> simp [Slice.CType.sliceV?, h]
  · cases h

/-- The intake's refusal of `_Bool` (`Slice.notBoolTy`, which reads a
`volatile _Bool` as `_Bool`) gives the typing facts' at every flag
`vol`. -/
theorem notBool_of {es : Array EnumInfo} {q : QualType} {vol : Bool} (h : Slice.notBoolTy es q = true) : (!Typed.qIsBool es q vol) = true := by
  simp only [Slice.notBoolTy, bne_iff_ne, ne_eq] at h
  cases vol
  · simp only [Typed.qIsBool, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    exact fun h' => h (sliceV?_of_slice?_bool h')
  · simpa [Typed.qIsBool] using h

theorem sliceIsInt {es : Array EnumInfo} {q : QualType} (h : Slice.isIntTy es q = true) : ∃ k, Slice.QualType.slice? es q = some (.int k) := by
  unfold Slice.isIntTy at h
  split at h
  · rename_i k hk; exact ⟨k, hk⟩
  · cases h

/-- A designator of the slice is no bit-field (`Slice.ExprNode.forbidden?`). -/
theorem bitFieldOf_none {es : Array LeanCFrontend.Ast.EnumInfo} {x : Expr} {d rd : Bool} (h : (checkExpr es x d true rd).rejections.isEmpty = true) :
    bitFieldOf? Γ x = none := by
  obtain ⟨n, ty, c, loc⟩ := x
  cases n
  case bitField e cc i => have := forbidden_none h; simp [Slice.ExprNode.forbidden?] at this
  all_goals unfold bitFieldOf?; rfl

theorem commonReal_float {t : Target} {p : Program} {a : CType} {fk : FloatKind}
    (h : commonReal t p a (.int .int) = some (.float fk)) : a = .float fk := by
  cases a <;> simp only [commonReal] at h <;> (try split at h) <;> simp_all

theorem commonReal_float_left {t : Target} {p : Program} {fk : FloatKind} {r : CType}
    (h : commonReal t p (.float fk) (.int .int) = some r) : r = .float fk := by
  simp [commonReal, isIntegerTy, intKindOf] at h; exact h.symm

/-- The usual arithmetic conversions give no enumerated type. -/
theorem commonReal_notEnum {t : Target} {p : Program} {a b r : CType} :
    commonReal t p a b = some r → (!(r matches .enum _)) = true := by
  intro h
  cases r <;> try rfl
  exfalso
  unfold commonReal at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp at h

theorem real_not_ptr {T : Target} {P : Program} {t : CType} (h : isRealTy T P t = true) :
    ∀ p, t ≠ .pointer p := by
  intro p hp; subst hp; simp [isRealTy, isIntegerTy, intKindOf] at h

theorem res_incDec (hS : Setting Γ X) {pre inc : Bool} {l : Expr} {k : ArithKind} {ct : QualType} {fe : Bool}
    {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.incDec pre inc l k ct fe) ty c loc))
    (hs : SOk X (.mk (.incDec pre inc l k ct fe) ty c loc))
    (ihl : ExprWT Γ l → SOk X l → Res true X l) :
    Res true X (.mk (.incDec pre inc l k ct fe) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  replace ihl := fun hw hs' hp => (ihl hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  have hv := fun hd => ValTy.of_mk hs.check (by simp [Desig]) hd
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode] at hc
  have hkc := ite_ok hn.1.1
  have hnb := ite_ok hn.1.2
  cases hw with
  | incDec hC hok hconst hl =>
    obtain ⟨hcat, ⟨hlc, -, -⟩, hlr, hct, hak, -, hTe⟩ := hok
    replace hv := hv (not_scalV_of (not_ptr_erase hTe (real_not_ptr hlr)))
    have hls := hs.child (by va_kid hs) hn.2 hc (by intro s h; simp [C.exprRefs, C.nodeRefs, h])
    obtain ⟨hll, hlo⟩ := (ihl hl hls (not_scalV_of (real_not_ptr hlr))).2 hlc
    simp only [bitFieldOperandTy?, bitFieldOf_none hls.check, Option.bind_none, Option.map_none] at hct
    refine Res.rv hcat ?_ hv
    cases hlf : Typed.isFlt l
    · have hnl := not_float_of hlo.fltTy hlf
      have hkc' : (Slice.intKind k && Slice.isIntTy X.P.enums ct) = true := by
        rcases Bool.or_eq_true_iff.1 hkc with h | h
        · exact h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 h.2
          rw [(flt_parts hfk).2.1] at hct
          exact absurd (commonReal_float hct) (hnl fk)
      simp only [Bool.and_eq_true] at hkc'
      obtain ⟨h1, hsome⟩ := store_slice hv hlo hTe hnl
      obtain ⟨lk, hlk⟩ := int_of_slice hsome hlr
      obtain ⟨ck, hck⟩ := sliceIsInt hkc'.2
      vo_simp [Typed.expr, Typed.fltNode, hlf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Typed.tyOf, beq_iff_eq, Typed.isIntTy]
      exact ⟨⟨⟨⟨⟨⟨arithOk_of hck hak hkc'.1, hll⟩, isIntTy_of_slice hlk⟩, isIntTy_of_slice hck⟩,
        commonReal_notEnum hct⟩, h1, notBool_of hnb⟩, nonvol_of_slice hsome⟩
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hlf
      obtain ⟨-, hlt, hfk'⟩ := flt_parts hfk
      rw [hlt] at hct
      have hctt := commonReal_float_left hct
      have hcf : Slice.QualType.flt? ct = some fk := by
        rcases Bool.or_eq_true_iff.1 hkc with h | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨ck, hck⟩ := sliceIsInt h.2
          rcases slice_ty_eq hck with he | ⟨_, he, -⟩ <;> rw [he] at hctt <;> cases hctt
        · simp only [Bool.and_eq_true] at h
          obtain ⟨fk', hfk2⟩ := Option.isSome_iff_exists.1 h.2
          rw [(flt_parts hfk2).2.1] at hctt; cases hctt; exact hfk2
      rw [hctt] at hak
      have hfa := (fltArith_of hak hfk').1
      have hft : Slice.QualType.flt? ty = some fk := hv.fltTy fk (erase_float (by rw [hTe, hlt]; rfl))
      vo_simp [Typed.expr, Typed.fltNode, hlf, ↓reduceIte, Typed.nodeF, hll, hcf, hfk, hft, hfa,
        beq_self_eq_true, Bool.and_self]

theorem compoundConv_of {a b : ConvKind} (h : Slice.compoundConvOk a b = true) : Typed.compoundConv a b = true := by
  revert h; cases a <;> cases b <;> decide

theorem res_compoundAssign (hS : Setting Γ X) {op : ArithOp} {k : ArithKind} {l r : Expr} {ct : QualType}
    {c₁ c₂ : ConvKind} {fe : Bool} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.compoundAssign op k l r ct c₁ c₂ fe) ty c loc))
    (hs : SOk X (.mk (.compoundAssign op k l r ct c₁ c₂ fe) ty c loc))
    (ihl : ExprWT Γ l → SOk X l → Res true X l) (ihr : ExprWT Γ r → SOk X r → Res true X r) :
    Res true X (.mk (.compoundAssign op k l r ct c₁ c₂ fe) ty c loc) := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  replace ihl := fun hw hs' hp => (ihl hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  replace ihr := fun hw hs' hp => (ihr hw hs').strictIn hs (by simp [freeOps, Slice.ExprNode.volOperands, C.kidsOf]) hp
  have hv := fun hd => ValTy.of_mk hs.check (by simp [Desig]) hd
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  have hkc := ite_ok hn.1.1.1
  have hnb := ite_ok hn.1.1.2
  have hk2 : (Slice.intKind k || Slice.fltKind k) = true := by
    rcases Bool.or_eq_true_iff.1 hkc with h | h <;> simp only [Bool.and_eq_true] at h <;> simp [h.1.1]
  cases hw with
  | compoundAssign hC hok hconst hl hr =>
    obtain ⟨hcat, ⟨hlc, -, -⟩, hrc, -, hTe, hm⟩ := hok
    rw [kind_complexOf hk2] at hm
    obtain ⟨hlr, hrr, hpct, hak, -, -, hsh, -, hto, -⟩ := hm
    replace hv := hv (not_scalV_of (not_ptr_erase hTe (real_not_ptr hlr)))
    have hls := hs.child (by va_kid hs) hn.1.2 hc.1 (by intro s h; simp [C.exprRefs, C.nodeRefs, h])
    obtain ⟨hll, hlo⟩ := (ihl hl hls (not_scalV_of (real_not_ptr hlr))).2 hlc
    obtain ⟨hre, hrv⟩ := (ihr hr (hs.child (by va_kid hs) hn.2 hc.2 (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))
      (not_scalV_of (real_not_ptr hrr))).1 hrc
    simp only [bitFieldOperandTy?, bitFieldOf_none hls.check, Option.bind_none, Option.map_none, or_false] at hto
    refine Res.rv hcat ?_ hv
    cases hcf : (Slice.QualType.flt? ct).isSome
    · have hkc' : (Slice.intKind k && Slice.isIntTy X.P.enums ct && Slice.compoundConvOk c₁ c₂) = true := by
        rcases Bool.or_eq_true_iff.1 hkc with h | h
        · exact h
        · simp [hcf] at h
      simp only [Bool.and_eq_true] at hkc'
      obtain ⟨⟨hkk, hct⟩, hcv⟩ := hkc'
      obtain ⟨ck, hck⟩ := sliceIsInt hct
      have hctt : ct.ty = .int ck := by
        rcases slice_ty_eq hck with he | ⟨_, he, -⟩
        · exact he
        · rw [he] at hpct; simp [isPromotedArith] at hpct
      have hnl : ∀ fk, l.ty.ty ≠ .float fk := by
        intro fk hlt
        rw [hlt, hctt] at hto
        unfold Slice.compoundConvOk at hcv
        cases c₁ <;> simp only [Bool.false_and, Bool.false_eq_true] at hcv <;>
          simp [ConvPairOK, intKindOf, corrReal, commonReal, isIntegerTy] at hto
      obtain ⟨h1, hsome⟩ := store_slice hv hlo hTe hnl
      obtain ⟨lk, hlk⟩ := int_of_slice hsome hlr
      have hlf : Typed.isFlt l = false := isFlt_of_ty hnl
      have hro : Typed.rightOkC X.P.enums op r ct = true := by
        cases op <;> simp only [ArithOp.isShift, ite_true, ite_false, Bool.false_eq_true] at hsh <;>
          simp only [Typed.rightOkC, Typed.tyOf, beq_iff_eq, Typed.isIntTy]
        all_goals first
          | exact isIntTy_of hrv hsh.2.1
          | exact slice_eq_of_erase hrv.quals (slice_quals hck) hsh
      vo_simp [Typed.expr, Typed.fltNode, hcf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Typed.tyOf, beq_iff_eq, Typed.isIntTy]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨arithOk_of hck hak hkk, hll⟩, isIntTy_of_slice hlk⟩, by rw [hctt]; rfl⟩, hre⟩, hro⟩,
        isIntTy_of_slice hck⟩, h1⟩,
        compoundConv_of hcv, notBool_of hnb⟩, nonvol_of_slice hsome⟩
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hcf
      obtain ⟨-, hctt, hfk'⟩ := flt_parts hfk
      have hkc' : (Slice.fltKind k && (Slice.QualType.flt? ct).isSome && Slice.fltOp op && c₁ == .usualArith &&
          c₂ == .assign) = true := by
        rcases Bool.or_eq_true_iff.1 hkc with h | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨ck, hck⟩ := sliceIsInt h.1.2
          rcases slice_ty_eq hck with he | ⟨_, he, -⟩ <;> rw [he] at hctt <;> cases hctt
        · exact h
      have hop : Slice.fltOp op = true := by simp only [Bool.and_eq_true] at hkc'; exact hkc'.1.1.2
      have hc12 : (c₁ == .usualArith && c₂ == .assign) = true := by
        simp only [Bool.and_eq_true] at hkc' ⊢; exact ⟨hkc'.1.2, hkc'.2⟩
      rw [hctt] at hak
      have hfa := (fltArith_of hak hfk').1
      have hns : op.isShift = false := by cases op <;> simp_all [Slice.fltOp, ArithOp.isShift]
      rw [hns] at hsh
      simp only [Bool.false_eq_true, ite_false] at hsh
      have hfr : Typed.fltOf r = some fk := hrv.fltTy fk (erase_float (by rw [hsh, hctt]; rfl))
      have hlok : (Typed.isIntTy X.P.enums l && !Typed.qIsBool X.P.enums l.ty || Typed.isFlt l) = true := by
        cases hlf : Typed.isFlt l
        · obtain ⟨-, hsome⟩ := store_slice hv hlo hTe (not_float_of hlo.fltTy hlf)
          obtain ⟨lk, hlk⟩ := int_of_slice hsome hlr
          simp [Typed.isIntTy, isIntTy_of_slice hlk, notBool_of hnb]
        · simp
      have hsv : Typed.sameVal X.P.enums ty l.ty = true := by
        simp only [Typed.sameVal, slice_eq_of_erase hv.quals hlo.quals hTe, flt_eq_of_erase hv.fltTy hlo.fltTy hTe,
          beq_self_eq_true, Bool.and_self]
      vo_simp [Typed.expr, Typed.fltNode, hcf, ↓reduceIte, Typed.nodeF, hop, hfk, hfa, hll, hlok, hre, hfr, hsv,
        beq_self_eq_true, Bool.and_self, Bool.true_and]
      simpa using hc12

theorem npc_parts {T : Target} {P : Program} {x : Expr} (h : isNullPtrConst T P x = true) :
    x.cat = .rvalue ∧ x.ty.ty ≠ .void ∧ ∀ k, x.ty.ty ≠ .float k := by
  unfold isNullPtrConst at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun hv => ?_, fun k hv => ?_⟩
  all_goals
    rcases h.2 with (h | h) | h
    · rw [hv] at h; cases h
    · rw [hv] at h; simp [isIntegerTy, intKindOf] at h
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [Expr.ty] at hv
        rw [hv] at h; cases h.1.1
      · cases h

/-- A null pointer constant is of no scalar of `ScalV`: an integer,
`nullptr_t` or a plain `void *`. -/
theorem npc_not_scalV {T : Target} {P : Program} {x : Expr} (h : isNullPtrConst T P x = true) : ¬ ScalV P.enums x.ty := by
  intro hs
  obtain ⟨n, xt, xc, xl⟩ := x
  change ScalV P.enums xt at hs
  obtain ⟨p, hp⟩ := hs.ptr
  have hp' : (Expr.mk n xt xc xl).ty.ty = .pointer p := hp
  unfold isNullPtrConst at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with (h | h) | h
  · simp [hp'] at h
  · simp [hp', isIntegerTy, intKindOf] at h
  · split at h
    · rename_i heq
      injection heq with _ hT; subst hT
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have he := h.1.1
      obtain ⟨t, qs, w⟩ := xt
      simp only [QualType.ty] at hp he; subst hp
      obtain ⟨pt, pq, pw⟩ := p
      simp only [CType.erase, QualType.erase, CType.pointer.injEq, QualType.mk.injEq] at he
      obtain ⟨hpt, rfl, -⟩ := he
      cases pt <;> simp [CType.erase] at hpt
      rcases hs with hs | ⟨hf, -, -⟩
      · simp [VolPtrTy, Lower.volPtrG] at hs
      · simp [Slice.CType.isFnPtr, QualType.ty] at hf
    · cases h

theorem intToInt_parts {es : Array EnumInfo} {a b : QualType} (h : Slice.intToIntConv es a b = true) :
    (∃ k, Slice.QualType.slice? es a = some (.int k)) ∧ ∃ k, Slice.QualType.slice? es b = some (.int k) ∧ k ≠ .bool := by
  unfold Slice.intToIntConv at h
  split at h
  · rename_i k₁ k₂ h₁ h₂
    exact ⟨⟨k₁, h₁⟩, k₂, h₂, fun e => by rw [e] at h; exact absurd h (by decide)⟩
  · cases h

/-- A slice type is not a floating type. -/
theorem flt_of_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨p, τ', rfl, rfl⟩ <;> rfl

theorem intConv_ok {es : Array EnumInfo} {k : ConvKind} {loc : SrcPos} {a b : QualType} {n : Bool}
    (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion)
    (h : (Slice.checkConv es loc k a b true (nullSrc := n)).rejections.isEmpty = true) :
    Slice.intToIntConv es a b = true ∨ Slice.fltConvOk es k a b = true ∨ Slice.identityPtrCast es k a b = true := by
  revert h
  cases hi : Slice.intToIntConv es a b
  · cases hp : Slice.identityPtrCast es k a b
    · cases hf : Slice.fltConvOk es k a b
      · rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          simp only [Slice.checkConv, hi, hp, hf, Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;>
          repeat' (first | (simp_all [reject_ne]; done) | split)
      · intro; exact .inr (.inl rfl)
    · intro; exact .inr (.inr rfl)
  · intro; exact .inl rfl

/-- A conversion of the floats slice between integer and floating types
has a floating operand or a floating result. -/
theorem fltConv_flt {es : Array EnumInfo} {k : ConvKind} {a b : QualType} (h : Slice.fltConvOk es k a b = true) :
    ((Slice.QualType.flt? a).isSome || (Slice.QualType.flt? b).isSome) = true := by
  unfold Slice.fltConvOk at h
  cases h1 : (Slice.QualType.flt? a).isSome <;> cases h2 : (Slice.QualType.flt? b).isSome <;> simp_all

theorem conv_not_flt {x : Expr} {ty : QualType} (hx : ∀ k, x.ty.ty ≠ .float k) (ht : ∀ k, ty.ty ≠ .float k) :
    (Typed.isFlt x || (Slice.QualType.flt? ty).isSome) = false := by
  rw [isFlt_of_ty hx, flt_of_ty ht]; rfl

theorem not_float_of_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) : ∀ k, q.ty ≠ .float k :=
  fun k hk => by
    obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
    simp only [QualType.ty] at hk; subst hk; simp [Slice.CType.slice?] at ht

theorem not_float_of_sliceV {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceV? es q = some τ) : ∀ k, q.ty ≠ .float k :=
  fun k hk => by
    obtain ⟨t, qs, w, rfl, ht⟩ := Lower.sliceV_ty h
    simp only [QualType.ty] at hk; subst hk; simp [Slice.CType.sliceV?] at ht

/-- **A function designator's decay** (C17 6.3.2.1p4): a named function
or `*p` of a pointer to a function (`Slice.checkFnDesignator`), to the
pointer to its type (`Slice.checkConv`). -/
theorem res_fnDecay (hS : Setting Γ X) {x : Expr} {fc fe : Bool} {rp} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.conv .functionDecay x fc fe rp) ty c loc))
    (hs : SOk X (.mk (.conv .functionDecay x fc fe rp) ty c loc))
    (ihp : ∀ p sb, x.node = .deref p sb → ExprWT Γ p → SOk X p → Res true X p) :
    Res true X (.mk (.conv .functionDecay x fc fe rp) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  replace hc := hc.2
  obtain ⟨hk, hd⟩ := hn
  have hT : Typed.qIsFnPtr X.P.enums ty true = true ∧ Slice.QualType.sliceV? X.P.enums ty = Slice.CType.sliceV? X.P.enums (.pointer x.ty) := by
    obtain ⟨r, ps, h1, h2⟩ := fnDecay_sigV hk
    exact ⟨by simp [Typed.qIsFnPtr, h1, Slice.Ty.isFnPtr], h1.trans h2.symm⟩
  have hsub : ∀ s ∈ C.exprRefs x, s ∈ C.exprRefs (.mk (.conv .functionDecay x fc fe rp) ty c loc) := by
    intro s h; simp [C.exprRefs, C.nodeRefs, h]
  obtain ⟨τ, hτ⟩ : ∃ τ, Slice.QualType.sliceV? X.P.enums ty = some τ := by
    have h1 := hT.1
    simp only [Typed.qIsFnPtr] at h1
    cases h2 : Slice.QualType.sliceV? X.P.enums ty with
    | none => rw [h2] at h1; cases h1
    | some τ => exact ⟨τ, rfl⟩
  have hf : (Typed.isFlt x || (Slice.QualType.flt? ty).isSome) = false := by
    refine conv_not_flt ?_ (not_float_of_sliceV hτ)
    intro k hk
    have h1 := hT.1
    have h2 := hT.2
    rw [hτ] at h2
    simp only [Typed.qIsFnPtr, hτ, Option.any_some] at h1
    revert hk h2
    generalize x.ty = q
    obtain ⟨t, qs, w⟩ := q
    intro hk h2
    simp only [QualType.ty] at hk; subst hk
    cases k <;> simp only [Slice.CType.sliceV?, Slice.QualType.elemV?] at h2 <;> (try split at h2) <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at h2 <;>
      (subst h2; simp [Slice.Ty.isFnPtr] at h1)
  cases hw with
  | conv hC hcat hok hcf _ hx =>
    refine Res.rvV hcat ?_ hv
    vo_simp [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
      beq_iff_eq]
    refine ⟨⟨?_, hT.1⟩, hT.2⟩
    obtain ⟨xn, xt, xc, xl⟩ := x
    cases xn
    case var v =>
      rcases v with x | ⟨f, _ | n⟩
      · simp [Slice.checkFnDesignator, reject_ne] at hd
      · refine ⟨?_, rfl⟩
        cases hx with
        | varGlobal hC' hcat' hg hgs hq hcomp =>
          simpa [Typed.lvalue] using declLinkage_of_global (hS.prog ▸ hg) hgs
        | varFunction hC' hcat' hf hfs hq hcomp =>
          simpa [Typed.lvalue] using declLinkage_of_fun (hS.prog ▸ hf) hfs
      · simp [Slice.checkFnDesignator, reject_ne] at hd
    case deref p sb =>
      simp only [Slice.checkFnDesignator] at hd
      refine ⟨?_, rfl⟩
      cases hx with
      | deref hC' hok' hp =>
        obtain ⟨-, hpc, -, hm⟩ := hok'
        have hcp := compNode_of hc
        simp only [compNode] at hcp
        have hsp : SOk X p := ⟨⟨_, hd⟩, hcp, fun s h => hs.refs s (hsub s (by
          simp [C.exprRefs, C.nodeRefs, h])), by va_kid hs⟩
        obtain ⟨hpe, hpv⟩ := (ihp p sb rfl hp hsp).1 hpc
        simp only [Typed.lvalue, Bool.and_eq_true]
        refine ⟨hpe, isPtrFnV_of hpv ?_⟩
        split at hm
        · rename_i q hq; simp [hq, isPointerTy]
        · cases hm
    all_goals simp [Slice.checkFnDesignator, reject_ne] at hd

theorem ptrToPtr_of {es : Array EnumInfo} {loc : SrcPos} {a b : QualType} {n : Bool}
    (h : (Slice.checkConv es loc .pointerToPointer a b (nullSrc := n)).rejections.isEmpty = true) : Slice.ptrToPtrConv es a b = true := by
  simp only [Slice.checkConv] at h
  cases hp : Slice.ptrToPtrConv es a b
  · rw [hp] at h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h <;> (repeat' split at h) <;> simp [reject_ne] at h
  · rfl

/-- A pointer conversion of the slice is neither from nor to a pointer to
a function, or between two of them (`Slice.ptrToPtrConv`, fn-ptr
F3b-i). -/
theorem ptrToPtr_nf {es : Array EnumInfo} {a b : QualType} (h : Slice.ptrToPtrConv es a b = true) :
    ((∀ r ps, Slice.QualType.sliceV? es a ≠ some (.ptr (.fn r ps))) ∧
      ∀ r ps, Slice.QualType.sliceV? es b ≠ some (.ptr (.fn r ps))) ∨
    (Typed.qIsFnPtr es a true = true ∧ Typed.qIsFnPtr es b true = true) := by
  unfold Slice.ptrToPtrConv at h
  split at h
  · rename_i ha hb
    exact .inr ⟨by simp [Typed.qIsFnPtr, Lower.sliceV_of_sliceP ha, Slice.Ty.isFnPtr],
      by simp [Typed.qIsFnPtr, Lower.sliceV_of_sliceP hb, Slice.Ty.isFnPtr]⟩
  · cases h
  · cases h
  · rename_i t t' _ hna hnb ha hb
    refine .inl ⟨fun r ps he => ?_, fun r ps he => ?_⟩
    · rw [← Lower.slicePG_eq, sliceP_fn he] at ha; cases ha; exact hna _ _ rfl
    · rw [← Lower.slicePG_eq, sliceP_fn he] at hb; cases hb; exact hnb _ _ rfl
  · cases h

theorem isFnPtr_shape {t : CType} (h : Slice.CType.isFnPtr t = true) :
    ∃ f qs w, t = .pointer (.mk (.function f) qs w) := by
  unfold Slice.CType.isFnPtr at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

/-- An identity cast of the slice is of no pointer to a function. -/
theorem identity_nf {es : Array EnumInfo} {k : ConvKind} {s d : QualType} (h : Slice.identityPtrCast es k s d = true) :
    ∀ r ps, Slice.QualType.sliceV? es s ≠ some (.ptr (.fn r ps)) := by
  intro r ps hq
  unfold Slice.identityPtrCast at h
  rw [← Lower.slicePG_eq, sliceP_fn hq] at h
  simp at h

theorem ScalV.flt {es : Array EnumInfo} {q : QualType} (h : ScalV es q) : Slice.QualType.flt? q = none := by
  obtain ⟨p, hp⟩ := h.ptr
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hp; subst hp
  simp [Slice.QualType.flt?]


theorem ValTyV.volOk {es : Array EnumInfo} {q : QualType} (h : ValTyV es true q) : (!Slice.volPointee q || Slice.volPtrTy q) = true := by
  rcases h with h | ⟨-, h | h⟩
  · simp [h.volPointee]
  · rw [← Lower.volPtrG_eq]; simp [show Lower.volPtrG q = true from h]
  · obtain ⟨hf, hs, -⟩ := h
    obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at hf
    cases t with
    | pointer p =>
      obtain ⟨pt, pq, pw⟩ := p
      cases pt
      case function f =>
        have hp : Slice.plainQuals pq = true := by
          obtain ⟨r, ps, v, pr⟩ := f
          simp only [Slice.QualType.sliceV?, Slice.CType.sliceV?] at hs
          split at hs
          · split at hs
            · simp_all
            · simp at hs
          · simp at hs
        simp [Slice.volPointee, C.hasVolatile, plain_iff.1 hp]
      all_goals simp [Slice.CType.isFnPtr] at hf
    | _ => simp [Slice.CType.isFnPtr] at hf

theorem res_conv' (_hS : Setting Γ X) {k : ConvKind} {x : Expr} {fc fe : Bool} {rp} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} (hk0 : k ≠ .functionDecay)
    (hw : ExprWT Γ (.mk (.conv k x fc fe rp) ty c loc)) (hs : SOk X (.mk (.conv k x fc fe rp) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x)
    (ihd : ExprWT Γ x → SOk X x true → x.cat = .rvalue → Typed.expr X x true false true = true) :
    Res true X (.mk (.conv k x fc fe rp) ty c loc) := by
  cases Γ; obtain rfl := _hS.prog
  -- The operand of a conversion other than a read and a decay is free of
  -- volatile parts (`Slice.ExprNode.volForbidden?`).
  have hfree : k ≠ .lvalue → k ≠ .arrayDecay → Slice.volFreeOperand x = true := fun h1 h2 =>
    SOk.free hs (hn := fun _ h => by cases h) x (by cases k <;> simp_all [freeOps, Slice.ExprNode.volOperands, C.kidsOf])
  have hvV := ValTyV.of_mk hs.check (by simp [Desig])
  have hv : ¬ ScalV X.P.enums ty → ValTy X.P.enums ty := fun hd => ValTy.of_mk hs.check (by simp [Desig]) hd
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  have hn' : (Slice.checkConv X.P.enums loc k x.ty ty true (nullSrc := Slice.nullVoidConst x)).rejections.isEmpty = true ∧
      ∃ rd', (checkExpr X.P.enums x (k == .toVoid) true rd').rejections.isEmpty = true := by
    cases k <;> first
      | exact absurd rfl hk0
      | (simp only [checkNode, rej_append, isEmpty_append] at hn
         first | exact ⟨hn.1, _, hn.2⟩ | exact ⟨hn.1.2, _, hn.2⟩)
  simp only [compNode] at hc
  obtain ⟨hk, _, hxs⟩ := hn'
  have hsub : ∀ s ∈ C.exprRefs x, s ∈ C.exprRefs (.mk (.conv k x fc fe rp) ty c loc) := by
    intro s h; simp [C.exprRefs, C.nodeRefs, h]
  cases hw with
  | conv hC hcat hok hcf _ hx =>
    obtain ⟨-, hm⟩ := hok
    have hrV : (k == .toVoid) = false → Res true X x := fun hk' =>
      ih hx (hs.child (by va_kid hs) (hk' ▸ hxs) hc hsub)
    refine Res.rvV hcat ?_ hvV
    have hint : (k = .intPromotion ∨ k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) →
        Res true X x → x.cat = .rvalue → Typed.expr X (.mk (.conv k x fc fe rp) ty c loc) true false true = true := by
      intro hkk hr hxc
      obtain ⟨hxe, -⟩ := hr.1 hxc
      rcases intConv_ok hkk hk with hi | hfc | hid
      · obtain ⟨⟨a, ha⟩, b, hb, hbb⟩ := intToInt_parts hi
        have hf := conv_not_flt (not_float_of_slice ha) (not_float_of_slice hb)
        have hT : Typed.qIsIntTy X.P.enums ty = true ∧ (!Typed.qIsBool X.P.enums ty) = true := by
          constructor <;> simp [Typed.qIsIntTy, Typed.qIsBool, hb, hbb]
        rcases hkk with rfl | rfl | rfl | rfl | rfl <;>
          vo_simp [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.intConv,
            Bool.and_eq_true, Bool.or_eq_true, Bool.true_and] <;>
          exact ⟨hxe, Or.inl ⟨isIntTy_of_slice ha, hT⟩⟩
      · have hf : (Typed.isFlt x || (Slice.QualType.flt? ty).isSome) = true := fltConv_flt hfc
        rcases hkk with rfl | rfl | rfl | rfl | rfl <;>
          vo_simp [Typed.expr, Typed.fltNode, hf, ↓reduceIte, Typed.nodeF, hxe, hfc, Bool.and_self]
      · have hnf := identity_nf hid
        obtain ⟨rfl, ⟨τ, hτ⟩, hd, -⟩ := identityPtrCast_spec hid
        have hf := conv_not_flt (not_float_of_sliceV hτ) (not_float_of_sliceV (hd.trans hτ))
        simp only [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.intConv,
          Bool.and_eq_true, Bool.or_eq_true, Bool.true_and]
        have hnτ : ∀ r ps, τ ≠ .fn r ps := fun r ps h => hnf r ps (h ▸ hτ)
        refine ⟨hxe, Or.inr ⟨⟨hid, isPtrV_of hτ hnτ⟩, ?_⟩⟩
        cases τ with
        | fn r ps => exact absurd rfl (hnτ r ps)
        | _ => simp [Typed.qIsPtr, hd, hτ]
    cases k
    case lvalue =>
      obtain ⟨hxc, -, hTe, -⟩ := hm
      obtain ⟨hxl, hxo⟩ := (hrV rfl).2 hxc
      rcases hxo with hxo | ⟨-, -, hxv⟩ | ⟨-, hxp⟩
      rotate_left
      · -- A read of a volatile object (`Slice.volObjTy`): an integer
        -- other than `_Bool`, of its slice type.
        have hv := hv (not_scalV_of (not_ptr_erase hTe (volObjTy_np hxv)))
        have hxf : Typed.isFlt x = false := by simp [Typed.isFlt, Typed.fltOf, volObjTy_flt hxv]
        have htf : (Slice.QualType.flt? ty).isSome = false := flt_of_ty (not_float_erase hTe (volObjTy_nf hxv))
        obtain ⟨h1, h2⟩ := volRead hxv hv hTe
        simp only [Typed.expr, Typed.fltNode, hxf, htf, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Typed.node',
          Bool.and_eq_true, Typed.tyOf, beq_iff_eq, Typed.isScalar]
        exact ⟨⟨hxl, h2⟩, h1⟩
      · -- A read of a pointer to volatile (#1190 (a)), of its `sliceV?` type.
        have hsty : ScalV X.P.enums ty := (hvV.scalV_iff (.inr ⟨rfl, hxp⟩) hTe).2 hxp
        have hxf : Typed.isFlt x = false := by simp [Typed.isFlt, Typed.fltOf, hxp.flt]
        have htf : (Slice.QualType.flt? ty).isSome = false := by simp [hsty.flt]
        obtain ⟨τ, hτ⟩ := hsty.sliceV
        obtain ⟨σ, hσ⟩ := hxp.sliceV
        have he := sliceV_eq_of_isSome (es := X.P.enums) (by simp [hτ]) (by simp [hσ]) hTe
        simp only [Typed.expr, Typed.fltNode, hxf, htf, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Typed.node',
          Bool.and_eq_true, Typed.tyOf, beq_iff_eq, Typed.isScalar]
        exact ⟨⟨hxl, by simp [hσ]⟩, he⟩
      have hv := hv fun h => hxo.not_scalV (h.of_erase hxo.quals hTe)
      have hfe : Slice.QualType.flt? ty = Typed.fltOf x := flt_eq_of_erase hv.fltTy hxo.fltTy hTe
      cases hf : (Typed.isFlt x || (Slice.QualType.flt? ty).isSome)
      · simp only [Bool.or_eq_false_iff] at hf
        obtain ⟨h1, hsome⟩ := store_slice hv hxo hTe (not_float_of hxo.fltTy hf.1)
        vo_simp [Typed.expr, Typed.fltNode, hf.1, hf.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Typed.node',
          Bool.and_eq_true, Typed.tyOf, beq_iff_eq, Typed.isScalar]
        exact ⟨⟨hxl, hsome⟩, h1⟩
      · have hxf : Typed.isFlt x = true := by
          rw [hfe] at hf; simpa [Typed.isFlt] using hf
        vo_simp [Typed.expr, Typed.fltNode, hxf, Bool.true_or, ↓reduceIte, Typed.nodeF, hxl, hfe,
          beq_self_eq_true, Bool.and_self]
    case arrayDecay =>
      dsimp only at hm
      obtain ⟨e, n, hxa, hTe⟩ : ∃ e n, x.ty.ty = .array e n ∧ ty.ty.erase = (CType.pointer e).erase := by
        revert hm; split
        · rename_i e n h; intro hm; exact ⟨e, n, h, hm⟩
        · intro hm; cases hm
      have hxc : x.cat = .lvalue := by
        cases hxc : x.cat
        · rfl
        · exfalso
          obtain ⟨-, hxv | ⟨-, hxp⟩⟩ := (hrV rfl).1 hxc
          · rcases ValTy.cases hxv with h | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [h] at hxa <;> cases hxa
          · obtain ⟨p, hp⟩ := hxp.ptr; rw [hp] at hxa; cases hxa
      obtain ⟨hxl, hxo⟩ := (hrV rfl).2 hxc
      have htp : isPointerTy ty.ty = true := by rw [← isPointerTy_erase, hTe]; rfl
      have hf := conv_not_flt (x := x) (ty := ty) (fun k h => by rw [h] at hxa; cases hxa)
        (fun k h => by rw [h] at htp; cases htp)
      simp only [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
      refine ⟨hxl, ?_⟩
      -- An array of functions is no object type.
      have hnf : ∀ f qs w, ty.ty ≠ .pointer (.mk (.function f) qs w) := by
        intro f qs w hf
        rw [hf] at hTe
        obtain ⟨et, eq, ew⟩ := e
        simp only [CType.erase, QualType.erase, CType.pointer.injEq, QualType.mk.injEq] at hTe
        cases et <;> simp [CType.erase] at hTe
        generalize x.ty = xty at hxa hxo
        obtain ⟨xt, xq, xw⟩ := xty
        simp only [QualType.ty] at hxa; subst hxa
        rcases hxo with (h | h | h) | ⟨-, -, h⟩ | ⟨-, h⟩
        rotate_right
        · obtain ⟨p, hp⟩ := h.ptr; cases hp
        all_goals cases n <;>
          simp [Slice.QualType.object?, Slice.QualType.compObject?, Slice.QualType.slice?, Slice.CType.slice?,
            Slice.QualType.flt?, Slice.volObjTy] at h
      rcases hvV with hv | ⟨-, hvp | ⟨hvf, -, -⟩⟩
      · rw [qIsPtr_vo hv.sliceV]
        refine isPtr_of hv htp fun r ps hq => ?_
        obtain ⟨f, qs, w, hf⟩ := fnPtr_shape hq
        exact hnf f qs w hf
      · exact hvp.qIsPtr
      · obtain ⟨f, qs, w, hf⟩ := isFnPtr_shape hvf
        exact absurd hf (hnf f qs w)
    case toVoid =>
      obtain ⟨hxc, hT⟩ := hm
      have hxe := ihd hx (hs.child (by va_kid hs) hxs hc hsub) hxc
      have hv := hv (not_scalV_of fun p h => by rw [hT] at h; cases h)
      vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
      exact ⟨hxe, hv.void hT⟩
    case pointerToPointer =>
      obtain ⟨hxc, hxp, hTp⟩ := hm
      obtain ⟨hxe, hxv⟩ := (hrV rfl).1 hxc
      have hf := conv_not_flt (x := x) (ty := ty) (fun k h => by rw [h] at hxp; cases hxp)
        (fun k h => by rw [h] at hTp; cases hTp)
      simp only [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
      have hxq := hfree (by decide) (by decide)
      simp only [Slice.volFreeOperand, Bool.and_eq_true] at hxq
      have hep : (fc || !Slice.enumPtrCompat x.ty ty) = true := by
        simp only [checkNode, rej_append, isEmpty_append] at hn
        revert hn; cases fc <;> cases Slice.enumPtrCompat x.ty ty <;> simp (config := { decide := true }) [reject_ne]
      refine ⟨⟨⟨⟨hxe, hep⟩, ?_⟩, hxq.2⟩, hvV.volOk⟩
      rcases ptrToPtr_nf (ptrToPtr_of (n := Slice.nullVoidConst x) hk) with ⟨hna, hnb⟩ | ⟨hfa, hfb⟩
      · obtain ⟨τ, hτ⟩ := ptrV_of hxv hxp
        obtain ⟨σ, hσ⟩ := ptrV_of hvV hTp
        have h1 := isPtrV_of hτ fun r ps h => hna r ps (h ▸ hτ)
        have h2 : Typed.qIsPtr X.P.enums ty true = true := by
          cases σ with
          | fn r ps => exact absurd hσ (hnb r ps)
          | _ => simp [Typed.qIsPtr, hσ]
        simp [h1, h2]
      · -- Between two pointers to functions (fn-ptr F3b-i).
        have : Typed.isFnPtrE X.P.enums x true = true := by simpa [Typed.isFnPtrE, Typed.tyOf, Typed.qIsFnPtr] using hfa
        simp [this, hfb]
    case toBool =>
      obtain ⟨hxc, -⟩ := hm
      obtain ⟨hxe, hxv⟩ := (hrV rfl).1 hxc
      simp only [Slice.checkConv] at hk
      have hqb : Slice.QualType.slice? X.P.enums ty = some (.int .bool) ∧ (Typed.isFlt x = false → Typed.isScalar X.P.enums x true = true) := by
        split at hk
        · rename_i hb
          simp only [Slice.toBoolConv, Bool.and_eq_true, beq_iff_eq] at hb
          obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hb.1
          exact ⟨hb.2, fun _ => by simp [Typed.isScalar, Typed.tyOf, Lower.sliceV_of_sliceP hτ]⟩
        · try simp only at hk
          split at hk
          · rename_i hb
            simp only [Bool.and_eq_true, beq_iff_eq] at hb
            exact ⟨hb.2, fun h => by simp [Typed.isFlt, Typed.fltOf, hb.1] at h⟩
          · simp [reject_ne] at hk
      have hbool : Typed.qIsBool X.P.enums ty = true := by simp [Typed.qIsBool, hqb.1]
      have hbool' : Typed.qIsBool X.P.enums ty true = true := by
        simp [Typed.qIsBool, Lower.sliceV?_of_slice? hqb.1]
      have hft : (Slice.QualType.flt? ty).isSome = false := by rw [flt_of_slice hqb.1]; rfl
      cases hxf : Typed.isFlt x
      · simp only [Typed.expr, Typed.fltNode, hxf, hft, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Typed.node',
          Bool.and_eq_true]
        exact ⟨⟨hxe, hqb.2 hxf⟩, hbool'⟩
      · vo_simp [Typed.expr, Typed.fltNode, hxf, Bool.true_or, ↓reduceIte, Typed.nodeF, hxe, hbool, hbool',
          Bool.and_self]
    case nullToPointer =>
      obtain ⟨hnp, hTp⟩ := hm
      obtain ⟨hxc, hxnv, hxnf⟩ := npc_parts hnp
      obtain ⟨hxe, hxv⟩ := (hrV rfl).1 hxc
      have hTp' : isPointerTy ty.ty = true := by
        rcases hTp with h | h
        · exact h
        · exfalso
          rcases hvV with hv | ⟨-, hv⟩
          · rcases ValTy.cases hv with h' | ⟨_, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, h', -⟩ | ⟨_, _, h', -⟩ <;> rw [h'] at h <;> cases h
          · obtain ⟨p, hp⟩ := hv.ptr; rw [hp] at h; cases h
      have hf := conv_not_flt hxnf (fun k h => by rw [h] at hTp'; cases hTp')
      have hxs : Typed.isScalar X.P.enums x true = true := by
        rcases hxv with hxv | ⟨-, hxv⟩
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hxv.slice hxnv (flt_of_ty hxnf))
          simp [Typed.isScalar, Typed.tyOf, Lower.sliceV?_of_slice? hτ]
        · obtain ⟨τ, hτ⟩ := hxv.sliceV; simp [Typed.isScalar, Typed.tyOf, hτ]
      simp only [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
      exact ⟨⟨hxe, hxs⟩, isPtrFnV_of' hvV hTp'⟩
    case intPromotion => exact hint (.inl rfl) (hrV rfl) hm.1
    case usualArith => exact hint (.inr (.inl rfl)) (hrV rfl) hm.1
    case assign => exact hint (.inr (.inr (.inl rfl))) (hrV rfl) hm.1
    case cast => exact hint (.inr (.inr (.inr (.inl rfl)))) (hrV rfl) hm.1
    case defaultArgPromotion => exact hint (.inr (.inr (.inr (.inr rfl)))) (hrV rfl) hm.1
    case pointerToInt =>
      obtain ⟨hxc, -⟩ := hm
      obtain ⟨hxe, hxv⟩ := (hrV rfl).1 hxc
      simp only [Slice.checkConv] at hk
      have hb := ite_ok hk
      revert hb; unfold Slice.ptrToIntConv; split
      · intro hb; cases hb
      · rename_i hsrc hdst
        intro hb
        have hf := conv_not_flt (not_float_of_slice hsrc) (not_float_of_slice hdst)
        vo_simp [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
        have hxv' := hxv.strict fun h => by rw [h.slice] at hsrc; cases hsrc
        simp only [hxv'.volPointee, Bool.not_false, and_true]
        refine ⟨⟨hxe, ?_⟩, by simp [Typed.qIsIntTy, hdst], ?_⟩
        · simp only [Typed.isPtr, Typed.tyOf, hsrc] <;> split <;> simp_all
        · simp only [Typed.qIsBool, hdst]; revert hb; cases ‹IntKind› <;> first | decide | (intro; rfl)
      · intro hb; cases hb
    case intToPointer =>
      obtain ⟨hxc, -⟩ := hm
      obtain ⟨hxe, -⟩ := (hrV rfl).1 hxc
      simp only [Slice.checkConv] at hk
      have hb := ite_ok hk
      revert hb; unfold Slice.intToPtrConv; split
      · intro hb; cases hb
      · rename_i hsrc hdst
        intro _
        have hf := conv_not_flt (not_float_of_slice hsrc) (not_float_of_slice hdst)
        vo_simp [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
        refine ⟨⟨hxe, by simp [Typed.isIntTy, Typed.qIsIntTy, hsrc]⟩, ?_⟩
        simp only [Typed.qIsPtr, hdst] <;> split <;> simp_all
      · intro hb; cases hb
    case toTransparentUnion => exact hm.elim
    case functionDecay => exact absurd rfl hk0
    all_goals simp [Slice.checkConv, reject_ne] at hk

theorem res_conv (hS : Setting Γ X) {k : ConvKind} {x : Expr} {fc fe : Bool} {rp} {ty : QualType} {c : ValueCat}
    {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.conv k x fc fe rp) ty c loc)) (hs : SOk X (.mk (.conv k x fc fe rp) ty c loc))
    (ih : ExprWT Γ x → SOk X x → Res true X x)
    (ihd : ExprWT Γ x → SOk X x true → x.cat = .rvalue → Typed.expr X x true false true = true)
    (ihp : ∀ p sb, x.node = .deref p sb → ExprWT Γ p → SOk X p → Res true X p) :
    Res true X (.mk (.conv k x fc fe rp) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  by_cases hk : k = .functionDecay
  · subst hk; exact res_fnDecay hS hw hs ihp
  · exact res_conv' hS hk hw hs ih ihd

/-! ### Function types: the judgement's compatibility and `C.funCompat` -/

/-- The function types a signature of the slice points to (`Slice.Ty.fn`,
fn-ptr F3b-i): those a pointer to which, unqualified, has a slice type. -/
def FnSig (es : Array EnumInfo) (f : FunType) : Prop :=
  (Slice.CType.sliceV? es (.pointer (.mk (.function f) {} none))).isSome = true

/-- The type family of the compatibility lemmas, at `vol := true` (#1190
(a): with the pointers to volatile of the slice's signatures): `void`,
the types of `CType.sliceV?`, structures and unions, the function types
of the slice (`FnSig`), the arrays a pointer of the slice may point to
(`Slice.QualType.elemV?`, of the slice's qualifiers: its result depends
on the outermost qualifiers only through `Slice.sliceQualsAt`, which the
empty ones satisfy), and every floating type, `long double` included
(wider than a signature needs, so that `compat_erase` holds for all of
them). Since docs/design/ENUMS.md E3-ii they may hold enumerated types,
which compatibility compares at the unit's table (`C.tyCompatIn` at
`C.EnumCmp.within`). -/
def SigTy (es : Array EnumInfo) (t : CType) : Prop :=
  t = .void ∨ (Slice.CType.sliceV? es t).isSome = true ∨ (∃ c, t = .composite c) ∨
    (∃ f, t = .function f ∧ FnSig es f) ∨ (Slice.QualType.elemV? es (.mk t {} none)).isSome = true ∨
    ∃ k, t = .float k

theorem qualsAt_true {b : Bool} {q : Quals} (h : Slice.sliceQualsAt b q = true) : Slice.sliceQualsAt true q = true := by
  simp only [Slice.sliceQualsAt, Bool.and_eq_true] at h ⊢
  exact ⟨⟨by simp, h.1.2⟩, h.2⟩

theorem plain_at {q : Quals} (h : Slice.plainQuals q = true) : Slice.sliceQualsAt true q = true := by
  rw [plain_iff.1 h]; rfl

theorem qslice_ct {es : Array EnumInfo} {t : CType} {q : Quals} {w : Option String} (h : (Slice.QualType.sliceV? es (.mk t q w)).isSome = true) :
    Slice.sliceQualsAt true q = true ∧ (Slice.CType.sliceV? es t).isSome = true := by
  simp only [Slice.QualType.sliceV?] at h
  split at h
  · exact ⟨qualsAt_true ‹_›, h⟩
  · cases h

theorem qslice_ctS {es : Array EnumInfo} {t : CType} {q : Quals} {w : Option String} (h : (Slice.QualType.slice? es (.mk t q w)).isSome = true) :
    (Slice.CType.slice? es t).isSome = true := by
  simp only [Slice.QualType.slice?] at h
  split at h
  · exact h
  · cases h

theorem sigQ_of_sig {es : Array EnumInfo} {q : QualType} (h : Typed.sigTyOk es q true = true) :
    Slice.sliceQualsAt true q.quals = true ∧ SigTy es q.ty := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Typed.sigTyOk] at h
  have := qslice_ct (t := t) (q := qs) (w := w) h
  exact ⟨this.1, .inr (.inl this.2)⟩

theorem sigTy_of_sig {es : Array EnumInfo} {q : QualType} (h : Typed.sigTyOk es q true = true) : SigTy es q.ty := (sigQ_of_sig h).2

/-- An element type of `Slice.QualType.elemV?` has the slice's
qualifiers at `true`, and its type is `SigTy`. -/
theorem sigTy_of_elem {es : Array EnumInfo} {t : CType} {q : Quals} {w : Option String}
    (h : (Slice.QualType.elemV? es (.mk t q w)).isSome = true) :
    Slice.sliceQualsAt true q = true ∧ SigTy es t := by
  cases t with
  | array e n =>
    cases n with
    | fixed n =>
      rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
      · rw [Slice.elemV_arr_comp] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          refine ⟨hc.1.1.1, .inr (.inr (.inr (.inr (.inl ?_))))⟩
          rw [Slice.elemV_arr_comp]
          simp [hc.1.1.2, hc.1.2, hc.2, sliceQualsAt_of sliceQuals_empty]
        · cases h
      rw [Slice.elemV_arr hnc] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        refine ⟨hc.1, .inr (.inr (.inr (.inr (.inl ?_))))⟩
        rw [Slice.elemV_arr hnc]
        rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨rfl, hc.2⟩)]
        exact h
      · cases h
    | _ => simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  | float k =>
    refine ⟨?_, .inr (.inr (.inr (.inr (.inr ⟨k, rfl⟩))))⟩
    cases k <;> simp only [Slice.QualType.elemV?] at h <;> split at h
    all_goals first
      | exact qualsAt_true (b := false) ‹_›
      | simp [Slice.CType.sliceV?] at h
  | _ =>
    simp only [Slice.QualType.elemV?] at h
    split at h
    · exact ⟨qualsAt_true ‹_›, .inr (.inl h)⟩
    · cases h

theorem sigTy_elem_of_array {es : Array EnumInfo} {e : QualType} {n : ArrayLen}
    (h : (Slice.QualType.elemV? es (.mk (.array e n) {} none)).isSome = true) :
    (∃ k, n = .fixed k) ∧ Slice.sliceQualsAt true e.quals = true ∧ SigTy es e.ty := by
  cases n with
  | fixed k =>
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · rw [Slice.elemV_arr_comp] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact ⟨⟨k, rfl⟩, sliceQualsAt_of hc.1.1.2, .inr (.inr (.inl ⟨c, rfl⟩))⟩
      · cases h
    rw [Slice.elemV_arr hnc] at h
    split at h
    · obtain ⟨et, eq, ew⟩ := e
      have := sigTy_of_elem (t := et) (q := eq) (w := ew) (by simpa using h)
      exact ⟨⟨k, rfl⟩, this⟩
    · cases h
  | _ => simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h

/-- A parameter type of the floats slice's signatures, at `vol := true`:
of `Typed.sigTyOk` or a floating type. -/
def ParTy (es : Array EnumInfo) (q : QualType) : Prop := (Typed.sigTyOk es q true || (Slice.QualType.flt? q).isSome) = true

theorem sigTy_of_par {es : Array EnumInfo} {q : QualType} (h : ParTy es q) : Slice.sliceQualsAt true q.quals = true ∧ SigTy es q.ty := by
  unfold ParTy at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact sigQ_of_sig h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hq, ht, -⟩ := flt_parts hk
    refine ⟨?_, by rw [ht]; exact .inr (.inr (.inr (.inr (.inr ⟨k, rfl⟩))))⟩
    first | exact qualsAt_true (b := false) hq | (rw [hq]; rfl)

theorem ParTy.fltTy {es : Array EnumInfo} {q : QualType} (h : ParTy es q) : FltTy q := by
  intro k ht
  unfold ParTy at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Typed.sigTyOk] at h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    exact absurd ht (not_float_of_sliceV hτ k)
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h
    have := (flt_parts hk').2.1
    rw [ht] at this; cases this; exact hk'

theorem sigTy_of_ret {es : Array EnumInfo} {q : QualType}
    (h : (Typed.sigTyOk es q true || (Slice.QualType.flt? q).isSome || isVoidTy q) = true) :
    Slice.sliceQualsAt true q.quals = true ∧ SigTy es q.ty := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact sigTy_of_par h
  · exact ⟨by rw [(void_quals h).1]; rfl, by rw [(void_quals h).2]; exact .inl rfl⟩

theorem plain_slice {q : Quals} (h : Slice.plainQuals q = true) : Slice.sliceQuals q = true := by
  rw [plain_iff.1 h]; rfl

/-- The parts of a function type of the slice: prototyped (variadic or
not, since fn-ptr F3d) or, since fn-ptr F3e, without a prototype listing
no parameters and not variadic; its result and its parameters at `vol
:= true` (`Slice.fnRet?`, `Lower.sliceParamsVG`). -/
theorem fnSig_parts {es : Array EnumInfo} {r : QualType} {ps : List QualType} {v p : Bool} (h : FnSig es (.mk r ps v p)) :
    (p || (ps.isEmpty && !v)) = true ∧ (Slice.fnRet? r (Slice.sigPart? r
        (Lower.sigSelG es r))).isSome = true ∧
      (Lower.sliceParamsVG es ps).isSome = true := by
  unfold FnSig at h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨-, hp, r', ps', h1, h2, -⟩ := Lower.ctype_sliceV_fn hτ
  exact ⟨hp, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem fnPtr_slice_quals {es : Array EnumInfo} {f : FunType} {q : Quals} {w : Option String} (hp : Slice.plainQuals q = true) :
    Slice.CType.sliceV? es (.pointer (.mk (.function f) q w)) =
      Slice.CType.sliceV? es (.pointer (.mk (.function f) {} none)) := by
  obtain ⟨r, ps, v, p⟩ := f
  rw [plain_iff.1 hp]
  simp only [Slice.CType.sliceV?, Slice.CType.slice?]

theorem sigX_some {es : Array EnumInfo} {q : QualType} {t : Ty}
    (h : (Lower.sigSelG es q) = some t) :
    (Slice.QualType.sliceV? es q).isSome = true := by
  unfold Lower.sigSelG at h
  split at h
  · rw [h]; rfl
  · rw [Lower.sliceV?_of_slice? h]; rfl

/-- A part of a function type of the slice (`Slice.sigPart?`), at `vol
:= true`: of `sliceV?`, or `float` or `double` with the slice's
qualifiers. -/
theorem sigPart_sig {es : Array EnumInfo} {q : QualType}
    (h : (Slice.sigPart? q (Lower.sigSelG es q)).isSome
      = true) :
    Slice.sliceQualsAt true q.quals = true ∧ SigTy es q.ty := by
  unfold Slice.sigPart? at h
  split at h
  · rename_i t ht
    exact sigQ_of_sig (by simp [Typed.sigTyOk, sigX_some ht])
  · obtain ⟨c, qs, w⟩ := q
    simp only [Option.isSome_map] at h
    cases c with
    | float k =>
      cases k <;> simp only [Slice.QualType.flt?] at h <;>
        first
          | (split at h
             · exact ⟨qualsAt_true (b := false) ‹_›, .inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))⟩
             · cases h)
          | cases h
    | _ => simp [Slice.QualType.flt?] at h

theorem ret_sig {es : Array EnumInfo} {r : QualType}
    (h : (Slice.fnRet? r (Slice.sigPart? r
        (Lower.sigSelG es r))).isSome = true) :
    Slice.sliceQualsAt true r.quals = true ∧ SigTy es r.ty := by
  obtain ⟨t, q, w⟩ := r
  unfold Slice.fnRet? at h
  split at h
  · rename_i q' _ heq
    simp only [QualType.mk.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    split at h
    · exact ⟨plain_at ‹_›, .inl rfl⟩
    · cases h
  · exact sigPart_sig h

theorem ptr_sig {es : Array EnumInfo} {a : QualType} (h : (Slice.CType.sliceV? es (.pointer a)).isSome = true) :
    Slice.sliceQualsAt true a.quals = true ∧ SigTy es a.ty := by
  obtain ⟨t, q, w⟩ := a
  cases t
  case composite c =>
    simp only [Slice.CType.sliceV?] at h
    split at h
    · exact ⟨‹_›, .inr (.inr (.inl ⟨c, rfl⟩))⟩
    · cases h
  case void =>
    simp only [Slice.CType.sliceV?] at h
    split at h
    · exact ⟨‹_›, .inl rfl⟩
    · cases h
  case function f =>
    have hp : Slice.plainQuals q = true := by
      obtain ⟨r, ps, v, p⟩ := f
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
      exact (Lower.ctype_sliceV_fn hτ).1
    exact ⟨plain_at hp, .inr (.inr (.inr (.inl ⟨f, rfl, by rw [FnSig, ← fnPtr_slice_quals hp]; exact h⟩)))⟩
  all_goals
    simp only [Slice.CType.sliceV?, Option.isSome_map] at h
    exact sigTy_of_elem h

/-- Two qualifiers of the slice at `true` (no alignment, no `may_alias`)
with the same C qualifiers are the same. -/
theorem quals_eq_of_cvr {a b : Quals} (ha : Slice.sliceQualsAt true a = true) (hb : Slice.sliceQualsAt true b = true)
    (h : a.cvr = b.cvr) : a = b := by
  obtain ⟨c, v, r, al, m⟩ := a
  obtain ⟨c', v', r', al', m'⟩ := b
  simp only [Slice.sliceQualsAt, Bool.true_or, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at ha hb
  simp only [Quals.cvr, Quals.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := h
  rw [ha.1, hb.1, ha.2, hb.2]

theorem sliceParams_cons {es : Array EnumInfo} {a : QualType} {as : List QualType}
    (h : (Lower.sliceParamsVG es (a :: as)).isSome = true) :
    SigTy es a.ty ∧ Slice.plainQuals a.quals = true ∧ (Lower.sliceParamsVG es as).isSome = true := by
  simp only [Lower.sliceParamsVG] at h
  split at h
  · rename_i t' ts hs hts
    split at h
    · rename_i hc
      have h1 : (Slice.sigPart? a
          (Lower.sigSelG es a)).isSome = true := by
        rw [hs]; rfl
      exact ⟨(sigPart_sig h1).2, hc, by rw [hts]; rfl⟩
    · cases h
  · cases h

theorem sigTy_ptr {es : Array EnumInfo} {q : QualType} (h : SigTy es (.pointer q)) : (Slice.CType.sliceV? es (.pointer q)).isSome = true := by
  rcases h with h | h | ⟨_, h⟩ | ⟨_, h, -⟩ | h | ⟨_, h⟩ <;> first | exact h | cases h |
    simpa [Slice.QualType.elemV?, Slice.volOkTy, Slice.sliceQualsAt] using h

theorem sigTy_arr {es : Array EnumInfo} {e : QualType} {n : ArrayLen} (h : SigTy es (.array e n)) :
    (Slice.QualType.elemV? es (.mk (.array e n) {} none)).isSome = true := by
  rcases h with h | h | ⟨_, h⟩ | ⟨_, h, -⟩ | h | ⟨_, h⟩ <;> first | exact h | cases h |
    simp [Slice.CType.sliceV?] at h

theorem sigTy_fn {es : Array EnumInfo} {f : FunType} (h : SigTy es (.function f)) : FnSig es f := by
  rcases h with h | h | ⟨_, h⟩ | ⟨_, h, hf⟩ | h | ⟨_, h⟩
  · cases h
  · simp [Slice.CType.sliceV?] at h
  · cases h
  · cases h; exact hf
  · simp [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
  · cases h


/-- A function type up to typedef names and the qualifiers of its
parameters, which compatibility does not compare (C17 6.7.6.3p15: each
parameter is taken as having the unqualified version of its type):
the return type, the parameters' unqualified types, the ellipsis and
whether it is prototyped. -/
def sigErase : FunType → QualType × List CType × Bool × Bool
  | .mk r ps v p => (r.erase, ps.map (·.ty.erase), v, p)

theorem eraseList_tys : ∀ {ps qs : List QualType}, QualType.eraseList ps = QualType.eraseList qs →
    ps.map (·.ty.erase) = qs.map (·.ty.erase)
  | [], [], _ => rfl
  | ⟨ta, qa, wa⟩ :: as, ⟨tb, qb, wb⟩ :: bs, h => by
    simp only [QualType.eraseList, QualType.erase, List.cons.injEq, QualType.mk.injEq] at h
    simp only [List.map_cons, QualType.ty, List.cons.injEq]
    exact ⟨h.1.1, eraseList_tys h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [QualType.eraseList] at h

theorem sigErase_of_erase {f g : FunType} (h : f.erase = g.erase) : sigErase f = sigErase g := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', qs, v', p'⟩ := g
  simp only [FunType.erase, FunType.mk.injEq] at h
  obtain ⟨hr, hp, rfl, rfl⟩ := h
  simp only [sigErase, hr, eraseList_tys hp]

mutual
/-- Types the same up to typedef names are compatible, as `C.tyCompat`
has it. -/
theorem tyCompat_of_erase : ∀ (a b : CType), a.erase = b.erase → C.tyCompat a b = true
  | .void, b, h => by rw [erase_eq_void h.symm]; rfl
  | .pointer qa, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.pointer.injEq] at h
    simp only [C.tyCompat]; exact qtCompat_of_erase qa _ h
  | .array qa n, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.array.injEq] at h
    obtain ⟨h, rfl⟩ := h
    simp only [C.tyCompat, Bool.and_eq_true]
    refine ⟨qtCompat_of_erase qa _ h, ?_⟩
    cases n <;> simp [C.arrayLenCompat]
  | .function f, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.function.injEq] at h
    simp only [C.tyCompat]; exact funCompat_of_fErase f _ h
  | .atomic a s x, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.atomic.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    simp only [C.tyCompat, Bool.and_eq_true, beq_self_eq_true, and_true]
    exact tyCompat_of_erase a _ h
  | .int _, b, h | .enum _, b, h | .float _, b, h | .complex _, b, h | .composite _, b, h
  | .nullptr, b, h => by cases b <;> simp_all [CType.erase, C.tyCompat]

theorem qtCompat_of_erase : ∀ (a b : QualType), a.erase = b.erase → C.qtCompat a b = true
  | .mk t q w, .mk t' q' w', h => by
    simp only [QualType.erase, QualType.mk.injEq, and_true] at h
    obtain ⟨h, rfl⟩ := h
    simp only [C.qtCompat, beq_self_eq_true, Bool.true_and]
    exact tyCompat_of_erase t t' h

theorem funCompat_of_fErase : ∀ (f g : FunType), f.erase = g.erase → C.funCompat f g = true
  | .mk r ps v p, .mk r' ps' v' p', h => by
    simp only [FunType.erase, FunType.mk.injEq] at h
    obtain ⟨hr, hps, rfl, rfl⟩ := h
    simp only [C.funCompat, qtCompat_of_erase r r' hr, Bool.true_and]
    cases p
    · simp
    · simp only [Bool.and_self, ite_true, beq_self_eq_true, Bool.true_and]
      exact paramsCompat_of_eraseList ps ps' hps

theorem paramsCompat_of_eraseList : ∀ (ps qs : List QualType),
    QualType.eraseList ps = QualType.eraseList qs → C.paramsCompat ps qs = true
  | [], [], _ => by simp [C.paramsCompat]
  | .mk ta qa wa :: as, .mk tb qb wb :: bs, h => by
    simp only [QualType.eraseList, QualType.erase, List.cons.injEq, QualType.mk.injEq] at h
    simp only [C.paramsCompat, Bool.and_eq_true]
    exact ⟨tyCompat_of_erase ta tb h.1.1, paramsCompat_of_eraseList as bs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [QualType.eraseList] at h
end

theorem paramsCompat_of_erase : ∀ {ps qs : List QualType},
    ps.map (·.ty.erase) = qs.map (·.ty.erase) → C.paramsCompat ps qs = true
  | [], [], _ => by simp [C.paramsCompat]
  | ⟨ta, qa, wa⟩ :: as, ⟨tb, qb, wb⟩ :: bs, h => by
    simp only [List.map_cons, QualType.ty, List.cons.injEq] at h
    simp only [C.paramsCompat, Bool.and_eq_true]
    exact ⟨tyCompat_of_erase ta tb h.1, paramsCompat_of_erase h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem promoChanges_erase : ∀ t : CType, C.promoChanges t.erase = C.promoChanges t
  | .atomic b _ _ => by simp only [CType.erase, C.promoChanges]; exact promoChanges_erase b
  | .pointer _ | .array _ _ | .function _ => rfl
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => rfl

mutual
/-- `C.tyCompat` does not see typedef names (`CType.erase`). -/
theorem tyCompat_erase : ∀ (a b : CType), C.tyCompat a.erase b.erase = C.tyCompat a b
  | .pointer qa, .pointer qb => by simp only [CType.erase, C.tyCompat]; exact qtCompat_erase qa qb
  | .array qa n, .array qb m => by simp only [CType.erase, C.tyCompat]; rw [qtCompat_erase qa qb]
  | .function f, .function g => by simp only [CType.erase, C.tyCompat]; exact funCompat_erase f g
  | .atomic a s x, .atomic b s' x' => by simp only [CType.erase, C.tyCompat]; rw [tyCompat_erase a b]
  | .pointer _, .void | .pointer _, .int _ | .pointer _, .enum _ | .pointer _, .float _
  | .pointer _, .complex _ | .pointer _, .array _ _ | .pointer _, .function _ | .pointer _, .composite _
  | .pointer _, .nullptr | .pointer _, .atomic _ _ _
  | .array _ _, .void | .array _ _, .int _ | .array _ _, .enum _ | .array _ _, .float _
  | .array _ _, .complex _ | .array _ _, .pointer _ | .array _ _, .function _ | .array _ _, .composite _
  | .array _ _, .nullptr | .array _ _, .atomic _ _ _
  | .function _, .void | .function _, .int _ | .function _, .enum _ | .function _, .float _
  | .function _, .complex _ | .function _, .pointer _ | .function _, .array _ _ | .function _, .composite _
  | .function _, .nullptr | .function _, .atomic _ _ _
  | .atomic _ _ _, .void | .atomic _ _ _, .int _ | .atomic _ _ _, .enum _ | .atomic _ _ _, .float _
  | .atomic _ _ _, .complex _ | .atomic _ _ _, .pointer _ | .atomic _ _ _, .array _ _
  | .atomic _ _ _, .function _ | .atomic _ _ _, .composite _ | .atomic _ _ _, .nullptr => rfl
  | .void, b | .int _, b | .enum _, b | .float _, b | .complex _, b | .composite _, b | .nullptr, b => by
    cases b <;> rfl

theorem qtCompat_erase : ∀ (a b : QualType), C.qtCompat a.erase b.erase = C.qtCompat a b
  | .mk t q _, .mk t' q' _ => by simp only [QualType.erase, C.qtCompat]; rw [tyCompat_erase t t']

theorem funCompat_erase : ∀ (f g : FunType), C.funCompat f.erase g.erase = C.funCompat f g
  | .mk r ps v p, .mk r' ps' v' p' => by
    have h1 := allPromo_erase ps
    have h2 := allPromo_erase ps'
    simp only [QualType.ty] at h1 h2
    simp only [FunType.erase, C.funCompat, QualType.ty]
    rw [qtCompat_erase r r', paramsCompat_erase ps ps', h1, h2]

theorem paramsCompat_erase : ∀ (ps qs : List QualType),
    C.paramsCompat (QualType.eraseList ps) (QualType.eraseList qs) = C.paramsCompat ps qs
  | [], [] => rfl
  | .mk ta _ _ :: as, .mk tb _ _ :: bs => by
    simp only [QualType.eraseList, QualType.erase, C.paramsCompat]
    rw [tyCompat_erase ta tb, paramsCompat_erase as bs]
  | [], q :: _ => by obtain ⟨⟩ := q; rfl
  | q :: _, [] => by obtain ⟨⟩ := q; rfl

theorem allPromo_erase : ∀ (ps : List QualType),
    (QualType.eraseList ps).all (fun q => !C.promoChanges q.ty) = ps.all (fun q => !C.promoChanges q.ty)
  | [] => rfl
  | .mk t _ _ :: qs => by
    have ih := allPromo_erase qs
    simp only [QualType.eraseList, QualType.erase, List.all_cons, QualType.ty] at ih ⊢
    rw [promoChanges_erase t, ih]
end

/-- A parameter type of the slice (an integer type of `intKindOk` or a
pointer, or since fn-ptr F3c `float` or `double`) that the default
argument promotions leave unchanged, as the judgement has it
(`SelfPromoting`, which excludes `float`), is one `C.promoChanges` leaves
unchanged: an integer type of a rank below `int`'s promotes to `int` or
`unsigned int`. -/
theorem noPromo_of_selfPromoting {T : Target} {P : Program} {t : CType}
    (ht : (Slice.CType.sliceV? P.enums t).isSome = true ∨ ∃ k, t = .float k)
    (h : SelfPromoting T P t) :
    C.promoChangesIn (C.enumKind P.enums) t = false := by
  rcases ht with ht | ⟨k, rfl⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 ht
    rcases Lower.ctype_sliceV hτ with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q, σ, rfl, -⟩
    · obtain ⟨-, h⟩ := h
      simp only [atomicBase, intKindOf] at h
      show C.promoChanges (.int k) = false
      cases k <;> first
        | rfl
        | (exfalso; revert h; unfold promoteKind; cases fitsAll T _ IntKind.int <;> simp [IntKind.rank])
    · have hk := Frontend.Slice.enumSliceKind?_enumKind hes
      obtain ⟨a, ha, hc⟩ := Frontend.Slice.enumKind_some hk
      obtain ⟨-, h⟩ := h
      simp only [atomicBase, intKindOf, ha, Option.map_some, hc] at h
      simp only [C.promoChangesIn, hk]
      cases k <;> first
        | rfl
        | (exfalso; revert h; unfold promoteKind; cases fitsAll T _ IntKind.int <;> simp [IntKind.rank])
    · rfl
  · cases k
    · exact absurd rfl h.1
    · rfl
    · rfl

/-- The parameters of a function type of the slice at `vol := true` are
of `sliceV?`, or since fn-ptr F3c `float` or `double` (`Slice.sigPart?`). -/
theorem sliceParams_mem {es : Array EnumInfo} : ∀ {ps : List QualType}, (Lower.sliceParamsVG es ps).isSome = true →
    ∀ q ∈ ps, (Slice.CType.sliceV? es q.ty).isSome = true ∨ ∃ k, q.ty = .float k
  | [], _ => fun _ h => nomatch h
  | a :: as, h => by
    have hc := h
    obtain ⟨t, qs, w⟩ := a
    simp only [Lower.sliceParamsVG] at hc
    split at hc
    · rename_i t' ts hs hts
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · show (Slice.CType.sliceV? es t).isSome = true ∨ ∃ k, t = .float k
        simp only [Slice.sigPart?] at hs
        rcases hsel : Lower.sigSelG es (QualType.mk t qs w) with _ | τ
        · right; rw [hsel] at hs; cases t <;> simp_all [Slice.QualType.flt?, QualType.ty]
        · exact .inl (qslice_ct (q := qs) (w := w) (sigX_some hsel)).2
      · split at hc
        · exact sliceParams_mem (by rw [hts]; rfl) q hq
        · cases hc
    · cases hc

/-- The enumerated type of a slice's signature has a compatible integer
type of the slice (`Slice.enumSliceKind?`). -/
theorem sigTy_enum {es : Array EnumInfo} {e : Nat} (h : SigTy es (.enum e)) :
    ∃ k, Slice.enumSliceKind? es e = some k := by
  rcases h with h | h | ⟨c, h⟩ | ⟨f, h, -⟩ | h | ⟨k, h⟩
  · cases h
  · simp only [Slice.CType.sliceV?] at h
    exact Option.isSome_iff_exists.1 (by simpa using h)
  · cases h
  · cases h
  · simp only [Slice.QualType.elemV?, Slice.CType.sliceV?] at h
    split at h
    · exact Option.isSome_iff_exists.1 (by simpa using h)
    · cases h
  · cases h

/-- An enumerated type and an integer type the judgement has compatible
(`Compatible.enumInt`) are compatible within the unit (`C.enumKind`). -/
theorem enumKind_of_sigTy {P : Program} {e : Nat} {k : IntKind} (g : SigTy P.enums (.enum e))
    (h : intKindOf P (.enum e) = some k) : C.enumKind P.enums e = some k := by
  obtain ⟨k', hk'⟩ := sigTy_enum g
  have hk := Frontend.Slice.enumSliceKind?_enumKind hk'
  obtain ⟨a, ha, rfl⟩ := Frontend.Slice.enumKind_some hk
  simp only [intKindOf, ha, Option.map_some, Option.some.injEq] at h
  rw [hk, h]

mutual
/-- Types the same up to typedef names are compatible within a unit, as
`C.tyCompatIn` has it with the unit's own enumerated types
(`C.EnumCmp.within`). -/
theorem tyCompatIn_of_erase (es : Array EnumInfo) : ∀ (a b : CType), a.erase = b.erase →
    C.tyCompatIn (· == ·) (C.EnumCmp.within es) a b = true
  | .void, b, h => by rw [erase_eq_void h.symm]; rfl
  | .pointer qa, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.pointer.injEq] at h
    simp only [C.tyCompatIn]; exact qtCompatIn_of_erase es qa _ h
  | .array qa n, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.array.injEq] at h
    obtain ⟨h, rfl⟩ := h
    simp only [C.tyCompatIn, Bool.and_eq_true]
    refine ⟨qtCompatIn_of_erase es qa _ h, ?_⟩
    cases n <;> simp [C.arrayLenCompat]
  | .function f, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.function.injEq] at h
    simp only [C.tyCompatIn]; exact funCompatIn_of_fErase es f _ h
  | .atomic a s x, b, h => by
    cases b <;> simp only [CType.erase, reduceCtorEq, CType.atomic.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    simp only [C.tyCompatIn, Bool.and_eq_true, beq_self_eq_true, Bool.true_or, and_true]
    exact tyCompatIn_of_erase es a _ h
  | .int _, b, h | .enum _, b, h | .float _, b, h | .complex _, b, h | .composite _, b, h
  | .nullptr, b, h => by cases b <;> simp_all [CType.erase, C.tyCompatIn, C.EnumCmp.within]

theorem qtCompatIn_of_erase (es : Array EnumInfo) : ∀ (a b : QualType), a.erase = b.erase →
    C.qtCompatIn (· == ·) (C.EnumCmp.within es) a b = true
  | .mk t q w, .mk t' q' w', h => by
    simp only [QualType.erase, QualType.mk.injEq, and_true] at h
    obtain ⟨h, rfl⟩ := h
    simp only [C.qtCompatIn, beq_self_eq_true, Bool.true_and]
    exact tyCompatIn_of_erase es t t' h

theorem funCompatIn_of_fErase (es : Array EnumInfo) : ∀ (f g : FunType), f.erase = g.erase →
    C.funCompatIn (· == ·) (C.EnumCmp.within es) f g = true
  | .mk r ps v p, .mk r' ps' v' p', h => by
    simp only [FunType.erase, FunType.mk.injEq] at h
    obtain ⟨hr, hps, rfl, rfl⟩ := h
    simp only [C.funCompatIn, qtCompatIn_of_erase es r r' hr, Bool.true_and]
    cases p
    · simp
    · simp only [Bool.and_self, ite_true, beq_self_eq_true, Bool.true_and]
      exact paramsCompatIn_of_eraseList es ps ps' hps

theorem paramsCompatIn_of_eraseList (es : Array EnumInfo) : ∀ (ps qs : List QualType),
    QualType.eraseList ps = QualType.eraseList qs → C.paramsCompatIn (· == ·) (C.EnumCmp.within es) ps qs = true
  | [], [], _ => by simp [C.paramsCompatIn]
  | .mk ta qa wa :: as, .mk tb qb wb :: bs, h => by
    simp only [QualType.eraseList, QualType.erase, List.cons.injEq, QualType.mk.injEq] at h
    simp only [C.paramsCompatIn, Bool.and_eq_true]
    exact ⟨tyCompatIn_of_erase es ta tb h.1.1, paramsCompatIn_of_eraseList es as bs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [QualType.eraseList] at h
end

/-- What the default argument promotions leave unchanged, they leave
unchanged with the unit's enumerated types too (`C.promoChangesIn`). -/
theorem promoChangesIn_of (K : Nat → Option IntKind) : ∀ t : CType, C.promoChanges t = false → C.promoChangesIn K t = false
  | .enum _, h => by simp [C.promoChanges] at h
  | .atomic b _ _, h => by
    simp only [C.promoChanges, C.promoChangesIn] at h ⊢; exact promoChangesIn_of K b h
  | .void, h | .int _, h | .float _, h | .complex _, h | .pointer _, h | .array _ _, h | .function _, h
  | .composite _, h | .nullptr, h => h

theorem quals_cvr_of_beq {q q' : Quals} (h : (q == q') = true) : q.cvr = q'.cvr := by
  cases q; cases q'
  change (_ && (_ && (_ && (_ && _)))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl, rfl, -, -⟩ := h
  rfl

mutual
/-- **Compatible types are compatible within a unit** (`C.tyCompatIn` with
the unit's own enumerated types, `C.EnumCmp.within`). -/
theorem tyCompat_within (es : Array EnumInfo) : ∀ (a b : CType), C.tyCompat a b = true →
    C.tyCompatIn (· == ·) (C.EnumCmp.within es) a b = true
  | .pointer qa, b, h => by
    cases b <;> simp only [C.tyCompat, Bool.false_eq_true] at h
    simp only [C.tyCompatIn]; exact qtCompat_within es qa _ h
  | .array qa n, b, h => by
    cases b <;> simp only [C.tyCompat, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [C.tyCompatIn, Bool.and_eq_true]; exact ⟨qtCompat_within es qa _ h.1, h.2⟩
  | .function f, b, h => by
    cases b <;> simp only [C.tyCompat, Bool.false_eq_true] at h
    simp only [C.tyCompatIn]; exact funCompat_within es f _ h
  | .atomic a s x, b, h => by
    cases b <;> simp only [C.tyCompat, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [C.tyCompatIn, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨tyCompat_within es a _ h.1, .inl h.2⟩
  | .void, b, h | .int _, b, h | .enum _, b, h | .float _, b, h | .complex _, b, h | .composite _, b, h
  | .nullptr, b, h => by cases b <;> simp_all [C.tyCompat, C.tyCompatIn, C.EnumCmp.within]

theorem qtCompat_within (es : Array EnumInfo) : ∀ (a b : QualType), C.qtCompat a b = true →
    C.qtCompatIn (· == ·) (C.EnumCmp.within es) a b = true
  | .mk t q _, .mk t' q' _, h => by
    simp only [C.qtCompat, C.qtCompatIn, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [quals_cvr_of_beq h.1]; exact beq_self_eq_true _, tyCompat_within es t t' h.2⟩

theorem funCompat_within (es : Array EnumInfo) : ∀ (f g : FunType), C.funCompat f g = true →
    C.funCompatIn (· == ·) (C.EnumCmp.within es) f g = true
  | .mk r ps v p, .mk r' ps' v' p', h => by
    simp only [C.funCompat, C.funCompatIn, Bool.and_eq_true] at h ⊢
    refine ⟨qtCompat_within es r r' h.1, ?_⟩
    have h2 := h.2
    cases p <;> cases p' <;> simp at h2 ⊢ <;> first
      | exact ⟨h2.1, fun q hq => promoChangesIn_of _ _ (h2.2 q hq)⟩
      | exact ⟨h2.1, paramsCompat_within es ps ps' h2.2⟩

theorem paramsCompat_within (es : Array EnumInfo) : ∀ (ps qs : List QualType), C.paramsCompat ps qs = true →
    C.paramsCompatIn (· == ·) (C.EnumCmp.within es) ps qs = true
  | [], [], _ => rfl
  | .mk ta _ _ :: as, .mk tb _ _ :: bs, h => by
    simp only [C.paramsCompat, C.paramsCompatIn, Bool.and_eq_true] at h ⊢
    exact ⟨tyCompat_within es ta tb h.1, paramsCompat_within es as bs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [C.paramsCompat] at h
end

theorem promoChangesIn_erase (K : Nat → Option IntKind) : ∀ t : CType, C.promoChangesIn K t.erase = C.promoChangesIn K t
  | .atomic b _ _ => by simp only [CType.erase, C.promoChangesIn]; exact promoChangesIn_erase K b
  | .pointer _ | .array _ _ | .function _ => rfl
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => rfl

theorem allPromoIn_erase (K : Nat → Option IntKind) : ∀ (ps : List QualType),
    (QualType.eraseList ps).all (fun q => !C.promoChangesIn K q.ty) = ps.all (fun q => !C.promoChangesIn K q.ty)
  | [] => rfl
  | .mk t _ _ :: qs => by
    have ih := allPromoIn_erase K qs
    simp only [QualType.eraseList, QualType.erase, List.all_cons, QualType.ty] at ih ⊢
    rw [promoChangesIn_erase K t, ih]

mutual
/-- `C.tyCompatIn` does not see typedef names (`CType.erase`). -/
theorem tyCompatIn_erase (R : Nat → Nat → Bool) (E : C.EnumCmp) :
    ∀ (a b : CType), C.tyCompatIn R E a.erase b.erase = C.tyCompatIn R E a b
  | .pointer qa, .pointer qb => by simp only [CType.erase, C.tyCompatIn]; exact qtCompatIn_erase R E qa qb
  | .array qa n, .array qb m => by simp only [CType.erase, C.tyCompatIn]; rw [qtCompatIn_erase R E qa qb]
  | .function f, .function g => by simp only [CType.erase, C.tyCompatIn]; exact funCompatIn_erase R E f g
  | .atomic a s x, .atomic b s' x' => by
    simp only [CType.erase, C.tyCompatIn]; rw [tyCompatIn_erase R E a b]; cases a <;> rfl
  | .pointer _, .void | .pointer _, .int _ | .pointer _, .enum _ | .pointer _, .float _
  | .pointer _, .complex _ | .pointer _, .array _ _ | .pointer _, .function _ | .pointer _, .composite _
  | .pointer _, .nullptr | .pointer _, .atomic _ _ _
  | .array _ _, .void | .array _ _, .int _ | .array _ _, .enum _ | .array _ _, .float _
  | .array _ _, .complex _ | .array _ _, .pointer _ | .array _ _, .function _ | .array _ _, .composite _
  | .array _ _, .nullptr | .array _ _, .atomic _ _ _
  | .function _, .void | .function _, .int _ | .function _, .enum _ | .function _, .float _
  | .function _, .complex _ | .function _, .pointer _ | .function _, .array _ _ | .function _, .composite _
  | .function _, .nullptr | .function _, .atomic _ _ _
  | .atomic _ _ _, .void | .atomic _ _ _, .int _ | .atomic _ _ _, .enum _ | .atomic _ _ _, .float _
  | .atomic _ _ _, .complex _ | .atomic _ _ _, .pointer _ | .atomic _ _ _, .array _ _
  | .atomic _ _ _, .function _ | .atomic _ _ _, .composite _ | .atomic _ _ _, .nullptr => rfl
  | .void, b | .int _, b | .enum _, b | .float _, b | .complex _, b | .composite _, b | .nullptr, b => by
    cases b <;> rfl

theorem qtCompatIn_erase (R : Nat → Nat → Bool) (E : C.EnumCmp) :
    ∀ (a b : QualType), C.qtCompatIn R E a.erase b.erase = C.qtCompatIn R E a b
  | .mk t q _, .mk t' q' _ => by simp only [QualType.erase, C.qtCompatIn]; rw [tyCompatIn_erase R E t t']

theorem funCompatIn_erase (R : Nat → Nat → Bool) (E : C.EnumCmp) :
    ∀ (f g : FunType), C.funCompatIn R E f.erase g.erase = C.funCompatIn R E f g
  | .mk r ps v p, .mk r' ps' v' p' => by
    have h1 := allPromoIn_erase E.left ps
    have h2 := allPromoIn_erase E.right ps'
    simp only [QualType.ty] at h1 h2
    simp only [FunType.erase, C.funCompatIn, QualType.ty]
    rw [qtCompatIn_erase R E r r', paramsCompatIn_erase R E ps ps', h1, h2]

theorem paramsCompatIn_erase (R : Nat → Nat → Bool) (E : C.EnumCmp) : ∀ (ps qs : List QualType),
    C.paramsCompatIn R E (QualType.eraseList ps) (QualType.eraseList qs) = C.paramsCompatIn R E ps qs
  | [], [] => rfl
  | .mk ta _ _ :: as, .mk tb _ _ :: bs => by
    simp only [QualType.eraseList, QualType.erase, C.paramsCompatIn]
    rw [tyCompatIn_erase R E ta tb, paramsCompatIn_erase R E as bs]
  | [], q :: _ => by obtain ⟨⟩ := q; rfl
  | q :: _, [] => by obtain ⟨⟩ := q; rfl
end

mutual
/-- **Compatible types of the slice's signatures are compatible as
`C.tyCompat` has it**, both ways: a pointer's pointee and a function
type's result and parameters are of the slice too, with the qualifiers
`Compatible` compares fixed (`Slice.sliceQuals`). Since fn-ptr F3e a
function type of the slice may have no prototype, and a type with one
and a type without are compatible when the prototype has no ellipsis and
no parameter the default argument promotions change (C17 6.7.6.3p15:
`funProtoOld`, `funOldProto`, which `C.funCompat` checks with
`C.promoChanges`); such types differ, so this is not equality up to
typedef names. -/
theorem compat_tyCompat {T : Target} {P : Program} (hP : NoLinked P) {a b : CType} (ga : SigTy P.enums a) (gb : SigTy P.enums b)
    (h : Compatible T P a b) : C.tyCompatIn (· == ·) (C.EnumCmp.within P.enums) a b = true ∧
      C.tyCompatIn (· == ·) (C.EnumCmp.within P.enums) b a = true :=
  match a, b, ga, gb, h with
  | _, _, _, _, .same h => ⟨tyCompatIn_of_erase _ _ _ h, tyCompatIn_of_erase _ _ _ h.symm⟩
  | .pointer ⟨ta, qa, wa⟩, .pointer ⟨tb, qb, wb⟩, ga, gb, .pointer hq hc => by
    obtain ⟨qa', sa⟩ := ptr_sig (sigTy_ptr ga)
    obtain ⟨qb', sb⟩ := ptr_sig (sigTy_ptr gb)
    have e := compat_tyCompat hP sa sb hc
    simp only [QualType.ty, QualType.quals] at e qa' qb' hq
    have hqq := quals_eq_of_cvr qa' qb' hq
    subst hqq
    simp only [C.tyCompatIn, C.qtCompatIn, beq_self_eq_true, Bool.true_and]
    exact e
  | .function (.mk ⟨tr, q1, w1⟩ ps _ true), .function (.mk ⟨tr', q2, w2⟩ qs _ true), ga, gb,
    .funProto hq hc hp => by
    obtain ⟨-, hr, hps⟩ := fnSig_parts (sigTy_fn ga)
    obtain ⟨-, hr', hqs⟩ := fnSig_parts (sigTy_fn gb)
    obtain ⟨qr, sr⟩ := ret_sig hr
    obtain ⟨qr', sr'⟩ := ret_sig hr'
    have e := compat_tyCompat hP sr sr' hc
    have ep := paramsCompat_tyCompat hP hps hqs hp
    have hqq := quals_eq_of_cvr qr qr' hq
    simp only [QualType.ty, QualType.quals] at e hqq
    subst hqq
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, beq_self_eq_true, Bool.true_and, Bool.and_self, ↓reduceIte,
      e.1, e.2, ep.1, ep.2, and_self]
  | .function (.mk ⟨tr, q1, w1⟩ ps _ false), .function (.mk ⟨tr', q2, w2⟩ qs _ false), ga, gb,
    .funOld hq hc => by
    obtain ⟨-, hr, -⟩ := fnSig_parts (sigTy_fn ga)
    obtain ⟨-, hr', -⟩ := fnSig_parts (sigTy_fn gb)
    obtain ⟨qr, sr⟩ := ret_sig hr
    obtain ⟨qr', sr'⟩ := ret_sig hr'
    have e := compat_tyCompat hP sr sr' hc
    have hqq := quals_eq_of_cvr qr qr' hq
    simp only [QualType.ty, QualType.quals] at e hqq
    subst hqq
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, beq_self_eq_true, Bool.true_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    exact e
  | .function (.mk ⟨tr, q1, w1⟩ ps false true), .function (.mk ⟨tr', q2, w2⟩ qs v' false), ga, gb,
    .funProtoOld hq hc hs => by
    obtain ⟨-, hr, hps⟩ := fnSig_parts (sigTy_fn ga)
    obtain ⟨-, hr', -⟩ := fnSig_parts (sigTy_fn gb)
    obtain ⟨qr, sr⟩ := ret_sig hr
    obtain ⟨qr', sr'⟩ := ret_sig hr'
    have e := compat_tyCompat hP sr sr' hc
    have hqq := quals_eq_of_cvr qr qr' hq
    simp only [QualType.ty, QualType.quals] at e hqq
    subst hqq
    have hallL : ps.all (fun q => !C.promoChangesIn (C.EnumCmp.within P.enums).left q.ty) = true :=
      List.all_eq_true.2 fun q hq' => by
        simp only [Bool.not_eq_true']; exact noPromo_of_selfPromoting (sliceParams_mem hps q hq') (hs q hq')
    have hallR : ps.all (fun q => !C.promoChangesIn (C.EnumCmp.within P.enums).right q.ty) = true := hallL
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, beq_self_eq_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.not_false, hallL, hallR]
    exact e
  | .function (.mk ⟨tr, q1, w1⟩ ps v false), .function (.mk ⟨tr', q2, w2⟩ qs false true), ga, gb,
    .funOldProto hq hc hs => by
    obtain ⟨-, hr, -⟩ := fnSig_parts (sigTy_fn ga)
    obtain ⟨-, hr', hqs⟩ := fnSig_parts (sigTy_fn gb)
    obtain ⟨qr, sr⟩ := ret_sig hr
    obtain ⟨qr', sr'⟩ := ret_sig hr'
    have e := compat_tyCompat hP sr sr' hc
    have hqq := quals_eq_of_cvr qr qr' hq
    simp only [QualType.ty, QualType.quals] at e hqq
    subst hqq
    have hallL : qs.all (fun q => !C.promoChangesIn (C.EnumCmp.within P.enums).left q.ty) = true :=
      List.all_eq_true.2 fun q hq' => by
        simp only [Bool.not_eq_true']; exact noPromo_of_selfPromoting (sliceParams_mem hqs q hq') (hs q hq')
    have hallR : qs.all (fun q => !C.promoChangesIn (C.EnumCmp.within P.enums).right q.ty) = true := hallL
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, beq_self_eq_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.not_false, hallL, hallR]
    exact e
  | .array ⟨ta, qa, wa⟩ n, .array ⟨tb, qb, wb⟩ m, ga, gb, .array hq hc hn => by
    obtain ⟨⟨k, rfl⟩, qa', sa⟩ := sigTy_elem_of_array (sigTy_arr ga)
    obtain ⟨⟨k', rfl⟩, qb', sb⟩ := sigTy_elem_of_array (sigTy_arr gb)
    have e := compat_tyCompat hP sa sb hc
    simp only [QualType.ty, QualType.quals] at e qa' qb' hq
    have hqq := quals_eq_of_cvr qa' qb' hq
    have hkk : k = k' := by
      rcases hn with h | h | h | h | h <;> simp_all [ArrayLen.nonConst]
    subst hqq hkk
    simp only [C.tyCompatIn, C.qtCompatIn, C.arrayLenCompat, beq_self_eq_true, Bool.true_and, Bool.and_true]
    exact e
  | _, _, _, gb, .intEnum hk => by
    simp [C.tyCompatIn, C.EnumCmp.within, enumKind_of_sigTy gb hk]
  | _, _, _, _, .linkedTag h' => absurd h' (by simp [hP _ _])
  | _, _, ga, _, .enumInt hk => by
    simp [C.tyCompatIn, C.EnumCmp.within, enumKind_of_sigTy ga hk]
  | _, _, ga, _, .atomic _ | _, _, ga, _, .atomicLinkedTag _ => by
    simp [SigTy, Slice.CType.sliceV?, Slice.QualType.elemV?] at ga
  termination_by structural h

/-- `compat_tyCompat` for the parameters of two function types of the slice. -/
theorem paramsCompat_tyCompat {T : Target} {P : Program} (hP : NoLinked P) {ps qs : List QualType}
    (hp : (Lower.sliceParamsVG P.enums ps).isSome = true) (hq : (Lower.sliceParamsVG P.enums qs).isSome = true)
    (h : ParamsCompatible T P ps qs) : C.paramsCompatIn (· == ·) (C.EnumCmp.within P.enums) ps qs = true ∧
      C.paramsCompatIn (· == ·) (C.EnumCmp.within P.enums) qs ps = true :=
  match ps, qs, hp, hq, h with
  | _, _, _, _, .nil => ⟨rfl, rfl⟩
  | ⟨ta, qa, wa⟩ :: as, ⟨tb, qb, wb⟩ :: bs, hp, hq, .cons hc hr => by
    obtain ⟨sa, -, has⟩ := sliceParams_cons hp
    obtain ⟨sb, -, hbs⟩ := sliceParams_cons hq
    have e := compat_tyCompat hP sa sb hc
    have er := paramsCompat_tyCompat hP has hbs hr
    simp only [QualType.ty] at e
    simp only [C.paramsCompatIn, Bool.and_eq_true]
    exact ⟨⟨e.1, er.1⟩, ⟨e.2, er.2⟩⟩
  termination_by structural h
end

/-- `compat_tyCompat` for the parameters of two prototyped function
types of the slice's signatures (`ParTy`: floating ones included). -/
theorem params_tyCompat {T : Target} {P : Program} (hP : NoLinked P) : ∀ {ps qs : List QualType},
    (∀ q ∈ ps, ParTy P.enums q) → (∀ q ∈ qs, ParTy P.enums q) →
    ParamsCompatible T P ps qs → C.paramsCompatIn (· == ·) (C.EnumCmp.within P.enums) qs ps = true
  | [], [], _, _, .nil => rfl
  | ⟨ta, qa, wa⟩ :: as, ⟨tb, qb, wb⟩ :: bs, ha, hb, .cons hc hr => by
    have sa := ha ⟨ta, qa, wa⟩ (by simp)
    have sb := hb ⟨tb, qb, wb⟩ (by simp)
    have e := compat_tyCompat hP (sigTy_of_par sa).2 (sigTy_of_par sb).2 hc
    have er := params_tyCompat hP (fun q h => ha q (by simp [h])) (fun q h => hb q (by simp [h])) hr
    simp only [QualType.ty] at e
    simp only [C.paramsCompatIn, Bool.and_eq_true]
    exact ⟨e.2, er⟩

/-- **Two compatible prototyped function types of the slice's
signatures** are compatible as `C.funCompat` has it (the right one with
the left one, as a call's callee check asks). -/
theorem fun_tyCompat {T : Target} {P : Program} (hP : NoLinked P) {f g : FunType} (hf : Typed.sliceSig P.enums f true true = true)
    (hg : Typed.sliceSig P.enums g true true = true) (hfp : f.prototyped = true) (hgp : g.prototyped = true)
    (h : Compatible T P (.function f) (.function g)) :
    C.funCompatIn (· == ·) (C.EnumCmp.within P.enums) g f = true := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', qs, v', p'⟩ := g
  simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hf hg
  simp only [FunType.prototyped] at hfp hgp
  subst hfp hgp
  cases h with
  | same h =>
    have := tyCompatIn_of_erase P.enums _ _ h.symm
    simpa [C.tyCompatIn] using this
  | funProto hq hc hp =>
    obtain ⟨qr, sr⟩ := sigTy_of_ret (q := r) hf.2
    obtain ⟨qr', sr'⟩ := sigTy_of_ret (q := r') hg.2
    have e := compat_tyCompat hP sr sr' hc
    have ep := params_tyCompat hP hf.1 hg.1 hp
    have hqq := quals_eq_of_cvr qr qr' hq
    obtain ⟨tr, q1, w1⟩ := r
    obtain ⟨tr', q2, w2⟩ := r'
    simp only [QualType.ty, QualType.quals] at e hqq
    subst hqq
    simp only [FunType.params] at ep
    simp only [C.funCompatIn, C.qtCompatIn, beq_self_eq_true, Bool.true_and, Bool.and_self, ↓reduceIte, e.2, ep]

/-- **A prototyped function type of the slice's signatures** is
compatible, as `C.funCompat` has it, with every type it is up to typedef
names and its parameters' qualifiers. -/
theorem funCompat_of_erase {es : Array EnumInfo} {f g : FunType} (hf : Typed.sliceSig es f true true = true) (hp : f.prototyped = true)
    (h : sigErase f = sigErase g) : C.funCompat f g = true := by
  obtain ⟨⟨tr, qr, wr⟩, ps, v, p⟩ := f
  obtain ⟨⟨tr', qr', wr'⟩, ps', v', p'⟩ := g
  simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hf
  simp only [sigErase, QualType.erase, Prod.mk.injEq, QualType.mk.injEq, and_true] at h
  obtain ⟨⟨htr, hqr⟩, hps, hv, hpp⟩ := h
  subst hv hpp hqr
  obtain rfl : p = true := hp
  have h1 := tyCompat_of_erase tr tr' htr
  have h2 := paramsCompat_of_erase hps
  simp only [C.funCompat, C.qtCompat, h1, Bool.and_self, ite_true, beq_self_eq_true, Bool.true_and]
  exact h2

/-! ### Calls -/

/-- A type compatible with a structure or union is one. -/
theorem compatible_comp {T : Target} {P : Program} {a b : CType} (h : Compatible T P a b) {c : Nat}
    (hb : b = .composite c) : ∃ c', a = .composite c' := by
  cases h with
  | same h => subst hb; exact ⟨c, erase_eq_comp (by simpa [CType.erase] using h)⟩
  | linkedTag _ => exact ⟨_, rfl⟩
  | _ => cases hb

/-- A function type compatible with one whose result is no structure or
union has no such result either. -/
theorem compatible_fun_ret {T : Target} {P : Program} {f g : FunType} (h : Compatible T P (.function f) (.function g))
    (hf : ∀ c, f.ret.ty ≠ .composite c) : ∀ c, g.ret.ty ≠ .composite c := by
  intro c hc
  cases h with
  | same h =>
    obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
    obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
    simp only [QualType.ty] at hc hf; subst hc
    simp only [CType.erase, FunType.erase, QualType.erase, CType.function.injEq, FunType.mk.injEq,
      QualType.mk.injEq] at h
    exact hf _ (erase_eq_comp h.1.1)
  | funProto _ hr _ | funOld _ hr | funProtoOld _ hr _ | funOldProto _ hr _ =>
    obtain ⟨c', hc'⟩ := compatible_comp hr hc
    exact hf c' hc'

/-- Function types equal up to typedef names agree in having a structure
or union result. -/
theorem ret_notComp_of_erase {f g : FunType} (h : f.erase = g.erase) (hg : ∀ c, g.ret.ty ≠ .composite c) :
    ∀ c, f.ret.ty ≠ .composite c := by
  intro c hc
  obtain ⟨⟨t, q, w⟩, ps, v, p⟩ := f
  obtain ⟨⟨t', q', w'⟩, ps', v', p'⟩ := g
  simp only [QualType.ty] at hc hg; subst hc
  simp only [FunType.erase, QualType.erase, CType.erase, FunType.mk.injEq, QualType.mk.injEq] at h
  exact hg _ (erase_eq_comp h.1.1.symm)

theorem ite_not_ok {b : Bool} {id : String} {loc : SrcPos} {msg : String}
    (h : (if b = true then Slice.reject id loc msg else Slice.ok).rejections.isEmpty = true) : b = false := by
  cases b
  · rfl
  · simp [reject_ne] at h

theorem funType_parts {es : Array EnumInfo} {loc : SrcPos} {name : String} {f : FunType}
    (h : (Slice.checkFunType es loc name f true).rejections.isEmpty = true) : Typed.sliceSig es f true true = true :=
  checkFunType_sliceSig h

theorem funType_of_checkFunction {es : Array LeanCFrontend.Ast.EnumInfo} {f : FunctionDecl} {mr : Bool}
    (h : (Slice.checkFunction es f true mr).rejections.isEmpty = true) :
    (Slice.checkFunType es f.loc f.name f.type true mr).rejections.isEmpty = true := by
  unfold Slice.checkFunction at h
  simp only [rej_append, isEmpty_append] at h
  exact h.1.1.1.1.1.1

/-- **A checked variadic definition has a prototype** (`Slice.checkFunction`:
a function declarator with an identifier list has no ellipsis, C17 6.7.6p1). -/
theorem variadicProto_of_checkFunction {es : Array LeanCFrontend.Ast.EnumInfo} {f : FunctionDecl} {b : FunctionBody} {mr : Bool}
    (hb : f.body = some b) (h : (Slice.checkFunction es f true mr).rejections.isEmpty = true) :
    (f.type.prototyped || !f.type.variadic) = true := by
  unfold Slice.checkFunction at h
  simp only [hb, rej_append, isEmpty_append] at h
  cases hv : f.type.variadic <;> cases hp : f.type.prototyped <;> simp_all [reject_ne]

/-- **A trailing argument's type `Slice.checkVaArgTy` admits** at
`floats`: one of `Typed.sigTyOk` at `vol := true`, or a floating type. -/
theorem checkVaArgTy_sig {es : Array EnumInfo} {loc : SrcPos} {name : String} {q : QualType}
    (h : (Slice.checkVaArgTy es loc name q true).rejections.isEmpty = true) :
    Typed.sigTyOk es q true = true ∨ (Slice.QualType.flt? q).isSome = true := by
  cases hs : Slice.QualType.sliceP? es q with
  | some _ => exact .inl (by simp [Typed.sigTyOk, Lower.sliceV_of_sliceP hs])
  | none =>
    right
    rcases hf : Slice.QualType.flt? q with _ | k
    · simp [Slice.checkVaArgTy, hs, hf, reject_ne] at h
    · rfl

/-- **The trailing arguments of a checked variadic call** (`Slice.checkVaArgs`):
at most `Slice.maxCallArgs` arguments of class INTEGER and
`Slice.maxSseArgs` of class SSE, the trailing ones of slice types or
floating (`Slice.QualType.flt?`; `Slice.checkVaArgTy` admits `double`
only, but `Typed.argList` needs no more than this). -/
theorem checkVaArgs_parts {es : Array EnumInfo} {loc : SrcPos} {name callee : String} {fty : FunType} {args : Array Expr}
    (h : (Slice.checkVaArgs es loc name fty args true callee).rejections.isEmpty = true) (hv : fty.variadic = true) :
    (Slice.intCount (Slice.callType fty args).params ≤ Slice.maxCallArgs ∧
      Slice.sseCount (Slice.callType fty args).params ≤ Slice.maxSseArgs) ∧
      ∀ a ∈ args.toList.drop fty.params.length,
        (Typed.sigTyOk es a.ty true = true ∨ (Slice.QualType.flt? a.ty).isSome = true) ∧
          Slice.CType.enumVal a.ty.ty = false := by
  unfold Slice.checkVaArgs at h
  rw [if_pos hv] at h
  simp only [rej_append, isEmpty_append] at h
  obtain ⟨⟨h1, h1'⟩, h2⟩ := h
  refine ⟨⟨?_, ?_⟩, fun a ha => ?_⟩
  · split at h1
    · assumption
    · simp [reject_ne] at h1
  · split at h1'
    · assumption
    · simp [reject_ne] at h1'
  · have := (Lower.SliceCheck.foldl_empty _ (fun a => (if Slice.CType.enumVal a.ty.ty then
        Slice.enumVaReject es loc s!"a variadic argument of '{name}'" a.ty
        else if Slice.CType.fnPtrHeld a.ty.ty then
        Slice.checkTy es loc s!"a variadic argument of '{name}'" a.ty else Slice.checkVaArgTy es loc name a.ty true).rejections)
      (fun acc a => rfl) _ _ h2).2 a ha
    have hne : Slice.CType.enumVal a.ty.ty = false := by
      cases hh : Slice.CType.enumVal a.ty.ty
      · rfl
      · simp [hh, Slice.enumVaReject, reject_ne] at this
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at this
    refine ⟨?_, hne⟩
    cases hp : Slice.CType.fnPtrHeld a.ty.ty
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at this
      exact checkVaArgTy_sig this
    · simp only [hp, ↓reduceIte] at this
      exact .inl (checkTy_sig this)

/-- The arguments of a call without a prototype hold no pointer to a
function (`Slice.checkUnprotoArgs`). -/
theorem unprotoArgs_noFn {es : Array EnumInfo} {loc : SrcPos} {name : String} {fty : FunType} {args : Array Expr}
    (h : (Slice.checkUnprotoArgs es loc name fty args).rejections.isEmpty = true) (hp : ¬ fty.prototyped = true) :
    ∀ a ∈ args.toList, Slice.CType.fnPtrHeld a.ty.ty = false := by
  unfold Slice.checkUnprotoArgs at h
  rw [if_neg hp] at h
  intro a ha
  have := (Lower.SliceCheck.foldl_empty _ (fun a => (if Slice.CType.enumVal a.ty.ty then
      Slice.enumVaReject es loc s!"an argument of '{name}', called without a prototype," a.ty
      else if Slice.CType.fnPtrHeld a.ty.ty then
      Slice.checkSigTy es loc s!"an argument of '{name}', called without a prototype," a.ty else Slice.ok).rejections)
    (fun acc a => rfl) _ _ h).2 a ha
  cases hf : Slice.CType.fnPtrHeld a.ty.ty
  · rfl
  · cases he : Slice.CType.enumVal a.ty.ty
    · simp only [hf, he, Bool.false_eq_true, ↓reduceIte, Slice.checkSigTy] at this
      simp [reject_ne] at this
    · simp [he, Slice.enumVaReject, reject_ne] at this

/-- The arguments of a call without a prototype are of no enumerated type
(`Slice.checkUnprotoArgs`, `Slice.enumVaReject`). -/
theorem unprotoArgs_noEnum {es : Array EnumInfo} {loc : SrcPos} {name : String} {fty : FunType} {args : Array Expr}
    (h : (Slice.checkUnprotoArgs es loc name fty args).rejections.isEmpty = true) (hp : ¬ fty.prototyped = true) :
    ∀ a ∈ args.toList, Slice.CType.enumVal a.ty.ty = false := by
  unfold Slice.checkUnprotoArgs at h
  rw [if_neg hp] at h
  intro a ha
  cases he : Slice.CType.enumVal a.ty.ty
  · rfl
  have := (Lower.SliceCheck.foldl_empty _ (fun a => (if Slice.CType.enumVal a.ty.ty then
      Slice.enumVaReject es loc s!"an argument of '{name}', called without a prototype," a.ty
      else if Slice.CType.fnPtrHeld a.ty.ty then
      Slice.checkSigTy es loc s!"an argument of '{name}', called without a prototype," a.ty else Slice.ok).rejections)
    (fun acc a => rfl) _ _ h).2 a ha
  simp [he, Slice.enumVaReject, reject_ne] at this

/-- The parameters of the type a call passes its arguments as
(`Slice.callType`): the named ones, then the trailing arguments' types,
given that a call through a type that is not variadic has exactly its
parameters' count of arguments (the premise `h`; a call through a type
without a prototype, whose list is empty, meets it only with no
arguments, `callType` then adding the arguments' types). -/
theorem callType_params_eq {fty : FunType} {args : Array Expr}
    (h : fty.variadic = false → args.size = fty.params.length) :
    (Slice.callType fty args).params = fty.params ++ (args.toList.drop fty.params.length).map (·.ty) := by
  unfold Slice.callType
  split
  · rfl
  · rename_i hv
    have hs := h (by simp at hv; exact hv.1)
    simp [← hs]

theorem callType_variadic (fty : FunType) (args : Array Expr) : (Slice.callType fty args).variadic = false := by
  unfold Slice.callType
  split
  · rfl
  · rename_i hv; simp at hv; exact hv.1

theorem mem_zip_take {α β : Type} : ∀ (l : List α) (ps : List β) (n : Nat) (ap : α × β),
    ap ∈ (l.take n).zip ps → ap ∈ l.zip ps
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, h => by simp at h
  | a :: l, p :: ps, n + 1, ap, h => by
    simp only [List.take_succ_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    exact h.imp_right (mem_zip_take l ps n ap)

/-- The trailing arguments, typed at their own types (`Typed.argList`). -/
theorem argList_self {X : Typed.Ctx} : ∀ es : List Expr,
    (∀ e ∈ es, Typed.expr X e true false true = true) → (∀ e ∈ es, ParTy X.P.enums e.ty) →
    Typed.argList X es (es.map (·.ty)) true false true = true
  | [], _, _ => by simp [Typed.argList]
  | e :: es, he, hs => by
    have hp := hs e (by simp)
    unfold ParTy Typed.sigTyOk at hp
    simp only [List.map_cons, Typed.argList, Typed.sameVal, Bool.and_eq_true, beq_self_eq_true, and_true]
    have hp' : ((Slice.QualType.sliceV? X.P.enums e.ty).isSome || (Slice.QualType.flt? e.ty).isSome) = true := by
      simpa only [Bool.or_eq_true] using hp
    exact ⟨⟨he e (by simp), hp'⟩,
      argList_self es (fun e h => he e (by simp [h])) (fun e h => hs e (by simp [h]))⟩

theorem argList_append {X : Typed.Ctx} : ∀ (es₁ : List Expr) (qs₁ : List QualType) {es₂ : List Expr}
    {qs₂ : List QualType}, Typed.argList X es₁ qs₁ true false true = true → Typed.argList X es₂ qs₂ true false true = true →
    Typed.argList X (es₁ ++ es₂) (qs₁ ++ qs₂) true false true = true
  | [], [], _, _, _, h => h
  | e :: es, q :: qs, _, _, h₁, h₂ => by
    simp only [List.cons_append, Typed.argList, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, argList_append es qs h₁.2 h₂⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [Typed.argList] at h

theorem find_symbol_eq {l : List FunctionDecl} (hnd : (l.map (·.symbol)).Nodup) {f : FunctionDecl} (hf : f ∈ l) :
    l.find? (·.symbol == f.symbol) = some f := by
  induction l with
  | nil => cases hf
  | cons d l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    by_cases hd : d.symbol = f.symbol
    · have : (d.symbol == f.symbol) = true := beq_iff_eq.2 hd
      rw [this]
      rcases List.mem_cons.1 hf with rfl | hf'
      · rfl
      · exact absurd (List.mem_map.2 ⟨f, hf', hd.symm⟩) hnd.1
    · have : (d.symbol == f.symbol) = false := by simpa using hd
      rw [this]
      rcases List.mem_cons.1 hf with rfl | hf'
      · exact absurd rfl hd
      · exact ih hnd.2 hf'

theorem isVoidTy_eq_of_erase {es : Array EnumInfo} {a b : QualType} (ha : ValTy es a) (hb : ValTy es b) (h : a.ty.erase = b.ty.erase) :
    isVoidTy a = isVoidTy b := by
  by_cases hva : a.ty = .void
  · have hvb : b.ty = .void := erase_eq_void (by rw [← h, hva]; rfl)
    rw [ha.void hva, hb.void hvb]
  · have hvb : b.ty ≠ .void := fun hvb => hva (erase_eq_void (by rw [h, hvb]; rfl))
    have e : ∀ q : QualType, q.ty ≠ .void → isVoidTy q = false := by
      rintro ⟨t, q, w⟩ hq
      cases t <;> first | rfl | exact absurd rfl hq
    rw [e a hva, e b hvb]

theorem nonAtomic_sig {es : Array EnumInfo} {t : CType} (h : SigTy es t) : t.nonAtomic = t := by
  cases t <;> first | rfl | simp [SigTy, Slice.CType.sliceV?, Slice.QualType.elemV?] at h

theorem nonAtomic_of_slice {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) : q.ty.nonAtomic = q.ty := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w⟩ := q
  have h' := (qslice_ct (t := t) (q := qs) (w := w) (by rw [Lower.sliceV?_of_slice? hτ]; rfl)).2
  cases t <;> first | rfl | simp [Slice.CType.sliceV?] at h'

theorem nonAtomic_val {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : q.ty.nonAtomic = q.ty := by
  rcases h with h | h | h
  · rw [(void_quals h).2]; rfl
  · exact nonAtomic_of_slice h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h; rw [(flt_parts hk).2.1]; rfl

theorem nonAtomic_valV {es : Array EnumInfo} {q : QualType} (h : ValTyV es true q) : q.ty.nonAtomic = q.ty := by
  rcases h with h | ⟨-, h⟩
  · exact nonAtomic_val h
  · obtain ⟨p, hp⟩ := h.ptr; rw [hp]; rfl

theorem eraseList_slice {es : Array EnumInfo} : ∀ {ps qs : List QualType}, QualType.eraseList ps = QualType.eraseList qs →
    ps.map (Slice.QualType.slice? es) = qs.map (Slice.QualType.slice? es)
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [QualType.eraseList, List.cons.injEq] at h
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by rw [← qual_slice_erase a, h.1, qual_slice_erase], eraseList_slice h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [QualType.eraseList] at h

theorem isVoidTy_erase (q : QualType) : isVoidTy q.erase = isVoidTy q := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> rfl

theorem sigTyOk_erase {es : Array EnumInfo} (q : QualType) : Typed.sigTyOk es q.erase true = Typed.sigTyOk es q true := by
  simp only [Typed.sigTyOk, qual_sliceV_erase]

theorem eraseList_sig {es : Array EnumInfo} : ∀ {ps qs : List QualType}, QualType.eraseList ps = QualType.eraseList qs →
    ps.map (Typed.sigTyOk es · true) = qs.map (Typed.sigTyOk es · true)
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [QualType.eraseList, List.cons.injEq] at h
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by rw [← sigTyOk_erase a, h.1, sigTyOk_erase], eraseList_sig h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [QualType.eraseList] at h

theorem qual_flt_erase (q : QualType) : Slice.QualType.flt? q.erase = Slice.QualType.flt? q := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> try rfl
  rename_i k; cases k <;> rfl

theorem eraseList_par {es : Array EnumInfo} : ∀ {ps qs : List QualType}, QualType.eraseList ps = QualType.eraseList qs →
    ∀ q ∈ ps, ∃ q' ∈ qs, Typed.sigTyOk es q true = Typed.sigTyOk es q' true ∧
      Slice.QualType.flt? q = Slice.QualType.flt? q'
  | [], [], _, _, h => by cases h
  | a :: as, b :: bs, h, q, hq => by
    simp only [QualType.eraseList, List.cons.injEq] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨b, by simp, by rw [← sigTyOk_erase q, h.1, sigTyOk_erase],
        by rw [← qual_flt_erase q, h.1, qual_flt_erase]⟩
    · obtain ⟨q', hq', e⟩ := eraseList_par h.2 q hq
      exact ⟨q', by simp [hq'], e⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [QualType.eraseList] at h

theorem sliceSig_of_erase {es : Array EnumInfo} {f g : FunType} (h : f.erase = g.erase) (hg : Typed.sliceSig es g true true = true) :
    Typed.sliceSig es f true true = true := by
  obtain ⟨r, ps, v, p⟩ := f
  obtain ⟨r', ps', v', p'⟩ := g
  simp only [FunType.erase, FunType.mk.injEq] at h
  have hr : Typed.sigTyOk es r true = Typed.sigTyOk es r' true := by
    rw [← sigTyOk_erase r, h.1, sigTyOk_erase]
  have hrf : Slice.QualType.flt? r = Slice.QualType.flt? r' := by
    rw [← qual_flt_erase r, h.1, qual_flt_erase]
  have hv : isVoidTy r = isVoidTy r' := by rw [← isVoidTy_erase r, h.1, isVoidTy_erase]
  simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hg ⊢
  refine ⟨fun q hq => ?_, ?_⟩
  rotate_left
  · show (Typed.sigTyOk es r true || (Slice.QualType.flt? r).isSome || isVoidTy r) = true
    rw [hr, hrf, hv]; exact hg.2
  obtain ⟨q', hq', h1, h2⟩ := eraseList_par h.2.1 q hq
  rw [h1, h2]; exact hg.1 q' hq'

theorem checkExprList_mem {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ {xs : List Expr}, (Slice.checkExprList es xs true).rejections.isEmpty = true →
    ∀ e ∈ xs, (checkExpr es e false true).rejections.isEmpty = true
  | [], _, _, h => by cases h
  | a :: as, h, e, he => by
    simp only [Slice.checkExprList, rej_append, isEmpty_append] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact checkExprList_mem h.2 e he

theorem compExprList_mem {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {fs : Array FunctionDecl} : ∀ {xs : List Expr},
    (Slice.compExprList cs es fs xs).rejections.isEmpty = true → ∀ e ∈ xs, (compExpr cs es fs e).rejections.isEmpty = true
  | [], _, _, h => by cases h
  | a :: as, h, e, he => by
    simp only [Slice.compExprList, rej_append, isEmpty_append] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact compExprList_mem h.2 e he

theorem exprListRefs_mem : ∀ {es : List Expr} {e : Expr}, e ∈ es → ∀ s ∈ C.exprRefs e, s ∈ C.exprListRefs es
  | [], _, h, _, _ => by cases h
  | a :: as, e, he, s, hs => by
    simp only [C.exprListRefs, List.mem_append]
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl hs
    · exact .inr (exprListRefs_mem he s hs)

/-- An argument the slice checks is no `__builtin_va_arg_pack()` and no
conversion into a transparent union. -/
theorem arg_plain {es : Array LeanCFrontend.Ast.EnumInfo} {e : Expr} (h : (checkExpr es e false true).rejections.isEmpty = true) :
    e.isVaArgPack = false ∧ e.argOperand = e := by
  obtain ⟨n, ty, c, loc⟩ := e
  by_cases hfc : ∃ v, n = .floatConst v
  · obtain ⟨v, rfl⟩ := hfc; exact ⟨rfl, rfl⟩
  obtain ⟨hf, hn, -⟩ := checkExpr_mk h (fun v hv => hfc ⟨v, hv⟩)
  constructor
  · cases n <;> try rfl
    rename_i b _ _ _
    cases b <;> first | rfl | simp [Slice.ExprNode.forbidden?] at hf
  · cases n <;> try rfl
    rename_i k x _ _ _
    cases k <;> try rfl
    simp only [checkNode, Slice.checkConv, rej_append, isEmpty_append, reject_ne] at hn
    exact absurd hn.1 (by simp)

theorem passedArgs_eq {args : Array Expr} (h : ∀ a ∈ args.toList, a.isVaArgPack = false) :
    Expr.passedArgs args = args := by
  unfold Expr.passedArgs
  cases hb : args.back? with
  | none => rfl
  | some a =>
    have : a ∈ args.toList := by
      rw [Array.back?_eq_some_iff] at hb
      obtain ⟨as, has⟩ := hb
      subst has; simp
    simp [h a this]

/-- A parameter or result type the slice admits (`Slice.checkTy`, at
`Lower.slicePG`, #1190 (a)), or a floating type. -/
def ParP (es : Array EnumInfo) (q : QualType) : Prop :=
  (Lower.slicePG es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true

theorem ParP.valTyV {es : Array EnumInfo} {q : QualType} (h : ParP es q) : ValTyV es true q := by
  rcases h with h | h
  · rcases sliceP_cases h with h | h
    · exact .inl (.inr (.inl h))
    · exact .inr ⟨rfl, h⟩
  · exact .inl (.inr (.inr h))

theorem ParP.not_void {es : Array EnumInfo} {q : QualType} (h : ParP es q) : q.ty ≠ .void := by
  intro hv
  rcases h with h | h
  · rcases sliceP_cases h with h | h
    · rw [slice_void hv] at h; cases h
    · obtain ⟨p, hp⟩ := h.ptr; rw [hv] at hp; cases hp
  · rw [flt_none (fun k h' => by rw [hv] at h'; cases h')] at h; cases h

theorem notEnum_match {t : CType} (h : ∀ e, t ≠ .enum e) : (t matches .enum _) = false := by
  cases t <;> first | rfl | exact absurd rfl (h _)

theorem ParP.parTy {es : Array EnumInfo} {q : QualType} (h : ParP es q) : ParTy es q := by
  unfold ParTy Typed.sigTyOk
  rcases h with h | h
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    simp [Lower.sliceV_of_slicePG hτ]
  · simp [h]

/-- Two values of `ValTyV true` of one erased type have one `sliceV?`
type, floating type and `void`-ness. -/
theorem ValTyV.same {es : Array EnumInfo} {a b : QualType} (ha : ValTyV es true a) (hb : ValTyV es true b) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.sliceV? es a = Slice.QualType.sliceV? es b ∧ Slice.QualType.flt? a = Slice.QualType.flt? b ∧
      isVoidTy a = isVoidTy b := by
  by_cases hsa : ScalV es a
  · have hsb := (ha.scalV_iff hb h).1 hsa
    obtain ⟨τ, hτ⟩ := hsa.sliceV
    obtain ⟨σ, hσ⟩ := hsb.sliceV
    refine ⟨sliceV_eq_of_isSome (es := es) (by simp [hτ]) (by simp [hσ]) h, by rw [hsa.flt, hsb.flt], ?_⟩
    obtain ⟨p, hp⟩ := hsa.ptr
    obtain ⟨p', hp'⟩ := hsb.ptr
    obtain ⟨t, qs, w⟩ := a
    obtain ⟨t', qs', w'⟩ := b
    simp only [QualType.ty] at hp hp'; subst hp hp'; rfl
  · have hsb : ¬ ScalV es b := fun h' => hsa ((ha.scalV_iff hb h).2 h')
    have ha' := ha.strict hsa
    have hb' := hb.strict hsb
    exact ⟨by rw [ha'.sliceV, hb'.sliceV, slice_eq_val ha' hb' h], flt_eq_of_erase ha'.fltTy hb'.fltTy h,
      isVoidTy_eq_of_erase ha' hb' h⟩

theorem argList_of {X : Typed.Ctx} : ∀ (es : List Expr) (qs : List QualType), es.length = qs.length →
    (∀ e ∈ es, Typed.expr X e true false true = true ∧ ValTyV X.P.enums true e.ty) → (∀ q ∈ qs, ParP X.P.enums q) →
    (∀ ap ∈ es.zip qs, ap.1.ty.ty.erase = ap.2.ty.nonAtomic.erase) → Typed.argList X es qs true false true = true
  | [], [], _, _, _, _ => by simp [Typed.argList]
  | e :: es, q :: qs, hl, he, hq, hz => by
    obtain ⟨hee, hev⟩ := he e (by simp)
    have hqs := hq q (by simp)
    have hqs' := hqs.parTy
    unfold ParTy at hqs'
    have hz1 := hz (e, q) (by simp)
    rw [nonAtomic_sig (sigTy_of_par hqs.parTy).2] at hz1
    have hsm := hev.same hqs.valTyV hz1
    have hsv : Typed.sameVal X.P.enums e.ty q true = true := by
      simp only [Typed.sameVal, hsm.1, hsm.2.1, beq_self_eq_true, Bool.and_self]
    have hrest := argList_of es qs (by simpa using hl) (fun e h => he e (by simp [h])) (fun q h => hq q (by simp [h]))
      (fun ap h => hz ap (by simp [h]))
    have hqp : ((Slice.QualType.sliceV? X.P.enums q).isSome || (Slice.QualType.flt? q).isSome) = true := by
      simpa only [Typed.sigTyOk] using hqs'
    simp only [Typed.argList, hee, hsv, hqp, hrest, Bool.and_self]
  | [], _ :: _, hl, _, _, _ | _ :: _, [], hl, _, _, _ => by simp at hl

/-- A value type other than `void` holding no pointer to a function is a
parameter type of the slice (`ParTy`): an integer, pointer or floating
type. -/
theorem ValTyV.parTy {es : Array EnumInfo} {q : QualType} (h : ValTyV es true q) (hv : q.ty ≠ .void) :
    ParTy es q := by
  unfold ParTy
  rcases h with (h | h | h) | ⟨-, h⟩
  · exact absurd (void_quals h).2 hv
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    simp [Typed.sigTyOk, Lower.sliceV?_of_slice? hτ]
  · simp [h]
  · obtain ⟨τ, hτ⟩ := h.sliceV; simp [Typed.sigTyOk, hτ]

theorem compat_fun_left {T : Target} {P : Program} {f : FunType} {t : CType} (h : Compatible T P (.function f) t) :
    ∃ g, t = .function g := by
  cases h with
  | same h =>
    cases t <;> simp [CType.erase] at h
    exact ⟨_, rfl⟩
  | funProto _ _ _ => exact ⟨_, rfl⟩
  | funOld _ _ => exact ⟨_, rfl⟩
  | funProtoOld _ _ _ => exact ⟨_, rfl⟩
  | funOldProto _ _ _ => exact ⟨_, rfl⟩

theorem compat_fun_right {T : Target} {P : Program} {g : FunType} {t : CType} (h : Compatible T P t (.function g)) :
    ∃ f, t = .function f := by
  cases h with
  | same h =>
    cases t <;> simp [CType.erase] at h
    exact ⟨_, rfl⟩
  | funProto _ _ _ => exact ⟨_, rfl⟩
  | funOld _ _ => exact ⟨_, rfl⟩
  | funProtoOld _ _ _ => exact ⟨_, rfl⟩
  | funOldProto _ _ _ => exact ⟨_, rfl⟩

/-- The type of a pointer to a function a call goes through is a pointer
to the call's type (`Typed.fnPtrTo`; variadic or not, since fn-ptr F3d,
`Slice.TyList.va`). -/
theorem fnPtrTo_of {es : Array EnumInfo} {fn : Expr} {fty : FunType} {r : Ty} {ps : Slice.TyList}
    (hq : Slice.QualType.sliceP? es fn.ty = some (.ptr (.fn r ps)))
    (he : fn.ty.ty.erase = (CType.pointer (.mk (.function fty) {} none)).erase) :
    Typed.fnPtrTo es fty = Slice.QualType.sliceP? es fn.ty := by
  have hv := Lower.sliceV_of_sliceP hq
  obtain ⟨t, qs, w, ht, hct⟩ := Lower.sliceV_ty hv
  have h1 : Slice.CType.sliceV? es (.pointer (.mk (.function fty) {} none)) = some (.ptr (.fn r ps)) := by
    rw [← ctype_sliceV_erase, ← he, ht]; simp only [QualType.ty]; rw [ctype_sliceV_erase]; exact hct
  unfold Typed.fnPtrTo; rw [h1, hq]

/-- The callee of a call the slice admits (`Slice.checkCallee`): a named
function's decay, or, not one (`Slice.calleeDirect`), an expression of a
pointer to a function type of the slice, at `sliceV?`. -/
theorem callee_shape {es : Array EnumInfo} {loc : SrcPos} {fn : Expr} {fty : FunType} {args : Array Expr}
    (h : (Slice.checkCallee es loc fn fty args true).rejections.isEmpty = true) :
    (∃ f xt xc xl fc fe rp ft fcat floc,
      fn = .mk (.conv .functionDecay (.mk (.var (.global f)) xt xc xl) fc fe rp) ft fcat floc ∧
      (Slice.checkFunType es loc f fty true).rejections.isEmpty = true ∧
      (Slice.checkVaArgs es loc f fty args true).rejections.isEmpty = true ∧
      (Slice.checkUnprotoArgs es loc f fty args).rejections.isEmpty = true) ∨
    (Slice.calleeDirect fn = false ∧ (∃ r ps, Slice.QualType.sliceV? es fn.ty = some (.ptr (.fn r ps))) ∧
      (Slice.checkFunType es loc "the called function" fty true).rejections.isEmpty = true ∧
      fty.params.length ≤ Slice.maxCallArgs ∧ Slice.sseCount fty.params ≤ Slice.maxSseArgs ∧
      (Slice.checkVaArgs es loc "the called pointer" fty args true "a pointer to a variadic function").rejections.isEmpty
        = true) := by
  unfold Slice.checkCallee at h
  split at h
  · simp only [rej_append, isEmpty_append] at h
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, h.1.1.2, h.1.2, h.2⟩
  · simp [reject_ne] at h
  · rename_i hn1 hn2
    split at h
    · rename_i r ps hq
      simp only [rej_append, isEmpty_append] at h
      have h2 := h.1.1.2
      have hmx : fty.params.length ≤ Slice.maxCallArgs := by
        split at h2
        · assumption
        · simp [reject_ne] at h2
      have h3 := h.1.2
      have hms : Slice.sseCount fty.params ≤ Slice.maxSseArgs := by
        split at h3
        · assumption
        · simp [reject_ne] at h3
      refine .inr ⟨?_, ⟨r, ps, Lower.sliceV_of_sliceP hq⟩, h.1.1.1, hmx, hms, h.2⟩
      unfold Slice.calleeDirect
      split
      · rename_i f x _ _ _ _ _ _ _ _ _
        cases x with
        | none => exact absurd rfl (hn1 _ _ _ _ _ _ _ _ _ _)
        | some n => exact absurd rfl (hn2 _ _ _ _ _ _ _ _ _ _ _)
      · rfl
    · split at h <;> simp [reject_ne] at h

theorem prototyped_erase (f : FunType) : f.erase.prototyped = f.prototyped := by
  obtain ⟨⟩ := f; rfl

theorem res_call (hS : Setting Γ X) {fn : Expr} {args : Array Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.call fn args fty gen) ty c loc)) (hs : SOk X (.mk (.call fn args fty gen) ty c loc))
    (ihf : ExprWT Γ fn → SOk X fn → Res true X fn)
    (iha : ∀ a ∈ args.toList, ExprWT Γ a → SOk X a → Res true X a) :
    Res true X (.mk (.call fn args fty gen) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have hv := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode, rej_append, isEmpty_append] at hn
  simp only [compNode, rej_append, isEmpty_append] at hc
  obtain ⟨⟨hcal, hfe⟩, hargs⟩ := hn
  have hargs' : ∀ a ∈ args.toList, (checkExpr X.P.enums a false true).rejections.isEmpty = true := by
    obtain ⟨X.P.enums⟩ := args; exact checkExprList_mem hargs
  have hcargs : ∀ a ∈ args.toList, (compExpr X.P.composites X.P.enums X.P.functions a).rejections.isEmpty = true := by
    obtain ⟨X.P.enums⟩ := args; exact compExprList_mem hc.2
  have hpass : Expr.passedArgs args = args := passedArgs_eq fun a h => (arg_plain (hargs' a h)).1
  cases hw with
  | call hC hok _ hfn hwa =>
    unfold CallOK at hok
    rw [hpass] at hok
    obtain ⟨-, -, hcat, hfc, hfnty, -, hTq, hTe, hac, hproto, hzip, -⟩ := hok
    have hsa : ∀ a ∈ args.toList, SOk X a := fun a h =>
      hs.child (hs.va.callArg h) (hargs' a h) (hcargs a h) (fun s hs' => by
        simp only [C.exprRefs, C.nodeRefs, List.mem_append]
        obtain ⟨X.P.enums⟩ := args
        exact .inr (exprListRefs_mem h s hs'))
    have hra : ∀ a ∈ args.toList, Typed.expr X a true false true = true ∧ ValTyV X.P.enums true a.ty := fun a h => by
      have hwa' := hwa a h (arg_plain (hargs' a h)).1
      rw [(arg_plain (hargs' a h)).2] at hwa'
      exact (iha a h hwa' (hsa a h)).1 (hac a h).1
    refine Res.rvV hcat ?_ hv
    -- What a call through a pointer to a function gives: the call's type
    -- has a signature of the slice, and its trailing arguments, if any,
    -- slice types (a pointer to a function among them, fn-ptr F3b-i), at
    -- most `maxCallArgs` of class INTEGER and `maxSseArgs` of class SSE.
    have hcommon : ∀ {nm : String}, (Slice.checkFunType X.P.enums loc nm fty true).rejections.isEmpty = true →
        fty.prototyped = true → (∀ a ∈ args.toList.drop fty.params.length,
          (Typed.sigTyOk X.P.enums a.ty true = true ∨ (Slice.QualType.flt? a.ty).isSome = true) ∧
            Slice.CType.enumVal a.ty.ty = false) →
        (fty.variadic = true → Slice.intCount (Slice.callType fty args).params ≤ Slice.maxCallArgs ∧
          Slice.sseCount (Slice.callType fty args).params ≤ Slice.maxSseArgs) →
        Typed.funTypeOk X.P.enums (Slice.callType fty args) true true = true ∧ Typed.retMatches X.P.enums fty ty true true = true ∧
          Typed.callArity fty args = true ∧ Typed.argList X args.toList (Slice.callType fty args).params true false true = true := by
      intro nm hft hpro htr hmax
      have hsig := funType_parts hft
      have hsigP := checkFunType_sigP hft
      have hrv : ValTyV X.P.enums true fty.ret := by
        rcases hsigP.2 with h | h
        · exact ParP.valTyV h
        · exact .inl (.inl h)
      obtain ⟨-, sr⟩ := sigTy_of_ret (q := fty.ret)
        (by simp only [Typed.sliceSig, Bool.and_eq_true] at hsig; exact hsig.2)
      rw [nonAtomic_sig sr] at hTe
      have hnv : fty.variadic = false → args.size = fty.params.length := fun hv' => by
        rcases hproto hpro with h | ⟨h, -⟩
        · simpa using h
        · rw [hv'] at h; cases h
      have hct := callType_params_eq hnv
      have hlen : args.size = (Slice.callType fty args).params.length := by
        rw [hct]; simp
        rcases hproto hpro with h | ⟨-, h⟩ <;> omega
      simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hsig
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Typed.funTypeOk, Bool.and_eq_true, callType_variadic, Frontend.Slice.callType_prototyped,
          Frontend.Slice.callType_ret, hpro, List.all_eq_true]
        refine ⟨⟨⟨by decide, trivial⟩, fun q hq => ?_⟩, hsig.2⟩
        rw [hct, List.mem_append, List.mem_map] at hq
        rcases hq with hq | ⟨a, ha, rfl⟩
        · exact hsig.1 q hq
        · rcases (htr a ha).1 with h | h <;> simp [h]
      · have hsm := hrv.same hv hTe.symm
        simp only [Typed.retMatches, hsm.1, hsm.2.1, hsm.2.2, beq_self_eq_true, Bool.and_self]
      · simp only [Typed.callArity, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨hlen, ?_⟩, fun a ha => (htr a ha).2⟩
        cases hvf : fty.variadic
        · exact .inl rfl
        · exact .inr (hmax hvf)
      · have hz : ∀ ap ∈ (args.toList.take fty.params.length).zip fty.params,
            ap.1.ty.ty.erase = ap.2.ty.nonAtomic.erase := by
          intro ap h
          have h' : ap ∈ args.toList.zip fty.params := mem_zip_take _ _ _ _ h
          have := hzip ap (by simpa [hpro] using h')
          exact this.1
        rw [hct, ← List.take_append_drop fty.params.length args.toList]
        refine argList_append _ _ ?_ ?_
        · have hge : fty.params.length ≤ args.size := by
            rcases hproto hpro with h | ⟨-, h⟩ <;> omega
          exact argList_of _ _ (by simp; omega) (fun a ha => hra a (List.mem_of_mem_take ha)) hsigP.1 hz
        · rw [List.take_append_drop]
          exact argList_self _ (fun a ha => (hra a (List.mem_of_mem_drop ha)).1)
            (fun a ha => by simpa [ParTy, Bool.or_eq_true] using (htr a ha).1)
    rcases callee_shape hcal with
      ⟨f, xt, xc, xl, fc, fe, rp, ft, fcat, floc, rfl, hft, hva, hua⟩ | ⟨hd, ⟨r, ps, hqV⟩, hft, hmax, hsse, hva⟩
    · -- A direct call.
      have hfu : f ∈ C.usedSyms X.P := hs.refs f (by simp [C.exprRefs, C.nodeRefs])
      have hsig := funType_parts hft
      cases hfn with
      | conv hC' hcat' hok' hcf' _ hx =>
        obtain ⟨-, hxl, hxt⟩ := hok'
        simp only [Expr.ty] at hxt hfnty
        split at hxt
        · rename_i ft' hft'
          -- The call's type and the designator's agree up to typedef names.
          have hfe : ft'.erase = fty.erase := by
            have := hxt.symm.trans hfnty
            simpa [CType.erase, QualType.erase] using this
          have hsig' := sliceSig_of_erase hfe hsig
          cases hx with
          | varGlobal hC'' hcat'' hg hgs hq hcomp =>
            exfalso
            rw [hft'] at hcomp
            obtain ⟨g', hg'⟩ := compat_fun_left hcomp
            have hgc := hS.globalChecked _ (hS.prog ▸ hg) (hgs ▸ hfu)
            unfold Slice.checkGlobal at hgc
            simp only [rej_append, isEmpty_append] at hgc
            rcases checkObjTyV_ok hgc.1.1.1.1.1.1.1 with ho | ⟨-, ho⟩ | ho
            · exact ObjTy.not_fun ho g' hg'
            rotate_left
            · obtain ⟨p, hp⟩ := ho.ptr; rw [hp] at hg'; cases hg'
            · generalize hgt : (_ : GlobalVar).type = gt at ho hg'
              obtain ⟨t, qs, w⟩ := gt
              simp only [QualType.ty] at hg'; subst hg'; simp [Slice.volObjTy] at ho
          | varFunction hC'' hcat'' hf hfs hq hcomp =>
            rw [hft'] at hcomp
            have hf' : _ ∈ X.P.functions.toList := hS.prog ▸ hf
            -- The callee returns no structure or union (`ret_notComp_of_erase`,
            -- `compatible_fun_ret`), so it is no definition `retMemDefOk` admits.
            have hdn := Lower.SliceCheck.retMemDefOk_of_notComp (p := X.P) (compatible_fun_ret (hS.prog ▸ hcomp)
              (ret_notComp_of_erase hfe (Lower.SliceCheck.checkFunType_notComp hft)))
            have hfc := funType_parts (funType_of_checkFunction (by
              have := hS.funChecked _ hf' (hfs ▸ hfu); rw [hdn] at this; exact this))
            have hfind := find_symbol_eq hS.funSyms hf'
            rw [hfs] at hfind
            have huc := ite_ok hc.1.1
            -- The call's type is compatible with the callee's declared one:
            -- through `sigErase` when both are prototyped, by the slice's
            -- check (`Slice.unprotoCallOk`) otherwise.
            simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.callee,
              Typed.calleeCompat, hfind, Bool.and_eq_true, Bool.or_eq_true]
            have hsigP := checkFunType_sigP hft
            have hrv : ValTyV X.P.enums true fty.ret := by
              rcases hsigP.2 with h | h
              · exact ParP.valTyV h
              · exact .inl (.inl h)
            obtain ⟨-, sr⟩ := sigTy_of_ret (q := fty.ret)
              (by simp only [Typed.sliceSig, Bool.and_eq_true] at hsig; exact hsig.2)
            rw [nonAtomic_sig sr] at hTe
            have hrm : Typed.retMatches X.P.enums fty ty true true = true := by
              have hsm := hrv.same hv hTe.symm
              simp only [Typed.retMatches, hsm.1, hsm.2.1, hsm.2.2, beq_self_eq_true, Bool.and_self]
            have hcomp'' : ∀ d, X.P.functions.toList.find? (·.symbol == f) = some d →
                C.funCompatIn (· == ·) (C.EnumCmp.within X.P.enums) d.type fty = true := by
              intro d hd
              obtain rfl := (Option.some.inj (hfind.symm.trans hd)).symm
              by_cases hb : d.type.prototyped = true ∧ fty.prototyped = true
              · have hpro' : ft'.prototyped = true := by
                  rw [← prototyped_erase, hfe, prototyped_erase]; exact hb.2
                -- Compatible (C17 6.7.6.3p15), as `C.funCompatIn` has it within
                -- the unit, up to typedef names (`funCompatIn_erase`): their
                -- nested function types may differ in having a prototype
                -- (fn-ptr F3e), and an enumerated type and its compatible
                -- integer type may stand for each other (C17 6.7.2.2p4).
                have hc' := fun_tyCompat (hS.prog ▸ hS.noLinked) hsig' hfc hpro' hb.1 hcomp
                rw [← funCompatIn_erase, ← hfe, funCompatIn_erase]; exact hc'
              · exact funCompat_within _ _ _ (Slice.unprotoCall_compat huc hfind hb).2
            have hcomp' := hcomp'' _ hfind
            have hnv0 : ∀ a ∈ args.toList, a.ty.ty ≠ .void := fun a h hv0 => by
              have := (hac a h).2.1
              rw [hv0] at this
              simp [isCompleteObj, sizeOfTy] at this
            simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hsig
            by_cases hpro : fty.prototyped = true
            · -- The call passes at least the named parameters' number of
              -- arguments, exactly that number unless `fty` is variadic.
              have hge : fty.params.length ≤ args.size := by
                rcases hproto hpro with h | ⟨-, h⟩ <;> omega
              have hnv : fty.variadic = false → args.size = fty.params.length := fun hv' => by
                rcases hproto hpro with h | ⟨h, -⟩
                · simpa using h
                · rw [hv'] at h; cases h
              have hct := callType_params_eq hnv
              -- The trailing arguments have slice or floating types (`Slice.checkVaArgs`).
              have htr : ∀ a ∈ args.toList.drop fty.params.length,
                  (Typed.sigTyOk X.P.enums a.ty true = true ∨ (Slice.QualType.flt? a.ty).isSome = true) ∧
                    Slice.CType.enumVal a.ty.ty = false := by
                cases hvf : fty.variadic
                · intro a ha
                  rw [List.drop_eq_nil_of_le (by simp [hnv hvf])] at ha; cases ha
                · exact (checkVaArgs_parts hva hvf).2
              have hlen : args.size = (Slice.callType fty args).params.length := by
                rw [hct]; simp; omega
              refine ⟨⟨⟨⟨⟨.inl (declLinkage_of_fun hf' hfs), ?_⟩, hrm⟩, ?_⟩, ?_⟩, hcomp', huc⟩
              · simp only [Typed.funTypeOk, Bool.and_eq_true, callType_variadic, Frontend.Slice.callType_prototyped,
                  Frontend.Slice.callType_ret, hpro, List.all_eq_true]
                refine ⟨⟨⟨by decide, trivial⟩, fun q hq => ?_⟩, hsig.2⟩
                rw [hct, List.mem_append, List.mem_map] at hq
                rcases hq with hq | ⟨a, ha, rfl⟩
                · exact hsig.1 q hq
                · rcases (htr a ha).1 with h | h <;> simp [h]
              · simp only [Typed.callArity, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
                  decide_eq_true_eq, List.all_eq_true]
                refine ⟨⟨hlen, ?_⟩, fun a ha => (htr a ha).2⟩
                cases hvf : fty.variadic
                · exact .inl rfl
                · exact .inr (checkVaArgs_parts hva hvf).1
              · have hz : ∀ ap ∈ (args.toList.take fty.params.length).zip fty.params,
                    ap.1.ty.ty.erase = ap.2.ty.nonAtomic.erase := by
                  intro ap h
                  have h' : ap ∈ args.toList.zip fty.params := mem_zip_take _ _ _ _ h
                  have := hzip ap (by simpa [hpro] using h')
                  exact this.1
                rw [hct, ← List.take_append_drop fty.params.length args.toList]
                refine argList_append _ _ ?_ ?_
                · exact argList_of _ _ (by simp; omega) (fun a ha => hra a (List.mem_of_mem_take ha)) hsigP.1 hz
                · rw [List.take_append_drop]
                  exact argList_self _ (fun a ha => (hra a (List.mem_of_mem_drop ha)).1)
                    (fun a ha => by simpa [ParTy, Bool.or_eq_true] using (htr a ha).1)
            · -- Without a prototype the call is at the arguments' own types
              -- (`Slice.callType`), the type having no parameters.
              have hp0 : fty.params = [] := by
                rcases (Slice.unprotoCall_compat huc hfind (fun h => hpro h.2)).1 with h | h
                · exact absurd h hpro
                · exact h
              have hct0 : Slice.callType fty args = .mk fty.ret (args.toList.map (·.ty)) false true := by
                simp [Slice.callType, hpro, hp0]
              have hpt : ∀ a ∈ args.toList, ParTy X.P.enums a.ty := fun a h =>
                (hra a h).2.parTy (hnv0 a h)
              refine ⟨⟨⟨⟨⟨.inl (declLinkage_of_fun hf' hfs), ?_⟩, hrm⟩, ?_⟩, ?_⟩, hcomp', huc⟩
              · simp only [hct0, Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true]
                refine ⟨⟨⟨rfl, rfl⟩, fun q hq => ?_⟩, hsig.2⟩
                obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
                exact hpt a ha
              · simp only [Typed.callArity, hct0, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
                  decide_eq_true_eq, List.all_eq_true]
                refine ⟨⟨?_, ?_⟩, fun a ha => by simpa using unprotoArgs_noEnum hua hpro a (by simpa [hp0] using ha)⟩
                · show args.size = (args.toList.map (·.ty)).length
                  simp
                cases hvf : fty.variadic
                · exact .inl rfl
                · have := (checkVaArgs_parts hva hvf).1
                  rw [hct0] at this
                  exact .inr this
              · rw [hct0]
                exact argList_self _ (fun a ha => (hra a ha).1) hpt
        · exact hxt.elim
    · -- A call through a pointer to a function, at `sliceP?` (`sliceP_fn`).
      have hq := sliceP_fn hqV
      rw [Lower.slicePG_eq] at hq
      rw [hd] at hfe
      simp only [Bool.false_eq_true, ite_false] at hfe
      have hsf : SOk X fn := hs.child (by va_kid hs) hfe (by simpa [hd] using hc.1.2) (fun s h => by simp [C.exprRefs, C.nodeRefs, h])
      obtain ⟨hfne, -⟩ := (ihf hfn hsf).1 hfc
      have hpt := fnPtrTo_of hq hfnty
      -- Its type has a prototype, or has none and its arguments are
      -- `Slice.unprotoIndirectOk`'s (`Slice.unprotoCallOk` of a callee
      -- that is not a named function, fn-ptr F3e).
      have hpro' : fty.prototyped = true ∨ Slice.unprotoIndirectOk fty args = true := by
        have huc := ite_ok hc.1.1
        unfold Slice.unprotoCallOk at huc
        split at huc
        · simp [Slice.calleeDirect] at hd
        · simpa using huc
      by_cases hpro0 : fty.prototyped = false
      · have hpro : ¬fty.prototyped = true := by simp [hpro0]
        -- Without a prototype (fn-ptr F3e): the call is at its arguments'
        -- own types (`Slice.callType`), pointers to objects or to `void`
        -- (`Slice.unprotoIndirectOk`), the type listing no parameters.
        obtain ⟨hvf, hp0, -, hptr⟩ := Slice.unprotoIndirectOk_facts (hpro'.resolve_left hpro)
        have hct0 : Slice.callType fty args = .mk fty.ret (args.toList.map (·.ty)) false true := by
          simp [Slice.callType, hpro, hp0]
        have hsig := funType_parts hft
        have hsigP := checkFunType_sigP hft
        have hrv : ValTyV X.P.enums true fty.ret := by
          rcases hsigP.2 with h | h
          · exact ParP.valTyV h
          · exact .inl (.inl h)
        obtain ⟨-, sr⟩ := sigTy_of_ret (q := fty.ret)
          (by simp only [Typed.sliceSig, Bool.and_eq_true] at hsig; exact hsig.2)
        rw [nonAtomic_sig sr] at hTe
        have hpta : ∀ a ∈ args.toList, ParTy X.P.enums a.ty := fun a h => (hra a h).2.parTy (by
          obtain ⟨t, q, w, he, -⟩ := hptr a h
          rw [he]; exact fun h' => nomatch h')
        have hev : ∀ a ∈ args.toList, Slice.CType.enumVal a.ty.ty = false := fun a h => by
          obtain ⟨t, q, w, he, -⟩ := hptr a h
          rw [he]; rfl
        have hcc : Typed.calleeCompat X fty fn = true := by
          unfold Typed.calleeCompat
          split
          · simp [Slice.calleeDirect] at hd
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hpt, hq, Option.isSome_some]
            exact ⟨⟨⟨trivial, trivial⟩, hmax⟩, hsse⟩
        simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hsig
        simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
          Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨.inr ⟨hfne, by simp [Typed.isFnPtrE, Typed.tyOf, hqV, Slice.Ty.isFnPtr]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hcc,
          ite_ok hc.1.1⟩
        · simp only [hct0, Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true]
          refine ⟨⟨⟨rfl, rfl⟩, fun q hq => ?_⟩, hsig.2⟩
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
          exact hpta a ha
        · have hsm := hrv.same hv hTe.symm
          simp only [Typed.retMatches, hsm.1, hsm.2.1, hsm.2.2, beq_self_eq_true, Bool.and_self]
        · simp only [Typed.callArity, hct0, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, hvf]
          simp only [hp0, List.length_nil, List.drop_zero]
          simp [FunType.params]
          exact fun i hi => hev _ (by simp)
        · rw [hct0]
          exact argList_self _ (fun a ha => (hra a ha).1) hpta
      have hpro : fty.prototyped = true := by simpa using hpro0
      -- Its trailing arguments, if it is variadic (fn-ptr F3d), are as a
      -- direct variadic call's (`Slice.checkVaArgs`).
      have htr : ∀ a ∈ args.toList.drop fty.params.length,
          (Typed.sigTyOk X.P.enums a.ty true = true ∨ (Slice.QualType.flt? a.ty).isSome = true) ∧
            Slice.CType.enumVal a.ty.ty = false := by

        cases hvf : fty.variadic
        · intro a ha
          have hn' : args.size = fty.params.length := by
            rcases hproto hpro with h | ⟨h, -⟩
            · simpa using h
            · rw [hvf] at h; cases h
          rw [List.drop_eq_nil_of_le (by simp [hn'])] at ha; cases ha
        · exact (checkVaArgs_parts hva hvf).2
      obtain ⟨h1, h2, h3, h4⟩ := hcommon hft hpro htr fun hvf => (checkVaArgs_parts hva hvf).1
      have hcc : Typed.calleeCompat X fty fn = true := by
        unfold Typed.calleeCompat
        split
        · simp [Slice.calleeDirect] at hd
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hpt, hq, Option.isSome_some]
          exact ⟨⟨⟨trivial, trivial⟩, hmax⟩, hsse⟩
      simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true,
        Bool.or_eq_true]
      exact ⟨⟨⟨⟨⟨.inr ⟨hfne, by simp [Typed.isFnPtrE, Typed.tyOf, hqV, Slice.Ty.isFnPtr]⟩,
        h1⟩, h2⟩, h3⟩, h4⟩, hcc, ite_ok hc.1.1⟩

/-! ### Builtins -/

theorem intKindOk_of_slice {es : Array EnumInfo} {q : QualType} {k : IntKind} (h : Slice.QualType.slice? es q = some (.int k)) :
    Slice.intKindOk k = true := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k', hk', rfl | ⟨eId, rfl, hes⟩, h'⟩ | ⟨q', τ', rfl, h'⟩
  · cases h'; exact hk'
  · cases h'; exact hk'
  · cases h'

theorem bitOperand_of (hS : Setting Γ X) {x : Expr} {w : Nat} (hxv : ValTy X.P.enums x.ty)
    (h : isUnsignedOfWidth Γ w x.ty.ty = true) : Typed.bitOperandOk w (Typed.tyOf X.P.enums x) = true := by
  cases Γ; obtain rfl := hS.prog; obtain rfl : _ = Target.x86_64_linux := hS.target
  unfold isUnsignedOfWidth at h
  split at h
  · rename_i k hk
    have hsl := slice_int_of hxv hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    simp only [Typed.bitOperandOk, Typed.tyOf, hsl, intKindOk_of_slice hsl, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq]
    exact ⟨⟨by cases k <;> first | rfl | exact absurd rfl h.1.1, h.1.2⟩, h.2⟩
  · cases h

theorem ovf_ok {es : Array EnumInfo} {a b p : Expr} (hpv : ValTy es p.ty)
    (hm : match p.ty.ty with
      | .pointer q => q.quals.const = false ∧ (match q.ty with
        | .int k => k ≠ .bool
        | _ => False)
      | _ => False) : Typed.ovfTargetOk es [a, b, p] = true := by
  obtain ⟨pn, ⟨pt, pqs, pw⟩, pc, pl⟩ := p
  simp only [Expr.ty, QualType.ty] at hm hpv
  cases pt
  case pointer pq =>
    obtain ⟨qt, qq, qw⟩ := pq
    simp only [QualType.quals] at hm
    cases qt
    case int k =>
      have hk := hm.2
      have hs : (Slice.QualType.slice? es ⟨.pointer ⟨.int k, qq, qw⟩, pqs, pw⟩).isSome = true :=
        hpv.slice (fun h => by cases h) (flt_of_ty fun k h => by cases h)
      have hs' : (Slice.QualType.slice? es ⟨.int k, qq, qw⟩).isSome = true := by
        have := qslice_ctS hs
        simpa [Slice.CType.slice?, Slice.QualType.elem?, Slice.QualType.slice?] using this
      have hsl := slice_int (P := { (default : Program) with enums := es }) hs' (k := k) rfl
      simp [Typed.ovfTargetOk, C.ovfTarget, hk, hsl]
    all_goals exact hm.2.elim
  all_goals exact hm.elim

theorem not_memcpy_builtin {b : Builtin} {args : Array Expr} {nm : String} {fe : Bool}
    (h : isMemcpyNode (.builtin b args nm fe) = false) : b ≠ .memcpy := by
  rintro rfl; simp [isMemcpyNode] at h

theorem checkNode_builtin {es : Array LeanCFrontend.Ast.EnumInfo} {loc : SrcPos} {ty : QualType} {b : Builtin} {args : Array Expr} {nm : String}
    {fe rd : Bool} (hb : b ≠ .memcpy) :
    checkNode es loc ty rd (.builtin b args nm fe) true = Slice.checkBuiltinTy es loc b args ty ++ Slice.checkArgs es args true := by
  cases b <;> first | rfl | exact absurd rfl hb

/-- The operand of `va_start` and `va_end` (`Check.isVaPtr`, a pointer
to `__va_list_tag`) is a pointer of the slice. -/
theorem isPtr_of_vaPtr {es : Array EnumInfo} {x : Expr} (h : ValTy es x.ty) (hp : Check.isVaPtr x = true) : Typed.isPtr es x = true := by
  obtain ⟨n, ⟨t, qs, w⟩, c, l⟩ := x
  simp only [Check.isVaPtr, Bool.and_eq_true] at hp
  obtain ⟨-, hp⟩ := hp
  cases t with
  | pointer q =>
    obtain ⟨qt, qq, qw⟩ := q
    simp only [Expr.ty, QualType.ty] at hp
    have hq : qt = .composite 0 := of_decide_eq_true hp
    subst hq
    exact isPtr_of h rfl (fun r ps hf => by
      simp only [Slice.QualType.slice?, Expr.ty] at hf
      split at hf
      · simp [Slice.CType.slice?] at hf
      · cases hf)
  | _ => simp [Expr.ty, QualType.ty] at hp

/-- The operand of `va_start` and `va_end` is no pointer to volatile: it
points to `__va_list_tag`, a structure. -/
theorem vaPtr_not_scalV {es : Array EnumInfo} {x : Expr} (hp : Check.isVaPtr x = true) : ¬ ScalV es x.ty := by
  obtain ⟨n, ⟨t, qs, w⟩, c, l⟩ := x
  simp only [Check.isVaPtr, Bool.and_eq_true] at hp
  obtain ⟨-, hp⟩ := hp
  cases t with
  | pointer q =>
    obtain ⟨qt, qq, qw⟩ := q
    simp only [Expr.ty, QualType.ty] at hp
    have hq : qt = .composite 0 := of_decide_eq_true hp
    subst hq
    rintro (h | ⟨h, -⟩)
    · simp [Expr.ty, VolPtrTy, Lower.volPtrG, Slice.volObjTy, C.hasVolatile] at h
    · simp [Slice.CType.isFnPtr, Expr.ty, QualType.ty] at h
  | _ => simp [Expr.ty, QualType.ty] at hp

/-- The result pointer of an overflow builtin the slice admits points to
no volatile object. -/
theorem ovf_res_volPointee {X : Typed.Ctx} {op : OverflowOp} {x y z : Expr} {nm : String} {fe : Bool}
    {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hs : SOk X (.mk (.builtin (.overflow op) ⟨[x, y, z]⟩ nm fe) ty c loc)) : Slice.volPointee z.ty = false := by
  have hn := (checkExpr_mk hs.check).2.1
  rw [checkNode_builtin (by intro h; cases h)] at hn
  simp only [rej_append, isEmpty_append, Slice.checkBuiltinTy] at hn
  cases hv : Slice.volPointee z.ty
  · rfl
  · simp [hv, reject_ne] at hn

theorem res_builtin (hS : Setting Γ X) {b : Builtin} {args : Array Expr} {name : String} {fe : Bool}
    {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.builtin b args name fe) ty c loc)) (hs : SOk X (.mk (.builtin b args name fe) ty c loc))
    (iha : ∀ a ∈ args.toList, ExprWT Γ a → SOk X a → Res true X a) :
    Res true X (.mk (.builtin b args name fe) ty c loc) := by
  cases Γ; obtain rfl := hS.prog
  have hvV := ValTyV.of_mk hs.check (by simp [Desig])
  have hv := fun hd => ValTy.of_mk hs.check (by simp [Desig]) hd
  obtain ⟨hf, hn, -⟩ := checkExpr_mk hs.check
  have hb := not_memcpy_builtin hs.not_memcpy
  have hc := compNode_of hs.comp
  rw [checkNode_builtin hb, rej_append, isEmpty_append] at hn
  simp only [compNode] at hc
  obtain ⟨hbt, hargs⟩ := hn
  have hargs' : ∀ a ∈ args.toList, (checkExpr X.P.enums a false true).rejections.isEmpty = true := by
    obtain ⟨X.P.enums⟩ := args; exact checkExprList_mem hargs
  have hcargs : ∀ a ∈ args.toList, (compExpr X.P.composites X.P.enums X.P.functions a).rejections.isEmpty = true := by
    obtain ⟨X.P.enums⟩ := args; exact compExprList_mem hc
  have hsa : ∀ a ∈ args.toList, SOk X a := fun a h =>
    hs.child (hs.va.builtinArg h) (hargs' a h) (hcargs a h) (fun s hs' => by
      simp only [C.exprRefs, C.nodeRefs]
      obtain ⟨X.P.enums⟩ := args
      exact exprListRefs_mem h s hs')
  cases hw with
  | builtin hC hok hwa =>
    obtain ⟨hcat, hac, hm⟩ := hok
    have hra : ∀ a ∈ args.toList, Typed.expr X a true false true = true ∧ ValTyV X.P.enums true a.ty := fun a h =>
      (iha a h (hwa a h) (hsa a h)).1 (hac a h)
    refine Res.rvV hcat ?_ hvV
    obtain ⟨es⟩ := args
    rcases es with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩
    · cases b <;> (try simp only at hm) <;> first
        | exact hm.elim
        | (simp [Slice.ExprNode.forbidden?] at hf; done)
        | (have hv := hv (not_scalV_of fun p h => by rw [hm] at h; cases h)
           vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
           exact ⟨rfl, hv.void hm⟩)
    · obtain ⟨hxe, hxv⟩ := hra x (by simp)
      cases b <;> (try simp only at hm) <;> first
        | exact hm.elim
        | (simp [Slice.ExprNode.forbidden?] at hf; done)
        | skip
      case vaStart =>
        obtain ⟨-, hp, hT⟩ := hm
        replace hxv := hxv.strict (vaPtr_not_scalV hp)
        have hv := hv (not_scalV_of fun p h => by rw [hT] at h; cases h)
        vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
        exact ⟨⟨hxe, isPtr_of_vaPtr hxv hp⟩, hv.void hT⟩
      case vaEnd =>
        obtain ⟨hp, hT⟩ := hm
        replace hxv := hxv.strict (vaPtr_not_scalV hp)
        have hv := hv (not_scalV_of fun p h => by rw [hT] at h; cases h)
        vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
        exact ⟨⟨hxe, isPtr_of_vaPtr hxv hp⟩, hv.void hT⟩
      case bswap w =>
        obtain ⟨hw, hx, -, hxT⟩ := hm
        replace hxv := hxv.strict (not_scalV_of fun p h => by rw [h] at hx; simp [isUnsignedOfWidth, intKindOf] at hx)
        have hv := hv (not_scalV_of fun p h => by rw [hxT, h] at hx; simp [isUnsignedOfWidth, intKindOf] at hx)
        have hty : Slice.QualType.slice? X.P.enums x.ty = Slice.QualType.slice? X.P.enums ty := by
          simpa [Slice.checkBuiltinTy] using ite_ok hbt
        vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.bitBuiltinOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          Typed.tyOf]
        exact ⟨hxe, ⟨by omega, bitOperand_of hS hxv hx⟩, hty.symm⟩
      all_goals
        obtain ⟨hw, hx, hT⟩ := hm
        replace hxv := hxv.strict (not_scalV_of fun p h => by rw [h] at hx; simp [isUnsignedOfWidth, intKindOf] at hx)
        have hv := hv (not_scalV_of fun p h => by rw [hT] at h; cases h)
        vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.bitBuiltinOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨hxe, ⟨by omega, bitOperand_of hS hxv hx⟩, slice_int_of (P := X.P) hv (by simp [hT, intKindOf])⟩
    · cases b <;> (try simp only at hm) <;> first
        | exact hm.elim
        | (simp [Slice.ExprNode.forbidden?] at hf; done)
        | skip
      case vaCopy =>
        obtain ⟨hxe, hxv⟩ := hra x (by simp)
        obtain ⟨hye, hyv⟩ := hra y (by simp)
        obtain ⟨hp, hq, hT⟩ := hm
        replace hxv := hxv.strict (vaPtr_not_scalV hp)
        replace hyv := hyv.strict (vaPtr_not_scalV hq)
        have hv := hv (not_scalV_of fun p h => by rw [hT] at h; cases h)
        vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
        exact ⟨⟨⟨⟨hxe, isPtr_of_vaPtr hxv hp⟩, hye⟩, isPtr_of_vaPtr hyv hq⟩, hv.void hT⟩
    · cases b <;> (try simp only at hm) <;> first
        | exact hm.elim
        | (simp [Slice.ExprNode.forbidden?] at hf; done)
        | exact absurd rfl hb
        | skip
      case overflow op =>
        obtain ⟨hai, hbi, hp, -, hT⟩ := hm
        have hv := hv (not_scalV_of fun p h => by rw [hT] at h; cases h)
        obtain ⟨hxe, hxv⟩ := hra x (by simp)
        obtain ⟨hye, hyv⟩ := hra y (by simp)
        obtain ⟨hze, hzv⟩ := hra z (by simp)
        replace hxv := hxv.strict (not_scalV_of fun p h => by rw [h] at hai; simp [isIntegerTy, intKindOf] at hai)
        replace hyv := hyv.strict (not_scalV_of fun p h => by rw [h] at hbi; simp [isIntegerTy, intKindOf] at hbi)
        -- The result pointer: to no volatile object (`ovf_res_volPointee`).
        have hzp := ovf_res_volPointee hs
        replace hzv := hzv.strict fun h => by
          rcases h with h | ⟨hf, -, -⟩
          · revert h hp hzp
            generalize z.ty = q
            intro hp hzp h
            obtain ⟨t, qs, w⟩ := q
            cases t
            case pointer pq =>
              obtain ⟨pt, pqs, pw⟩ := pq
              cases pt
              case int k =>
                simp only [VolPtrTy, Lower.volPtrG, Bool.and_eq_true, Bool.or_eq_true] at h
                have := (h.2.resolve_right (by simp)).1
                simp [Slice.volPointee, this] at hzp
              all_goals exact hp.2.elim
            all_goals exact hp.elim
          · obtain ⟨f, qs, w, hf⟩ := isFnPtr_shape hf
            rw [hf] at hp; exact hp.2
        have hpp : isPointerTy z.ty.ty = true := by
          revert hp; cases z.ty.ty <;> simp [isPointerTy]
        vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true, Typed.qIsBool, beq_iff_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨hxe, hye⟩, hze⟩, isIntTy_of hxv hai⟩, isIntTy_of hyv hbi⟩, isPtr_of hzv hpp fun r ps hq => by
          obtain ⟨f, qs, w, hf⟩ := fnPtr_shape hq; rw [hf] at hp; exact False.elim hp.2⟩, ovf_ok hzv hp⟩,
          slice_int_of (P := X.P) hv (by simp [hT, intKindOf])⟩
    · cases b <;> (try simp only at hm) <;> first
        | exact hm.elim
        | (simp [Slice.ExprNode.forbidden?] at hf; done)

/-! ### `__builtin_memcpy`, whose value is discarded -/

theorem qIsVoidPtr_of {q : QualType} (h : Slice.isVoidPtrTy q = true) : Typed.qIsVoidPtr q = true := by
  obtain ⟨t, qs, w⟩ := q
  unfold Slice.isVoidPtrTy at h
  split at h
  · rename_i heq
    cases heq
    simpa [Typed.qIsVoidPtr, C.fromVoidPtr, QualType.ty, QualType.quals] using h
  · cases h

theorem qIsVoidPtr_of_plain {q : QualType} (h : Slice.isPlainVoidPtrTy q = true) : Typed.qIsVoidPtr q = true := by
  obtain ⟨t, qs, w⟩ := q
  unfold Slice.isPlainVoidPtrTy at h
  split at h
  · rename_i heq
    cases heq
    simp only [Bool.and_eq_true] at h
    rw [plain_iff.1 h.1]
    rfl
  · cases h

/-- No conversion to `void *` differs through an enumerated type
(`Slice.enumPtrCompat`). -/
theorem enumPtrCompat_voidPtr (s : QualType) {d : QualType} (hd : Slice.isVoidPtrTy d = true) :
    Slice.enumPtrCompat s d = false := by
  unfold Slice.enumPtrCompat
  split
  · rename_i b _ hb
    obtain ⟨t, q, w⟩ := d
    simp only [QualType.ty] at hb; subst hb
    obtain ⟨bt, bq, bw⟩ := b
    cases bt <;> first | (simp [Slice.isVoidPtrTy] at hd; done) | simp [QualType.ty]
  · rfl

/-- A pointer operand of `__builtin_memcpy` (`Slice.checkMemcpyPtr`): a
pointer of the slice converted to `void *` or `const void *`. -/
theorem memcpy_ptr {a : Expr} {loc : SrcPos} (hd : (Slice.checkMemcpyPtr X.P.enums loc a true).rejections.isEmpty = true)
    (hw : ExprWT Γ a) (hm : (compExpr X.P.composites X.P.enums X.P.functions a).rejections.isEmpty = true)
    (hrefs : ∀ s ∈ C.exprRefs a, s ∈ C.usedSyms X.P) (hva : VaOk X a)
    (ih : ∀ k p f g rp, a.node = .conv k p f g rp → ExprWT Γ p → SOk X p → Res true X p) :
    Typed.expr X a true false true = true ∧ Typed.memcpyPtrOk X.P.enums a = true := by
  obtain ⟨an, aty, ac, al⟩ := a
  cases an
  case conv k p f g rp =>
    cases k
    case pointerToPointer =>
      unfold Slice.checkMemcpyPtr at hd
      split at hd
      · simp [reject_ne] at hd
      rename_i hfp
      split at hd
      · simp [reject_ne] at hd
      rename_i hnvp
      split at hd
      · rename_i hvp
        cases hw with
        | conv hC hcat hok hcf _ hp =>
          obtain ⟨-, hpc, hpp, -⟩ := hok
          replace hm := compNode_of hm
          simp only [compNode] at hm
          have hr := ih _ p f g rp rfl hp ⟨⟨_, hd⟩, hm, fun s h => hrefs s (by simp [C.exprRefs, C.nodeRefs, h]), by va_sub hva⟩
          obtain ⟨hpe, hpv⟩ := hr.1 hpc
          replace hpv := hpv.strict fun h => by
            rcases h with h | ⟨h, -, -⟩
            · rw [VolPtrTy, Lower.volPtrG_eq] at h; simp [h] at hnvp
            · simp [h] at hfp
          have hap : ∀ k, aty.ty ≠ .float k := by
            intro k h; obtain ⟨t, qs, w⟩ := aty; simp only [QualType.ty] at h; subst h
            simp [Slice.isVoidPtrTy] at hvp
          have hf := conv_not_flt (x := p) (fun k h => by rw [h] at hpp; cases hpp) hap
          vo_simp [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.memcpyPtrOk,
            Bool.and_eq_true, Bool.or_eq_true]
          have hnf : ∀ r ps, Slice.QualType.slice? X.P.enums p.ty ≠ some (.ptr (.fn r ps)) := fun r ps hq => by
            simp only [Bool.or_eq_true, not_or] at hfp; rw [hq] at hfp; simp [Slice.Ty.isFnPtr] at hfp
          have hnv : Slice.volPointee p.ty = false ∧ Slice.volPointee aty = false := by
            revert hnvp; cases Slice.volPointee p.ty <;> cases Slice.volPointee aty <;> simp
          have h1 : Typed.isPtr X.P.enums p = true := isPtr_of hpv hpp hnf
          simp [hnv, hpe, h1, qIsVoidPtr_of hvp, enumPtrCompat_voidPtr p.ty hvp]
      · simp [reject_ne] at hd
    all_goals simp [Slice.checkMemcpyPtr, reject_ne] at hd
  all_goals simp [Slice.checkMemcpyPtr, reject_ne] at hd

theorem memcpyLen_conv_int {es : Array EnumInfo} {k : ConvKind} {v w : Int} {ity ty : QualType} {ic c : ValueCat} {il loc : SrcPos}
    {cf fe : Bool} {rp} (h : Slice.memcpyLen? es (.mk (.conv k (.mk (.intConst v) ity ic il) cf fe rp) ty c loc) = some w) :
    Slice.isIntTy es ity = true := by
  simp only [Slice.memcpyLen?] at h
  split at h
  · rename_i hk; simp only [Bool.and_eq_true] at hk; exact hk.2
  · cases h

theorem valTy_of_int {es : Array EnumInfo} {q : QualType} {k : IntKind} (h : Slice.QualType.slice? es q = some (.int k)) : ValTy es q :=
  .inr (by simp [h])

/-- The size of `__builtin_memcpy` (`Slice.memcpyLen?`, which `Typed`
asks for too): an integer constant, or `sizeof`, of type `size_t`, or an
integer constant of an integer type of the slice converted to `size_t`. -/
theorem memcpy_size (hS : Setting Γ X) {n : Expr} (hl : (Slice.memcpyLen? X.P.enums n).isSome = true) (hw : ExprWT Γ n) :
    Typed.expr X n true false true = true := by
  cases Γ; obtain rfl := hS.prog
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨nd, nty, nc, nl⟩ := n
  obtain ⟨⟨hsl, -, -⟩, hsh⟩ := Lower.memcpyLen_shape hv
  rcases hsh with rfl | ⟨t, m, e, rfl, rfl⟩ | ⟨k, ity, ic, il, cf, fe, rp, rfl, hk⟩
  · exact typed_intConst hS hw (valTy_of_int hsl)
  · exact typed_sizeofType hS hw (valTy_of_int hsl)
  · obtain ⟨ik, hik⟩ := sliceIsInt (memcpyLen_conv_int hv)
    cases hw with
    | conv hC hcat hok hcf _ hx =>
      have hxe := typed_intConst  hS hx (valTy_of_int hik)
      have hiv : ValTy X.P.enums ity := valTy_of_int hik
      have htest : Typed.isIntTy X.P.enums (Expr.mk (.intConst v) ity ic il) true = Typed.isIntTy X.P.enums (Expr.mk (.intConst v) ity ic il) :=
        isIntTy_vo (by vo_disch)
      have hT : Typed.qIsIntTy X.P.enums nty = true ∧ (!Typed.qIsBool X.P.enums nty) = true := by
        constructor <;> simp [Typed.qIsIntTy, Typed.qIsBool, hsl]
      have hf := conv_not_flt (x := .mk (.intConst v) ity ic il) (ty := nty) (not_float_of_slice hik)
        (not_float_of_slice hsl)
      rcases hk with rfl | rfl <;>
        vo_simp [Typed.expr, Typed.fltNode, hf, Bool.false_eq_true, ↓reduceIte, Typed.node', Typed.intConv,
          Bool.and_eq_true, Bool.or_eq_true, Bool.true_and] <;>
        exact ⟨by vo_simp [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hxe; exact hxe,
          Or.inl ⟨htest ▸ isIntTy_of_slice hik, hT⟩⟩

/-- **`__builtin_memcpy`**, whose value is discarded: `Typed.node'`'s
conditions, from the slice's (`Slice.checkNode`) and the judgement's. -/
theorem res_memcpy (hS : Setting Γ X) {args : Array Expr} {nm : String} {fe : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.builtin .memcpy args nm fe) ty c loc))
    (hs : SOk X (.mk (.builtin .memcpy args nm fe) ty c loc) true)
    (ihm : ∀ a ∈ args.toList, ∀ k p f g rp, a.node = .conv k p f g rp → ExprWT Γ p → SOk X p → Res true X p) :
    Typed.expr X (.mk (.builtin .memcpy args nm fe) ty c loc) true false true = true := by
  cases Γ; obtain rfl := hS.prog
  have hn : (checkNode X.P.enums loc ty hs.rd (.builtin .memcpy args nm fe) true).rejections.isEmpty = true := by
    have h := hs.check
    simp only [checkExpr, forbidden_none hs.check, ite_true] at h
    exact h
  have hc := compNode_of hs.comp
  simp only [compNode] at hc
  cases hw with
  | builtin hC hok hwa =>
    obtain ⟨xs⟩ := args
    have hcargs : ∀ a ∈ xs, (compExpr X.P.composites X.P.enums X.P.functions a).rejections.isEmpty = true := compExprList_mem hc
    have hrefs : ∀ a ∈ xs, ∀ s ∈ C.exprRefs a, s ∈ C.usedSyms X.P := fun a h s hs' =>
      hs.refs s (by simp only [C.exprRefs, C.nodeRefs]; exact exprListRefs_mem h s hs')
    rcases xs with _ | ⟨d, _ | ⟨s, _ | ⟨n, _ | ⟨w, rest⟩⟩⟩⟩
    · simp [checkNode, reject_ne] at hn
    · simp [checkNode, reject_ne] at hn
    · simp [checkNode, reject_ne] at hn
    · simp only [checkNode, rej_append, isEmpty_append] at hn
      obtain ⟨⟨⟨hvp, hd⟩, hs'⟩, hl⟩ := hn
      have hvaA : ∀ a ∈ [d, s, n], VaOk X a := fun a h =>
        hs.va.builtinArg (args := ⟨[d, s, n]⟩) h
      have hdd := memcpy_ptr hd (hwa d (by simp)) (hcargs d (by simp)) (hrefs d (by simp)) (hvaA d (by simp)) (ihm d (by simp))
      have hss := memcpy_ptr hs' (hwa s (by simp)) (hcargs s (by simp)) (hrefs s (by simp)) (hvaA s (by simp)) (ihm s (by simp))
      have hnn := memcpy_size  hS (ite_ok_ite hl) (hwa n (by simp))
      vo_simp [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node', Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨hdd.1, hss.1⟩, hnn⟩, hdd.2⟩, hss.2⟩, ite_ok_ite hl⟩, qIsVoidPtr_of_plain (ite_ok hvp)⟩
    · simp [checkNode, reject_ne] at hn

/-- A builtin whose value is discarded: `__builtin_memcpy`
(`res_memcpy`), or another, whose checks are those of its value. -/
theorem res_builtinD (hS : Setting Γ X) {b : Builtin} {args : Array Expr} {nm : String} {fe : Bool}
    {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.builtin b args nm fe) ty c loc)) (hs : SOk X (.mk (.builtin b args nm fe) ty c loc) true)
    (hc : c = .rvalue)
    (iha : ∀ a ∈ args.toList, ExprWT Γ a → SOk X a → Res true X a)
    (ihm : ∀ a ∈ args.toList, ∀ k p f g rp, a.node = .conv k p f g rp → ExprWT Γ p → SOk X p → Res true X p) :
    Typed.expr X (.mk (.builtin b args nm fe) ty c loc) true false true = true := by
  cases Γ; obtain rfl := hS.prog
  cases hb : isMemcpyNode (.builtin b args nm fe)
  · exact ((res_builtin hS hw (hs.undisc hb) iha).1 hc).1
  · cases b
    case memcpy => exact res_memcpy hS hw hs ihm
    all_goals simp [isMemcpyNode] at hb

/-! ### Every expression -/

/-- `Typed`'s facts of an expression (`Res`), and, where its value is
discarded, `Typed.expr` (`__builtin_memcpy`, whose value can only be
discarded, has no `Res`). -/
def DRes (X : Typed.Ctx) (e : Expr) : Prop :=
  (SOk X e → Res true X e) ∧ (SOk X e true → e.cat = .rvalue → Typed.expr X e true false true = true)

theorem DRes.of {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} (hn : isMemcpyNode n = false)
    (h : SOk X (.mk n ty c loc) → Res true X (.mk n ty c loc)) (ha : Slice.isAggAssign ty n = false := by rfl) :
    DRes X (.mk n ty c loc) :=
  ⟨h, fun hs hc => ((h (hs.undisc hn ha)).1 hc).1⟩

theorem forbid {X : Typed.Ctx} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d : Bool}
    (hs : SOk X (.mk n ty c loc) d) (hf : Slice.ExprNode.forbidden? n ≠ none) (hn : ∀ v, n ≠ .floatConst v) :
    False :=
  hf (forbidden_none hs.check hn)

theorem DRes.forbidden {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hf : Slice.ExprNode.forbidden? n ≠ none) (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    DRes X (.mk n ty c loc) :=
  ⟨fun hs => (WellTyped.forbid hs hf hn).elim, fun hs _ => (WellTyped.forbid hs hf hn).elim⟩

/-- **A floating constant** of the floats slice: of type `float` or
`double`, a bit pattern of that type's format (the judgement's
`FloatConstOK`; the slice refuses `long double`). -/
theorem res_floatConst {v : FloatBits} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.floatConst v) ty c loc)) (hs : SOk X (.mk (.floatConst v) ty c loc)) :
    Res true X (.mk (.floatConst v) ty c loc) := by
  have h := hs.check
  simp only [checkExpr] at h
  have hty := checkTy_sigP h
  cases hw with
  | floatConst hC hok =>
    obtain ⟨hcat, hm⟩ := hok
    replace hty : (Slice.QualType.flt? ty).isSome = true := by
      rcases hty with hsl | hfl
      · exfalso
        rcases sliceP_cases hsl with hsl | hsl
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hsl
          obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
          rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨p, τ', rfl, rfl⟩ <;> simp [QualType.ty] at hm
        · obtain ⟨p, hp⟩ := hsl.ptr; rw [hp] at hm; simp at hm
      · exact hfl
    refine Res.rv hcat ?_ (.inr (.inr hty))
    vo_simp [Typed.expr, Typed.fltNode, ↓reduceIte, Typed.nodeF]
    have hfl := hty
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hfl
      obtain ⟨-, ht, hfk'⟩ := flt_parts hfk
      rw [ht] at hm
      cases fk <;> cases v <;> simp_all [Typed.fltConstOk]

/-- A pointer to the `va_list` structure of a `ValTyV` type is of a strict
one: the structure has no volatile part. -/
theorem vaPtr_valTy {es : Array LeanCFrontend.Ast.EnumInfo} {x : Expr} (h : ValTyV es true x.ty) (hp : Check.isVaPtr x = true) : ValTy es x.ty :=
  h.strict fun hsc => by
    obtain ⟨n, ty, c, l⟩ := x
    obtain ⟨t, qs, w⟩ := ty
    simp only [Check.isVaPtr, Expr.ty, QualType.ty, Bool.and_eq_true] at hp
    obtain ⟨-, hpt⟩ := hp
    cases t with
    | pointer pq =>
      obtain ⟨pt, pqs, pw⟩ := pq
      have : pt = .composite 0 := of_decide_eq_true hpt
      subst this
      rcases hsc with hv | ⟨hf, -⟩
      · simp [Expr.ty, VolPtrTy, Lower.volPtrG, Slice.volObjTy] at hv
      · simp [Expr.ty, QualType.ty, Slice.CType.isFnPtr] at hf
    | _ => simp at hpt

/-- `va_arg(ap, T)` (varargs PR 2): the operand is a pointer to the
`va_list` structure (`Check.isVaPtr`), and `T`'s type is one `va_arg`
reads in the slice (`Slice.vaArgAt`, through `SOk.va`). -/
theorem res_vaArg (_hS : Setting Γ X) {ap : Expr} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hw : ExprWT Γ (.mk (.vaArg ap) ty c loc)) (hs : SOk X (.mk (.vaArg ap) ty c loc))
    (ih : ExprWT Γ ap → SOk X ap → Res true X ap) : Res true X (.mk (.vaArg ap) ty c loc) := by
  have hvV := ValTyV.of_mk hs.check (by simp [Desig])
  have hn := (checkExpr_mk hs.check).2.1
  have hc := compNode_of hs.comp
  simp only [checkNode] at hn
  simp only [compNode] at hc
  have hok : Slice.vaArgTyOk X.P.enums ty.ty = true := by
    obtain ⟨r, hva⟩ := hs.va
    simp only [Slice.vaExpr, Slice.vaArgAt, rej_append, isEmpty_append] at hva
    have h1 := hva.1.2
    simp only [Slice.vaArgTyOk, Bool.and_eq_true]
    split at h1
    · simp [reject_ne] at h1
    · rename_i hm
      split at h1
      · simp [reject_ne] at h1
      · rename_i hcmp
        exact ⟨by simp [hm], by simpa using hcmp⟩
  cases hw with
  | vaArg hC hok' hx =>
    obtain ⟨hcat, hp, -, -⟩ := hok'
    have hpc : ap.cat = .rvalue := by
      simp only [Check.isVaPtr, Bool.and_eq_true] at hp; simpa using hp.1
    obtain ⟨hxe, hxv⟩ := (ih hx (hs.child (by va_kid hs) hn hc (by intro s h; simp [C.exprRefs, C.nodeRefs, h]))).1 hpc
    refine Res.rvV hcat ?_ hvV
    have hpp : Typed.isPtr X.P.enums ap true = true := by
      have hvt := vaPtr_valTy hxv hp
      rw [isPtr_vo (ValTy.sliceV hvt)]; exact isPtr_of_vaPtr hvt hp
    cases hf : Slice.QualType.flt? ty with
    | none =>
      have hsl : (Slice.QualType.sliceV? X.P.enums ty).isSome = true := by
        rcases hvV with hv | ⟨-, hsc⟩
        rotate_left
        · obtain ⟨τ, hτ⟩ := hsc.sliceV; simp [hτ]
        rw [ValTy.sliceV hv]
        rcases hv with h | h | h
        · exfalso
          obtain ⟨t, q, w⟩ := ty
          simp only [isVoidTy] at h
          simp only [QualType.ty] at hok
          revert hok h; cases t <;> simp [Slice.vaArgTyOk, Slice.vaArgTyMsgIn?, Slice.vaArgTyMsg?]
        · exact h
        · rw [hf] at h; cases h
      vo_simp [Typed.expr, Typed.fltNode, hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Typed.node',
        Bool.and_eq_true]
      exact ⟨⟨⟨hxe, hpp⟩, hsl⟩, hok⟩
    | some k =>
      have hk : k = .double := by
        have ht := VerifiedCC.Proof.Lower.flt?_ty hf
        rw [ht] at hok
        cases k <;> simp_all [Slice.vaArgTyOk, Slice.vaArgTyMsgIn?, Slice.vaArgTyMsg?]
      subst hk
      vo_simp [Typed.expr, Typed.fltNode, hf, Option.isSome_some, ↓reduceIte, Typed.nodeF, Bool.and_eq_true]
      exact ⟨⟨hxe, hpp⟩, rfl⟩

mutual
/-- **`Typed`'s facts of a well-typed expression of the slice** (as a
value or as a designator) in a function of a well-typed unit. -/
theorem res_expr (hS : Setting Γ X) : ∀ e : Expr, ExprWT Γ e → SOk X e → Res true X e
  | .mk n ty c loc, hw => (res_node hS n ty c loc hw).1

/-- **`Typed.expr` of a well-typed expression of the slice whose value is
discarded.** -/
theorem res_disc (hS : Setting Γ X) : ∀ e : Expr, ExprWT Γ e → SOk X e true → e.cat = .rvalue →
    Typed.expr X e true false true = true
  | .mk n ty c loc, hw => (res_node hS n ty c loc hw).2

theorem res_node (hS : Setting Γ X) : ∀ (n : ExprNode) (ty : QualType) (c : ValueCat) (loc : SrcPos),
    ExprWT Γ (.mk n ty c loc) → DRes X (.mk n ty c loc)
  | .var (.local _), _, _, _, hw => .of rfl (res_varLocal hS hw)
  | .var (.global _), _, _, _, hw => .of rfl (res_varGlobal hS hw)
  | .stringLit _, _, _, _, hw => .of rfl (res_stringLit hS hw)
  | .intConst _, _, _, _, hw => .of rfl (res_intConst hS hw)
  | .sizeofType .., _, _, _, hw => .of rfl (res_sizeofType hS hw)
  | .alignofType .., _, _, _, hw => .of rfl (res_alignofType hS hw)
  | .floatConst _, _, _, _, hw => .of rfl (res_floatConst hw)
  | .conv _ x _ _ _, _, _, _, hw =>
    .of rfl (res_conv hS hw · (res_expr hS x) (res_disc hS x) (res_derefIn hS x))
  | .unary _ _ x, _, _, _, hw => .of rfl (res_unary hS hw · (res_expr hS x))
  | .logNot x, _, _, _, hw => .of rfl (res_logNot hS hw · (res_expr hS x))
  | .arith _ _ a b _, _, _, _, hw => .of rfl (res_arith hS hw · (res_expr hS a) (res_expr hS b))
  | .cmp _ _ a b _, _, _, _, hw => .of rfl (res_cmp hS hw · (res_expr hS a) (res_expr hS b))
  | .ptrAdd a b _ _, _, _, _, hw => .of rfl (res_ptrAdd hS hw · (res_expr hS a) (res_expr hS b))
  | .ptrDiff a b _, _, _, _, hw => .of rfl (res_ptrDiff hS hw · (res_expr hS a) (res_expr hS b))
  | .logAnd a b, _, _, _, hw => .of rfl (res_logic hS true hw · (res_expr hS a) (res_expr hS b))
  | .logOr a b, _, _, _, hw => .of rfl (res_logic hS false hw · (res_expr hS a) (res_expr hS b))
  | .cond x a b, _, _, _, hw =>
    .of rfl (res_cond hS hw · (res_expr hS x) (res_expr hS a) (res_expr hS b))
  | .comma a b, _, _, _, hw => .of rfl (res_comma hS hw · (res_disc hS a) (res_expr hS b))
  | .deref x _, _, _, _, hw => .of rfl (res_deref hS hw · (res_expr hS x))
  | .addrOf x, _, _, _, hw => .of rfl (res_addrOf hS hw · (res_expr hS x) (res_derefIn hS x))
  | .member x _ _, _, _, _, hw => .of rfl (res_member hS hw · (res_expr hS x))
  | .assign a (.mk bn bty bc bl), _, _, _, hw =>
    ⟨fun hs => res_assign hS hw hs (res_expr hS a) (res_expr hS (.mk bn bty bc bl)),
      fun hs hc => res_assignD hS hw hs hc (res_expr hS a) (res_expr hS (.mk bn bty bc bl)) (res_inner hS bn)⟩
  | .compoundAssign _ _ a b _ _ _ _, _, _, _, hw =>
    .of rfl (res_compoundAssign hS hw · (res_expr hS a) (res_expr hS b))
  | .ptrCompoundAssign a b _ _, _, _, _, hw =>
    .of rfl (res_ptrCompoundAssign hS hw · (res_expr hS a) (res_expr hS b))
  | .incDec _ _ a _ _ _, _, _, _, hw => .of rfl (res_incDec hS hw · (res_expr hS a))
  | .ptrIncDec _ _ a _, _, _, _, hw => .of rfl (res_ptrIncDec hS hw · (res_expr hS a))
  | .vaArg x, _, _, _, hw => .of rfl (res_vaArg hS hw · (res_expr hS x))
  | .call fn ⟨args⟩ _ _, _, _, _, hw => .of rfl (res_call hS hw · (res_expr hS fn) (res_list hS args))
  | .builtin _ ⟨args⟩ _ _, _, _, _, hw =>
    ⟨fun hs => res_builtin hS hw hs (res_list hS args),
      fun hs hc => res_builtinD hS hw hs hc (res_list hS args) (res_inners hS args)⟩
  | .complexConst .., _, _, _, _
  | .vlaSizeof .., _, _, _, _ | .vmPtrAdd .., _, _, _, _
  | .vmPtrDiff .., _, _, _, _ | .bitField .., _, _, _, _ | .complexPart .., _, _, _, _
  | .intPtrAddAssign .., _, _, _, _ | .compoundLit .., _, _, _, _
  | .stmtExpr .., _, _, _, _ | .atomicLoad .., _, _, _, _ | .atomicStore .., _, _, _, _
  | .atomicExchange .., _, _, _, _ | .atomicRMW .., _, _, _, _
  | .atomicCompareExchange .., _, _, _, _ | .atomicFence _, _, _, _, _
  | .atomicSignalFence _, _, _, _, _ | .var (.global _ (some _)), _, _, _, _
  | .labelAddr .., _, _, _, _
  | .vlaBoundExpr .., _, _, _, _ | .vmPtrCompoundAssign .., _, _, _, _
  | .vmPtrIncDec .., _, _, _, _ => .forbidden (by simp [Slice.ExprNode.forbidden?]; try (split <;> simp))

theorem res_list (hS : Setting Γ X) : ∀ es : List Expr, ∀ a ∈ es, ExprWT Γ a → SOk X a → Res true X a
  | [], _, h => by cases h
  | e :: es, a, h =>
    (List.mem_cons.1 h).elim (fun h' => h' ▸ res_expr hS e) (fun h' => res_list hS es a h')

/-- The operand of a conversion among a builtin's operands (a pointer
operand of `__builtin_memcpy`, `Slice.checkMemcpyPtr`). -/
theorem res_inners (hS : Setting Γ X) : ∀ es : List Expr, ∀ a ∈ es, ∀ k p f g rp, a.node = .conv k p f g rp →
    ExprWT Γ p → SOk X p → Res true X p
  | [], _, h => by cases h
  | .mk n _ _ _ :: es, a, h =>
    (List.mem_cons.1 h).elim (fun h' => by subst h'; exact res_inner hS n) (fun h' => res_inners hS es a h')

theorem res_inner (hS : Setting Γ X) : ∀ n : ExprNode, ∀ k p f g rp, n = .conv k p f g rp →
    ExprWT Γ p → SOk X p → Res true X p
  | .conv _ p _ _ _, _, _, _, _, _, h => by cases h; exact res_expr hS p
  | .var _, _, _, _, _, _, h | .intConst _, _, _, _, _, _, h | .floatConst _, _, _, _, _, _, h
  | .complexConst .., _, _, _, _, _, h | .stringLit _, _, _, _, _, _, h | .sizeofType .., _, _, _, _, _, h
  | .alignofType .., _, _, _, _, _, h | .vlaSizeof .., _, _, _, _, _, h | .unary .., _, _, _, _, _, h
  | .logNot _, _, _, _, _, _, h | .arith .., _, _, _, _, _, h | .cmp .., _, _, _, _, _, h
  | .ptrAdd .., _, _, _, _, _, h | .ptrDiff .., _, _, _, _, _, h | .vmPtrAdd .., _, _, _, _, _, h
  | .vmPtrDiff .., _, _, _, _, _, h | .logAnd .., _, _, _, _, _, h | .logOr .., _, _, _, _, _, h
  | .cond .., _, _, _, _, _, h | .comma .., _, _, _, _, _, h | .deref .., _, _, _, _, _, h
  | .addrOf _, _, _, _, _, _, h | .member .., _, _, _, _, _, h | .bitField .., _, _, _, _, _, h
  | .complexPart .., _, _, _, _, _, h | .assign .., _, _, _, _, _, h | .compoundAssign .., _, _, _, _, _, h
  | .ptrCompoundAssign .., _, _, _, _, _, h | .intPtrAddAssign .., _, _, _, _, _, h | .incDec .., _, _, _, _, _, h
  | .ptrIncDec .., _, _, _, _, _, h | .call .., _, _, _, _, _, h | .builtin .., _, _, _, _, _, h
  | .vaArg _, _, _, _, _, _, h | .compoundLit .., _, _, _, _, _, h | .stmtExpr .., _, _, _, _, _, h
  | .atomicLoad .., _, _, _, _, _, h | .atomicStore .., _, _, _, _, _, h | .atomicExchange .., _, _, _, _, _, h
  | .atomicRMW .., _, _, _, _, _, h | .atomicCompareExchange .., _, _, _, _, _, h
  | .atomicFence _, _, _, _, _, _, h | .atomicSignalFence _, _, _, _, _, _, h => by cases h
theorem res_derefNode (hS : Setting Γ X) : ∀ n : ExprNode, ∀ p sb, n = .deref p sb →
    ExprWT Γ p → SOk X p → Res true X p
  | .deref p _, _, _, h => by cases h; exact res_expr hS p
  | .conv .., _, _, h | .var _, _, _, h | .intConst _, _, _, h | .floatConst _, _, _, h
  | .complexConst .., _, _, h | .stringLit _, _, _, h | .sizeofType .., _, _, h
  | .alignofType .., _, _, h | .vlaSizeof .., _, _, h | .unary .., _, _, h
  | .logNot _, _, _, h | .arith .., _, _, h | .cmp .., _, _, h
  | .ptrAdd .., _, _, h | .ptrDiff .., _, _, h | .vmPtrAdd .., _, _, h
  | .vmPtrDiff .., _, _, h | .logAnd .., _, _, h | .logOr .., _, _, h
  | .cond .., _, _, h | .comma .., _, _, h
  | .addrOf _, _, _, h | .member .., _, _, h | .bitField .., _, _, h
  | .complexPart .., _, _, h | .assign .., _, _, h | .compoundAssign .., _, _, h
  | .ptrCompoundAssign .., _, _, h | .intPtrAddAssign .., _, _, h | .incDec .., _, _, h
  | .ptrIncDec .., _, _, h | .call .., _, _, h | .builtin .., _, _, h
  | .vaArg _, _, _, h | .compoundLit .., _, _, h | .stmtExpr .., _, _, h
  | .atomicLoad .., _, _, h | .atomicStore .., _, _, h | .atomicExchange .., _, _, h
  | .atomicRMW .., _, _, h | .atomicCompareExchange .., _, _, h
  | .atomicFence _, _, _, h | .atomicSignalFence _, _, _, h
  | .vlaBoundExpr .., _, _, h => by cases h

/-- The operand of the dereference a function designator may be
(`Slice.checkFnDesignator`). -/
theorem res_derefIn (hS : Setting Γ X) : ∀ x : Expr, ∀ p sb, x.node = .deref p sb →
    ExprWT Γ p → SOk X p → Res true X p
  | .mk n _ _ _ => res_derefNode hS n

end

end VerifiedCC.Proof.WellTyped
