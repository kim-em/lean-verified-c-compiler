/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Types
import VerifiedCC.Proof.Lower.SliceFactsCheck

/-!
# `Typed` from `WellTyped`: the setting of an expression

The facts an expression of a well-typed unit of the slice has, which the
case-by-case proof of `Typed.expr` (`Proof.WellTyped.Expr`) takes:

* the slice's checks of the expression (`Slice.checkExpr`, and its
  structures and unions, `Slice.compExpr`) find nothing (`SOk`), so its
  form is in the slice and its type is a slice type or `void` (`ValTy`),
  or, for a designator, an object type of the slice (`ObjTy`); and the
  symbols it refers to are ones the unit uses (`C.usedSyms`);
* the judgement's environment is a function's (`Setting`).

The result, `Res`, is `Typed`'s fact of the expression as a value (an
rvalue: `Typed.expr`) or as a designator (an lvalue: `Typed.lvalue`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy checkExpr checkNode compExpr compNode)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne reject_append_ne')

/-- No two composite types of the unit are compatible by
`Compatible.linkedTag` (lean-c-frontend#495): its table lists no linked
forward entry (`Slice.checkIncomplete`, `check_linkedForwardAt`), so two
composite types are compatible only as the same entry. -/
def NoLinked (P : Program) : Prop := ∀ i j, P.linkedTagCompat i j = false

theorem noLinked_of {P : Program} (h : ∀ e ∈ P.composites.toList, e.linkedForward = #[]) : NoLinked P := by
  intro i j
  unfold Program.linkedTagCompat
  split
  · rename_i c d hc hd
    rw [h c (Array.mem_toList_iff.2 (Array.mem_of_getElem? hc)), h d (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))]
    simp
  · rfl

/-- The judgement's environment `Γ` is that of a function of the unit
`X.P`, with the objects `X.vars`, for x86-64 Linux. -/
structure Setting (Γ : Check.Env) (X : Typed.Ctx) : Prop where
  target : Γ.target = Target.x86_64_linux
  prog : Γ.prog = X.P
  vars : Γ.vars = X.vars
  /-- The unit's functions have distinct symbols (`WellTyped.symbolsUnique`). -/
  funSyms : (X.P.functions.toList.map (·.symbol)).Nodup
  /-- The functions and objects the unit uses pass the slice's checks
  (`Slice.check`, `SliceRefs.used_refs`). -/
  funChecked : ∀ d ∈ X.P.functions.toList, d.symbol ∈ C.usedSyms X.P →
    (Slice.checkFunction d true).rejections.isEmpty = true
  globalChecked : ∀ g ∈ X.P.globals.toList, g.symbol ∈ C.usedSyms X.P →
    (Slice.checkGlobal g true).rejections.isEmpty = true
  /-- The unit's string literals are as the compiler emits them
  (`Slice.checkStrings`). -/
  strs : Slice.stringsOk X.P = true
  /-- No linked forward entry (`NoLinked`). -/
  noLinked : NoLinked X.P

/-- The slice's checks of an expression find nothing; `d` says that its
value is discarded (`Slice.checkExpr`). -/
structure SOk (X : Typed.Ctx) (e : Expr) (d : Bool := false) : Prop where
  check : (checkExpr e d true).rejections.isEmpty = true
  comp : (compExpr X.P.composites X.P.functions e).rejections.isEmpty = true
  /-- The symbols it refers to are the unit's used ones: it is part of a
  definition of the unit (`C.usedSyms`). -/
  refs : ∀ s ∈ C.exprRefs e, s ∈ C.usedSyms X.P

/-- The slice's checks of an operand of `e`, from `e`'s. -/
theorem SOk.child {X : Typed.Ctx} {e x : Expr} {d d' : Bool} (hs : SOk X e d)
    (hc : (checkExpr x d' true).rejections.isEmpty = true) (hm : (compExpr X.P.composites X.P.functions x).rejections.isEmpty = true)
    (hsub : ∀ s ∈ C.exprRefs x, s ∈ C.exprRefs e) : SOk X x d' :=
  ⟨hc, hm, fun s h => hs.refs s (hsub s h)⟩

/-- The composite pass of an expression has no rejections only if that of
its node has none (`Slice.compExpr`). -/
theorem compNode_of {cs : Array Composite} {fs : Array FunctionDecl} {n : ExprNode} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} (h : (compExpr cs fs (.mk n ty c loc)).rejections.isEmpty = true) :
    (compNode cs fs loc n).rejections.isEmpty = true := by
  simpa only [compExpr] using h

/-- An object type of the slice: a scalar, structure or union, or an
array of either, or a floating type of the floats slice
(`Slice.checkObjTy` with `floats`), or the type of a global declared as
an array of unknown length (`Slice.QualType.incArrElem?`,
`Slice.checkDesigTy`; #1207). -/
def ObjTy (q : QualType) : Prop :=
  (Slice.QualType.object? q).isSome = true ∨ (Slice.QualType.compObject? q).isSome = true ∨
    (Slice.QualType.flt? q).isSome = true ∨ (Slice.QualType.incArrElem? q).isSome = true

/-- `Typed`'s fact of an expression: as a value, `Typed.expr`, of a slice
type or `void`; as a designator, `Typed.lvalue`, of an object type of
the slice. -/
def Res (X : Typed.Ctx) (e : Expr) : Prop :=
  (e.cat = .rvalue → Typed.expr X e true = true ∧ ValTy e.ty) ∧
    (e.cat = .lvalue → Typed.lvalue X e true = true ∧ ObjTy e.ty)

/-! ### Types of the slice -/

theorem object_quals {q : QualType} (h : (Slice.QualType.object? q).isSome = true) :
    Slice.sliceQuals q.quals = true := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case array e len =>
    cases len
    case fixed n =>
      -- An array of `float` or `double` (#869) has its own case.
      obtain ⟨et, eq, ew⟩ := e
      simp only [QualType.quals]
      cases et
      case float fk =>
        cases fk <;> simp only [Slice.QualType.object?] at h <;> split at h <;> simp_all
      all_goals simp only [Slice.QualType.object?] at h; split at h <;> simp_all
    all_goals exact slice_quals' (by simpa [Slice.QualType.object?] using h)
  all_goals exact slice_quals' (by simpa [Slice.QualType.object?] using h)

theorem compObject_quals {q : QualType} (h : (Slice.QualType.compObject? q).isSome = true) :
    Slice.sliceQuals q.quals = true := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case composite c =>
    simp only [Slice.QualType.compObject?, QualType.quals] at h ⊢
    split at h
    · rename_i hc; exact hc
    · cases h
  case array e len =>
    obtain ⟨et, eq, ew⟩ := e
    cases et <;> cases len <;> simp only [Slice.QualType.compObject?, QualType.quals, Option.isSome_none,
      Bool.false_eq_true] at h ⊢
    split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
    · cases h
  all_goals simp [Slice.QualType.compObject?] at h

theorem incArr_quals {q : QualType} (h : (Slice.QualType.incArrElem? q).isSome = true) :
    Slice.sliceQuals q.quals = true := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case array e len =>
    cases len <;> simp only [Slice.QualType.incArrElem?, Option.isSome_none, Bool.false_eq_true] at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1
    · cases h
  all_goals simp [Slice.QualType.incArrElem?] at h

theorem ObjTy.quals {q : QualType} (h : ObjTy q) : Slice.sliceQuals q.quals = true :=
  h.elim object_quals fun h => h.elim compObject_quals fun h => h.elim flt_quals incArr_quals

theorem checkObjTy_ok {loc : SrcPos} {w : String} {q : QualType}
    (h : (Slice.checkObjTy loc w q true).rejections.isEmpty = true) : ObjTy q := by
  unfold Slice.checkObjTy at h
  unfold ObjTy
  cases ho : Slice.QualType.object? q <;> cases hc : Slice.QualType.compObject? q <;>
    cases hf : Slice.CType.fnPtrHeld q.ty <;> cases hf' : Slice.QualType.flt? q <;> simp_all [reject_ne]

theorem checkDesigTy_ok {loc : SrcPos} {w : String} {n : ExprNode} {q : QualType}
    (h : (Slice.checkDesigTy loc w n q true).rejections.isEmpty = true) : ObjTy q := by
  unfold Slice.checkDesigTy at h
  split at h
  · rename_i hi; exact .inr (.inr (.inr (by rw [hi]; rfl)))
  · exact checkObjTy_ok h

/-- `Slice.checkGlobal`'s type check: an object type of the slice, or a
declaration's array of unknown size of one (#1207). -/
theorem globalTy_ok {loc : SrcPos} {w : String} {b : Bool} {q : QualType}
    (h : (if (b && (Slice.QualType.incArrElem? q).isSome) = true then Slice.ok
      else Slice.checkObjTy loc w q true).rejections.isEmpty = true) : ObjTy q := by
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc; exact .inr (.inr (.inr hc.2))
  · exact checkObjTy_ok h

/-- A slice type of an integer type is that integer type. -/
theorem slice_int {q : QualType} {k : IntKind} {P : Program} (h : (Slice.QualType.slice? q).isSome = true)
    (hk : Check.intKindOf P q.ty = some k) : Slice.QualType.slice? q = some (.int k) := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
  rcases Lower.ctype_slice ht with ⟨k', -, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · simp only [QualType.ty, Check.intKindOf, Option.some.injEq] at hk; subst hk; exact hτ
  · simp [QualType.ty, Check.intKindOf] at hk

theorem isIntTy_of {q : QualType} {P : Program} (h : ValTy q) (hk : Check.isIntegerTy P q.ty = true) :
    Typed.qIsIntTy q = true := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  rcases h with h | h | h
  · rw [(void_quals h).2] at hk; simp [Check.intKindOf] at hk
  · simp [Typed.qIsIntTy, slice_int h hk]
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h
    rw [(flt_parts hk').2.1] at hk; simp [Check.intKindOf] at hk

/-- A pointer of a slice type: an object pointer or a pointer to a
function. -/
theorem ptr_of {q : QualType} (h : ValTy q) (hp : Check.isPointerTy q.ty = true) :
    ∃ τ, Slice.QualType.slice? q = some (.ptr τ) := by
  rcases h with h | h | h
  · rw [(void_quals h).2] at hp; cases hp
  rotate_left
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h
    rw [(flt_parts hk').2.1] at hp; cases hp
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
    rcases Lower.ctype_slice ht with ⟨k', -, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
    · cases hp
    · exact ⟨τ', hτ⟩

theorem isPtr_of {q : QualType} (h : ValTy q) (hp : Check.isPointerTy q.ty = true)
    (hnf : ∀ r ps, Slice.QualType.slice? q ≠ some (.ptr (.fn r ps))) : Typed.qIsPtr q = true := by
  obtain ⟨τ, hτ⟩ := ptr_of h hp
  cases τ with
  | fn r ps => exact absurd hτ (hnf r ps)
  | _ => simp [Typed.qIsPtr, hτ]

/-- A pointer of a slice type is an object pointer or a pointer to a
function. -/
theorem isPtrFn_of {q : QualType} (h : ValTy q) (hp : Check.isPointerTy q.ty = true) :
    (Typed.qIsPtr q || Typed.qIsFnPtr q) = true := by
  obtain ⟨τ, hτ⟩ := ptr_of h hp
  cases τ <;> simp [Typed.qIsPtr, Typed.qIsFnPtr, hτ, Slice.Ty.isFnPtr]

/-- A scalar value: of a slice type or, with `floats`, of a floating type. -/
theorem isScalarF_of {q : QualType} {T : Target} {P : Program} (h : ValTy q) (hs : Check.isScalarTy T P q.ty = true) :
    ((Slice.QualType.slice? q).isSome || (Slice.QualType.flt? q).isSome) = true := by
  rcases h with h | h | h
  · rw [(void_quals h).2] at hs
    simp [Check.isScalarTy, Check.isArithTy, Check.isRealTy, Check.isIntegerTy, Check.intKindOf,
      Check.isComplexTy] at hs
  · simp [h]
  · simp [h]

/-- A scalar value that is not floating has a slice type. -/
theorem isScalar_of {q : QualType} {T : Target} {P : Program} (h : ValTy q) (hs : Check.isScalarTy T P q.ty = true)
    (hf : (Slice.QualType.flt? q).isSome = false) : (Slice.QualType.slice? q).isSome = true := by
  have := isScalarF_of h hs
  simp only [hf, Bool.or_false] at this
  exact this

/-! ### The slice's checks of an expression -/

/-- A guard of the slice's checks that finds nothing holds. -/
theorem ite_ok {b : Bool} {id : String} {loc : SrcPos} {msg : String}
    (h : (if b = true then Slice.ok else Slice.reject id loc msg).rejections.isEmpty = true) : b = true := by
  cases b
  · simp [reject_ne] at h
  · rfl

/-- `ite_ok` with an else branch that rejects either way. -/
theorem ite_ok_ite {b c : Bool} {id id' : String} {loc loc' : SrcPos} {msg msg' : String}
    (h : (if b = true then Slice.ok else if c = true then Slice.reject id loc msg
      else Slice.reject id' loc' msg').rejections.isEmpty = true) : b = true := by
  cases b
  · cases c <;> simp [reject_ne] at h
  · rfl

/-- A designator: the forms that `checkExpr` checks against the object
types. -/
def Desig : ExprNode → Prop
  | .var _ | .deref .. | .member .. | .stringLit _ => True
  | _ => False

/-- `__builtin_memcpy`, the one node `Slice.checkExpr` admits only where
its value is discarded. -/
def isMemcpyNode : ExprNode → Bool
  | .builtin .memcpy .. => true
  | _ => false

/-- Whether its value is discarded does not change the checks of a node
other than `__builtin_memcpy` and a structure assignment
(`Slice.isAggAssign`). -/
theorem checkExpr_disc {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} (d : Bool)
    (hn : isMemcpyNode n = false) (ha : Slice.isAggAssign ty n = false) :
    checkExpr (.mk n ty c loc) d true = checkExpr (.mk n ty c loc) false true := by
  cases d
  · rfl
  · cases n
    case builtin b args nm fe =>
      cases b
      all_goals first | rfl | simp [isMemcpyNode] at hn
    case assign l r => simp only [checkExpr, ha]; rfl
    all_goals rfl

/-- The checks of a node other than `__builtin_memcpy` and a structure
assignment whose value is discarded are its checks. -/
theorem SOk.undisc {X : Typed.Ctx} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d : Bool}
    (hs : SOk X (.mk n ty c loc) d) (hn : isMemcpyNode n = false) (ha : Slice.isAggAssign ty n = false := by rfl) :
    SOk X (.mk n ty c loc) :=
  ⟨checkExpr_disc d hn ha ▸ hs.check, hs.comp, hs.refs⟩

/-- The slice admits `__builtin_memcpy` only where its value is discarded. -/
theorem SOk.not_memcpy {X : Typed.Ctx} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (hs : SOk X (.mk n ty c loc)) : isMemcpyNode n = false := by
  have h := hs.check
  cases n
  case builtin b args nm fe =>
    cases b
    case memcpy =>
      unfold checkExpr at h
      split at h
      · rename_i heq; cases heq
      split at h <;> simp [reject_ne, reject_append_ne'] at h
    all_goals rfl
  all_goals rfl

/-- The form of an expression the slice's checks admit is in the slice,
whether or not its value is discarded, unless it is a floating constant
(which `checkExpr` with `floats` checks first). -/
theorem forbidden_none {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d : Bool}
    (h : (checkExpr (.mk n ty c loc) d true).rejections.isEmpty = true)
    (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    Slice.ExprNode.forbidden? n = none := by
  unfold checkExpr at h
  split at h
  · exact absurd rfl (hn _)
  cases hf : Slice.ExprNode.forbidden? n with
  | some r => rw [hf] at h; simp [reject_append_ne'] at h
  | none => rfl

/-- The right operand's check of a comparison the slice admits
(`Slice.checkCmpR`). -/
theorem cmpR_ok {loc : SrcPos} {a b : Expr} {r : Slice.Result}
    (h : (Slice.checkCmpR loc a b r).rejections.isEmpty = true) : r.rejections.isEmpty = true := by
  unfold Slice.checkCmpR at h
  split at h
  · simp [reject_ne] at h
  · exact h

/-- **What `checkExpr` says of one node** other than a floating constant:
its form is in the slice, its operands' checks (`checkNode`) find
nothing, and it has a slice type, a floating type or `void`, or, a
designator, an object type of the slice. -/
theorem checkExpr_mk {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (h : (checkExpr (.mk n ty c loc) false true).rejections.isEmpty = true)
    (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    Slice.ExprNode.forbidden? n = none ∧ (checkNode loc ty n true).rejections.isEmpty = true ∧
      ((Desig n ∧ ObjTy ty) ∨ (¬ Desig n ∧ ValTy ty)) := by
  have hf0 := forbidden_none h hn
  unfold checkExpr at h
  split at h
  · exact absurd rfl (hn _)
  rw [hf0] at h
  simp only at h
  split at h
  all_goals first
    | (simp [reject_ne] at h; done)
    | (rw [rej_append, isEmpty_append] at h
       exact ⟨hf0, h.2, .inl ⟨trivial, checkDesigTy_ok h.1⟩⟩)
    | (split at h
       · rename_i hv
         refine ⟨hf0, h, .inr ⟨fun hd => ?_, ?_⟩⟩
         · unfold Desig at hd; split at hd <;> simp_all
         simp only [Bool.or_eq_true] at hv
         exact hv.elim (fun h => h.elim .inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h))
       · split at h
         · simp [reject_ne] at h
         · rw [rej_append, isEmpty_append] at h
           replace h := h.1
           unfold Slice.checkTy at h
           split at h
           · exfalso; simp_all
           · split at h
             · simp [reject_ne] at h
             split at h
             · split at h
               · exfalso; simp_all
               · simp [reject_ne] at h
             · simp [reject_ne] at h)

end VerifiedCC.Proof.WellTyped

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy)

/-! ### `Typed`'s type predicates from the judgement's -/

theorem slice_void {q : QualType} (hv : q.ty = .void) : Slice.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hv; subst hv
  simp [Slice.QualType.slice?, Slice.CType.slice?]

theorem flt_of_ty {q : QualType} (h : ∀ k, q.ty ≠ .float k) : (Slice.QualType.flt? q).isSome = false := by
  rw [flt_none h]; rfl

theorem ValTy.void {q : QualType} (h : ValTy q) (hv : q.ty = .void) : isVoidTy q = true := by
  rcases h with h | h | h
  · exact h
  · rw [slice_void hv] at h; cases h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    rw [(flt_parts hk).2.1] at hv; cases hv

/-- A value type other than `void` and the floating types is a slice type. -/
theorem ValTy.slice {q : QualType} (h : ValTy q) (hv : q.ty ≠ .void) (hf : (Slice.QualType.flt? q).isSome = false) :
    (Slice.QualType.slice? q).isSome = true := by
  rcases h with h | h | h
  · exact absurd (void_quals h).2 hv
  · exact h
  · rw [hf] at h; cases h

theorem erase_eq_void {t : CType} (h : t.erase = .void) : t = .void := by
  cases t <;> simp_all [CType.erase]

theorem isPointerTy_erase (t : CType) : Check.isPointerTy t.erase = Check.isPointerTy t := by
  cases t <;> rfl

theorem ValTy.slice_eq {a b : QualType} (ha : ValTy a) (hb : ValTy b) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.slice? a = Slice.QualType.slice? b :=
  slice_eq_of_erase ha.quals hb.quals h

theorem slice_int_of {q : QualType} {k : IntKind} {P : Program} (h : ValTy q) (hk : Check.intKindOf P q.ty = some k) :
    Slice.QualType.slice? q = some (.int k) := by
  refine slice_int (h.slice (fun hv => ?_) (flt_of_ty fun k' hf => ?_)) hk
  · rw [hv] at hk; cases hk
  · rw [hf] at hk; simp [Check.intKindOf] at hk

theorem slice_ty_eq {q : QualType} {k : IntKind} (h : Slice.QualType.slice? q = some (.int k)) : q.ty = .int k := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k', -, rfl, h'⟩ | ⟨q', τ', rfl, h'⟩
  · cases h'; rfl
  · cases h'

theorem slice_ptr_ty {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some (.ptr τ)) :
    ∃ p, q.ty = .pointer p := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k', -, rfl, h'⟩ | ⟨q', τ', rfl, h'⟩
  · cases h'
  · exact ⟨q', rfl⟩

/-- The arithmetic of the slice (`Slice.intKind`) is never `_Bool`'s. -/
theorem intKind_not_bool {k : ArithKind} (hk : Slice.intKind k = true)
    (h : k = (if Target.x86_64_linux.isSigned .bool then ArithKind.signed (Target.x86_64_linux.intWidth .bool)
      else .unsigned (Target.x86_64_linux.intWidth .bool))) : False := by
  subst h; simp [Target.isSigned, Target.intWidth, Slice.intKind] at hk

/-- **The kind of an operation** in an integer type of the slice, from the
judgement's `arithKindOf`, is `Typed.arithOk`'s. -/
theorem arithOk_of {q : QualType} {k : ArithKind} {k' : IntKind} {P : Program}
    (hq : Slice.QualType.slice? q = some (.int k')) (ha : Check.arithKindOf Target.x86_64_linux P q.ty = some k)
    (hk : Slice.intKind k = true) : Typed.arithOk k (Slice.QualType.slice? q) = true := by
  rw [slice_ty_eq hq] at ha
  simp only [Check.arithKindOf, Check.intKindOf, Option.map_some, Option.some.injEq] at ha
  rw [hq]
  have hb : k' ≠ .bool := by
    intro hb; subst hb; exact intKind_not_bool hk ha.symm
  simp only [Typed.arithOk, Typed.kindOf, Bool.and_eq_true]
  refine ⟨?_, decide_eq_true ha.symm⟩
  cases k' <;> first | rfl | exact absurd rfl hb

theorem isIntTy_of_slice {q : QualType} {k : IntKind} (hq : Slice.QualType.slice? q = some (.int k)) :
    Typed.qIsIntTy q = true := by simp [Typed.qIsIntTy, hq]

theorem isPtr_of_slice {q : QualType} {τ : Ty} (hq : Slice.QualType.slice? q = some (.ptr τ))
    (hnf : ∀ r ps, τ ≠ .fn r ps) : Typed.qIsPtr q = true := by
  cases τ with
  | fn r ps => exact absurd rfl (hnf r ps)
  | _ => simp [Typed.qIsPtr, hq]

/-- The shapes of a slice type or `void`. -/
theorem ValTy.cases {q : QualType} (h : ValTy q) :
    q.ty = .void ∨ (∃ k, q.ty = .int k ∧ Slice.QualType.slice? q = some (.int k)) ∨
      (∃ p τ, q.ty = .pointer p ∧ Slice.QualType.slice? q = some (.ptr τ)) ∨
      ∃ k, q.ty = .float k ∧ Slice.QualType.flt? q = some k ∧ Slice.QualType.slice? q = none := by
  rcases h with h | h | h
  · exact .inl (void_quals h).2
  rotate_left
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have hp := flt_parts hk
    refine .inr (.inr (.inr ⟨k, hp.2.1, hk, ?_⟩))
    obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at hp
    rw [hp.2.1]; simp [Slice.QualType.slice?, Slice.CType.slice?]
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
    rcases Lower.ctype_slice ht with ⟨k, -, rfl, rfl⟩ | ⟨p, τ', rfl, rfl⟩
    · exact .inr (.inl ⟨k, rfl, hτ⟩)
    · exact .inr (.inr (.inl ⟨p, τ', rfl, hτ⟩))

theorem declLinkage_of_global {P : Program} {g : GlobalVar} {s : String} (hg : g ∈ P.globals.toList)
    (hs : g.symbol = s) : (C.declLinkage P s).isSome = true := by
  unfold C.declLinkage
  cases h : P.globals.toList.find? (·.symbol == s) with
  | some _ => rfl
  | none => exact absurd (by simp [hs]) (List.find?_eq_none.1 h g hg)

theorem declLinkage_of_fun {P : Program} {f : FunctionDecl} {s : String} (hf : f ∈ P.functions.toList)
    (hs : f.symbol = s) : (C.declLinkage P s).isSome = true := by
  unfold C.declLinkage
  cases h : P.globals.toList.find? (·.symbol == s) with
  | some _ => rfl
  | none =>
    simp only [Option.isSome_map]
    exact List.find?_isSome.2 ⟨f, hf, by simp [hs]⟩

end VerifiedCC.Proof.WellTyped
