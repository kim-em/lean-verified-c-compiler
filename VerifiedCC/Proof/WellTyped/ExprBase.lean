/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Types
import VerifiedCC.Frontend.ElemFacts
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
rvalue: `Typed.expr`) or as a designator (an lvalue: `Typed.lvalue`), at
either flag `vol` (`Res vo`). The two views (`slice?`, `sliceV?`) agree
on the `ValTy` and `ObjTy` types the proof meets (`ValTy.sliceV`,
`ObjTy.sliceV`), and `vo_simp` uses that to turn the facts it rewrites at
`vo` into those at `vol := false`.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy checkExpr checkNode compExpr compNode)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne reject_append_ne')

/-- No two composite types of the unit are compatible by
`Compatible.linkedTag` (lean-c-frontend#495, #619): no two entries are
related by `Program.linkedTagCompat`, so two composite types are
compatible only as the same entry. The intake gives it
(`noLinked_of`): its table lists no linked forward entry and no linked
compatible entry (`Slice.checkIncomplete`, `check_linkedForwardAt`,
`check_linkedCompatibleAt`). -/
def NoLinked (P : Program) : Prop := ∀ i j, P.linkedTagCompat i j = false

theorem noLinked_of {P : Program} (h : ∀ e ∈ P.composites.toList, e.linkedForward = #[])
    (h' : ∀ e ∈ P.composites.toList, e.linkedCompatible = #[]) : NoLinked P := by
  intro i j
  unfold Program.linkedTagCompat linkedRel
  split
  · rename_i c d hc hd
    have mc := Array.mem_toList_iff.2 (Array.mem_of_getElem? hc)
    have md := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
    rw [h c mc, h d md, h' c mc, h' d md]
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
    (Slice.checkFunction X.P.enums d true (Slice.retMemDefOk X.P d)).rejections.isEmpty = true
  globalChecked : ∀ g ∈ X.P.globals.toList, g.symbol ∈ C.usedSyms X.P →
    (Slice.checkGlobal X.P.enums g true).rejections.isEmpty = true
  /-- The unit's string literals are as the compiler emits them
  (`Slice.checkStrings`). -/
  strs : Slice.stringsOk X.P = true
  /-- No two composite entries related by `Program.linkedTagCompat`
  (`NoLinked`; the intake gives it through `check_linkedForwardAt` and
  `check_linkedCompatibleAt`). -/
  noLinked : NoLinked X.P

/-- The checks of `va_start`, `va_end` and `va_arg` (`Slice.vaExpr`) find
nothing in the expression, at the root or not (varargs PR 2: `va_arg`'s
type, `Slice.vaArgAt`, is checked there, not by `checkExpr`). -/
def VaOk (X : Typed.Ctx) (e : Expr) : Prop := ∃ r, (Slice.vaExpr X.P.composites X.P.enums r e).rejections.isEmpty = true

/-- `VaOk` of an operand from its node's: `Slice.vaNode` checks each
operand, not at the root. -/
macro "va_sub " h:term : tactic => `(tactic| (
  obtain ⟨_, hva⟩ := ($h : VaOk _ _)
  exact ⟨false, by
    simp only [Slice.vaExpr, Slice.vaNode, Slice.vaArgs, Slice.vaList, Slice.vaOpt, rej_append,
      isEmpty_append] at hva
    simp [hva]⟩))

/-- `va_sub` from an `SOk`. -/
macro "va_kid " h:term : tactic => `(tactic| va_sub ($h).va)

/-- `VaOk` of a list's member. -/
theorem vaList_mem {cs : Array Composite} {en : Array EnumInfo} : ∀ {es : List Expr} {a : Expr},
    (Slice.vaList cs en es).rejections.isEmpty = true → a ∈ es → (Slice.vaExpr cs en false a).rejections.isEmpty = true
  | e :: es, a, h, hm => by
    simp only [Slice.vaList, rej_append, isEmpty_append] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact vaList_mem h.2 hm

/-- `VaOk` of a call's argument. -/
theorem VaOk.callArg {X : Typed.Ctx} {f : Expr} {args : Array Expr} {g : FunType} {gen : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos} (h : VaOk X (.mk (.call f args g gen) ty c loc)) {a : Expr} (ha : a ∈ args.toList) :
    VaOk X a := by
  obtain ⟨r, h⟩ := h
  obtain ⟨es⟩ := args
  simp only [Slice.vaExpr, Slice.vaNode, Slice.vaArgs, rej_append, isEmpty_append] at h
  exact ⟨false, vaList_mem h.2.2 ha⟩

/-- `VaOk` of a builtin's argument. -/
theorem VaOk.builtinArg {X : Typed.Ctx} {b : Builtin} {args : Array Expr} {nm : String} {fe : Bool} {ty : QualType}
    {c : ValueCat} {loc : SrcPos} (h : VaOk X (.mk (.builtin b args nm fe) ty c loc)) {a : Expr} (ha : a ∈ args.toList) :
    VaOk X a := by
  obtain ⟨r, h⟩ := h
  obtain ⟨es⟩ := args
  simp only [Slice.vaExpr, Slice.vaNode, Slice.vaArgs, rej_append, isEmpty_append] at h
  exact ⟨false, vaList_mem h.2.2 ha⟩

/-- The slice's checks of an expression find nothing; `d` says that its
value is discarded (`Slice.checkExpr`). -/
structure SOk (X : Typed.Ctx) (e : Expr) (d : Bool := false) : Prop where
  /-- At some `rd` (`Slice.checkExpr`'s read-in-place flag: false for a
  full expression, set for an lvalue conversion's operand, which
  `SOk.child` passes on). -/
  checkRd : ∃ rd, (checkExpr X.P.enums e d true rd).rejections.isEmpty = true
  comp : (compExpr X.P.composites X.P.enums X.P.functions e).rejections.isEmpty = true
  /-- The symbols it refers to are the unit's used ones: it is part of a
  definition of the unit (`C.usedSyms`). -/
  refs : ∀ s ∈ C.exprRefs e, s ∈ C.usedSyms X.P
  /-- The checks of `va_start`, `va_end` and `va_arg` find nothing in it
  (`VaOk`): it is part of a definition's body (`Slice.checkVaUses`). -/
  va : VaOk X e

/-- The slice's checks of an operand of `e`, from `e`'s. -/
theorem SOk.child {X : Typed.Ctx} {e x : Expr} {d d' rd' : Bool} (hs : SOk X e d) (hva : VaOk X x)
    (hc : (checkExpr X.P.enums x d' true rd').rejections.isEmpty = true) (hm : (compExpr X.P.composites X.P.enums X.P.functions x).rejections.isEmpty = true)
    (hsub : ∀ s ∈ C.exprRefs x, s ∈ C.exprRefs e) : SOk X x d' :=
  ⟨⟨rd', hc⟩, hm, fun s h => hs.refs s (hsub s h), hva⟩

/-- A read-in-place flag at which `e`'s check succeeds (`SOk.checkRd`; a chosen witness, not necessarily the flag the enclosing check passed). -/
noncomputable def SOk.rd {X : Typed.Ctx} {e : Expr} {d : Bool} (hs : SOk X e d) : Bool :=
  Classical.choose hs.checkRd

/-- The slice's checks of `e`, at `hs.rd`. -/
theorem SOk.check {X : Typed.Ctx} {e : Expr} {d : Bool} (hs : SOk X e d) :
    (checkExpr X.P.enums e d true hs.rd).rejections.isEmpty = true :=
  Classical.choose_spec hs.checkRd

/-- `SOk` from the checks of a full expression (`rd` false). -/
theorem SOk.of {X : Typed.Ctx} {e : Expr} {d : Bool} (hc : (checkExpr X.P.enums e d true).rejections.isEmpty = true)
    (hm : (compExpr X.P.composites X.P.enums X.P.functions e).rejections.isEmpty = true)
    (hr : ∀ s ∈ C.exprRefs e, s ∈ C.usedSyms X.P) (hva : VaOk X e) : SOk X e d :=
  ⟨⟨false, hc⟩, hm, hr, hva⟩

/-- The composite pass of an expression has no rejections only if that of
its node has none (`Slice.compExpr`). -/
theorem compNode_of {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fs : Array FunctionDecl} {n : ExprNode} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} (h : (compExpr cs es fs (.mk n ty c loc)).rejections.isEmpty = true) :
    (compNode cs es fs loc n).rejections.isEmpty = true := by
  simpa only [compExpr] using h

/-- An object type of the slice: a scalar, structure or union, or an
array of either, or a floating type of the floats slice
(`Slice.checkObjTy` with `floats`). -/
def ObjTy (es : Array EnumInfo) (q : QualType) : Prop :=
  (Slice.QualType.object? es q).isSome = true ∨ (Slice.QualType.compObject? q).isSome = true ∨
    (Slice.QualType.flt? q).isSome = true

/-! ### The volatile objects and values (volatile part (c))

The object and value types of the invariant at the flag `vo`: those of
the slice (`ObjTy`, `ValTy`), and with `vo`, the volatile objects of the
slice (`volObjTy`, with a volatile part) and the pointers to volatile
(`VolPtrTy`, #1190 (a)): addresses, stored and passed values, call
results, an array's decay and pointer arithmetic. The slice admits them
(`Slice.volObjTy`, `Slice.QualType.sliceP?`); an operand its volatile
check asks free of volatile parts (`freeOps`) has the strict facts
(`Res.strictIn`) when its type is no `ScalV` one (`¬ ScalV e.ty`): a
`volatile int *` operand passes the check and is a `ScalV` value. -/

/-- The object shapes the volatile slice admits (`Slice.volObjTy`), with
`volatile` permitted but not required: an integer type of the slice
other than `_Bool`, or an array of a fixed, positive length of them (of
no `_Bool` either). `ObjTyV`'s second disjunct separately requires a
volatile part (`C.hasVolatile`). -/
abbrev volObjTy (q : QualType) : Bool := Slice.volObjTy q

/-- A pointer to volatile of the slice (#1190 (a), `Lower.volPtrG`): a
pointer, with the slice's qualifiers, to a volatile object of the slice,
to `volatile void`, or to such a pointer, at any depth (`volatile int *`,
`volatile int **`). -/
def VolPtrTy (q : QualType) : Prop := Lower.volPtrG q = true

/-- A pointer to a function that `sliceV?` admits and `slice?` does not:
one whose signature has a pointer to volatile (#1190 (a)). -/
def FnPtrV (es : Array EnumInfo) (q : QualType) : Prop :=
  Slice.CType.isFnPtr q.ty = true ∧ (Slice.QualType.sliceV? es q).isSome = true ∧ Slice.QualType.slice? es q = none

/-- The scalars of the invariant at `true` that are of no slice type: the
pointers to volatile and the pointers to functions over them. -/
def ScalV (es : Array EnumInfo) (q : QualType) : Prop := VolPtrTy q ∨ FnPtrV es q

/-- The object types of the invariant at `vo`. -/
def ObjTyV (es : Array EnumInfo) (vo : Bool) (q : QualType) : Prop :=
  ObjTy es q ∨ (vo = true ∧ C.hasVolatile q = true ∧ volObjTy q = true) ∨ (vo = true ∧ ScalV es q)

/-- The value types of the invariant at `vo`. -/
def ValTyV (es : Array EnumInfo) (vo : Bool) (q : QualType) : Prop :=
  ValTy es q ∨ (vo = true ∧ ScalV es q)

theorem ObjTy.objTyV {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ObjTy es q) : ObjTyV es vo q := .inl h

theorem ValTy.valTyV {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ValTy es q) : ValTyV es vo q := .inl h

/-- **An object type of the invariant with no volatile part that is no
scalar of `ScalV` is one of the slice.** -/
theorem ObjTyV.strict {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ObjTyV es vo q) (hv : C.hasVolatile q = false)
    (hp : ¬ ScalV es q) : ObjTy es q := by
  rcases h with h | ⟨_, h', _⟩ | ⟨_, h'⟩
  · exact h
  · rw [hv] at h'; cases h'
  · exact absurd h' hp

/-- **A value type of the invariant that is no scalar of `ScalV` is one
of the slice.** -/
theorem ValTyV.strict {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ValTyV es vo q) (hv : ¬ ScalV es q) : ValTy es q :=
  h.resolve_right fun ⟨_, h'⟩ => hv h'

/-- `Typed`'s fact of an expression, at the flag `vo` (`Typed`'s `vol`):
as a value, `Typed.expr`, of a value type of the invariant (`ValTyV`);
as a designator, `Typed.lvalue`, of an object type of the invariant
(`ObjTyV`). -/
def Res (vo : Bool) (X : Typed.Ctx) (e : Expr) : Prop :=
  (e.cat = .rvalue → Typed.expr X e true false vo = true ∧ ValTyV X.P.enums vo e.ty) ∧
    (e.cat = .lvalue → Typed.lvalue X e true false vo = true ∧ ObjTyV X.P.enums vo e.ty)

/-- `Res` with the strict types of the slice (`ValTy`, `ObjTy`): what a
node proof uses when it needs strict type facts of an operand
(`Res.strict`). -/
def ResS (vo : Bool) (X : Typed.Ctx) (e : Expr) : Prop :=
  (e.cat = .rvalue → Typed.expr X e true false vo = true ∧ ValTy X.P.enums e.ty) ∧
    (e.cat = .lvalue → Typed.lvalue X e true false vo = true ∧ ObjTy X.P.enums e.ty)

/-- **`Res` of an expression whose type has no volatile part and is no
scalar of `ScalV`** is `ResS`. -/
theorem Res.strict {vo : Bool} {X : Typed.Ctx} {e : Expr} (h : Res vo X e) (hn : C.hasVolatile e.ty = false)
    (hp : ¬ ScalV X.P.enums e.ty) : ResS vo X e :=
  ⟨fun hc => ⟨(h.1 hc).1, (h.1 hc).2.strict hp⟩, fun hc => ⟨(h.2 hc).1, (h.2 hc).2.strict hn hp⟩⟩

/-! ### Types of the slice -/

theorem object_quals {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.object? es q).isSome = true) :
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
  obtain ⟨⟨c, n⟩, h⟩ := Option.isSome_iff_exists.1 h
  rcases Slice.compObject_cases h with ⟨-, hq, -⟩ | ⟨-, -, -, -, hq, -⟩ <;> exact hq

/-- A structure or union object of the slice, or an array of them to any
depth, has no volatile qualifier on it or on its arrays' elements. -/
theorem compObject_hasVolatile : ∀ {q : QualType} {c n : Nat},
    Slice.QualType.compObject? q = some (c, n) → C.hasVolatile q = false
  | .mk t qs w, c, n, h => by
    rcases Slice.compObject_cases h with ⟨h1, hq, -⟩ | ⟨e, k, m, h1, hq, -, he, -⟩
    · simp only [QualType.ty] at h1; subst h1
      simp only [QualType.quals] at hq
      simp [C.hasVolatile, sliceQuals_vol hq]
    · simp only [QualType.ty] at h1; subst h1
      simp only [QualType.quals] at hq
      have := compObject_hasVolatile he
      simp [C.hasVolatile, sliceQuals_vol hq, this]
termination_by q => sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem ObjTy.quals {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) : Slice.sliceQuals q.quals = true :=
  h.elim object_quals fun h => h.elim compObject_quals flt_quals

/-- **The two views agree on an object type of the slice**: `sliceV? q =
slice? q`, `some` on the slice's integer and pointer object types, `none`
on an array, a structure or union and a floating type. -/
theorem ObjTy.sliceV {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q := by
  obtain ⟨t, qs, w⟩ := q
  apply sliceV_eq
  rcases h with h | h | h
  · cases t
    case array e n => exact .inr ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    all_goals exact .inl (by simpa [Slice.QualType.object?] using h)
  · refine .inr ⟨fun k hk => ?_, fun e he => ?_, fun p hp => ?_⟩
    · simp only [QualType.ty] at hk; subst hk; simp [Slice.QualType.compObject?] at h
    · simp only [QualType.ty] at he; subst he; simp [Slice.QualType.compObject?] at h
    · simp only [QualType.ty] at hp; subst hp; simp [Slice.QualType.compObject?] at h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have hv := (flt_parts hk).2.1
    simp only [QualType.ty] at hv; subst hv
    exact .inr ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem ObjTy.sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ObjTy es q) :
    Slice.QualType.sliceAt? es vo q = Slice.QualType.slice? es q := sliceAt_eq h.sliceV

/-! ### No volatile part

`C.hasVolatile q` is `false` (`q` is not volatile-qualified, nor, for an
array, its elements, C17 6.7.3p10) when `q` has a slice type
(`slice_hasVolatile`), an element type (`elem_hasVolatile`), an object
type (`object_hasVolatile`, `ObjTy.hasVolatile`), or is the target of a
pointer of a slice type (`ptr_hasVolatile`, `slice_ptr_hasVolatile`).
`C.hasVolatile` does not look into the members of a structure or union;
those are the composite table's checks. -/

theorem slice_hasVolatile {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    C.hasVolatile q = false := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  have hv := Lower.slice_nonvol h
  simp only [QualType.quals] at hv
  rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨p, τ', rfl, -⟩ <;> simp [C.hasVolatile, hv]

theorem elem_hasVolatile {es : Array EnumInfo} : ∀ {q : QualType} {τ : Ty}, Slice.QualType.elem? es q = some τ → C.hasVolatile q = false
  | .mk (.array e (.fixed n)) qs w, τ, h => by
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · rw [Slice.elem_arr_comp] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp [C.hasVolatile, sliceQuals_vol hc.1.1.1, sliceQuals_vol hc.1.1.2]
      · cases h
    rw [Slice.elem_arr hnc] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 h
      simp [C.hasVolatile, sliceQuals_vol hc.1, elem_hasVolatile hσ]
    · cases h
  | .mk (.array e .incomplete) qs w, τ, h | .mk (.array e (.variable _)) qs w, τ, h
  | .mk (.array e .unspecified) qs w, τ, h => by
    simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | .mk (.float .float) qs w, τ, h | .mk (.float .double) qs w, τ, h => by
    simp only [Slice.QualType.elem?] at h
    split at h
    · rename_i hc; simp [C.hasVolatile, sliceQuals_vol hc]
    · cases h
  | .mk (.float .longDouble) qs w, τ, h | .mk .void qs w, τ, h | .mk (.int _) qs w, τ, h
  | .mk (.enum _) qs w, τ, h | .mk (.complex _) qs w, τ, h | .mk (.pointer _) qs w, τ, h
  | .mk (.function _) qs w, τ, h | .mk (.composite _) qs w, τ, h | .mk .nullptr qs w, τ, h
  | .mk (.atomic ..) qs w, τ, h => by
    simp only [Slice.QualType.elem?] at h
    split at h
    · rename_i hc; simp [C.hasVolatile, sliceQuals_vol hc]
    · cases h

/-- The target `p` of a pointer of a slice type has `C.hasVolatile p =
false` (its own qualifiers and its array elements'; not the members of a
structure it names). -/
theorem ptr_hasVolatile {es : Array EnumInfo} {p : QualType} {τ : Ty} (h : Slice.CType.slice? es (.pointer p) = some τ) :
    C.hasVolatile p = false := by
  obtain ⟨t, qs, w⟩ := p
  cases t
  case composite c | void =>
    simp only [Slice.CType.slice?] at h
    split at h
    · rename_i hc; simp [C.hasVolatile, sliceQuals_vol hc]
    · cases h
  case function f =>
    obtain ⟨r, ps, v, pr⟩ := f
    simp only [Slice.CType.slice?] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp [C.hasVolatile, plain_iff.1 hc.1]
    · cases h
  all_goals
    obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 (by simpa only [Slice.CType.slice?] using h)
    exact elem_hasVolatile hσ

/-- `ptr_hasVolatile` through `QualType.slice?`: the immediate target `p`
of a pointer type of the slice has `C.hasVolatile p = false`. -/
theorem slice_ptr_hasVolatile {es : Array EnumInfo} {q p : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ)
    (hp : q.ty = .pointer p) : C.hasVolatile p = false := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  simp only [QualType.ty] at hp; subst hp
  exact ptr_hasVolatile ht

theorem object_hasVolatile {es : Array EnumInfo} : ∀ {q : QualType} {tn : Ty × Nat}, Slice.QualType.object? es q = some tn →
    C.hasVolatile q = false
  | .mk (.array (.mk et eq ew) (.fixed n)) qs w, tn, h => by
    have ih : ∀ tn, Slice.QualType.object? es (.mk et eq ew) = some tn → C.hasVolatile (.mk et eq ew) = false :=
      fun _ h' => object_hasVolatile h'
    have hq : qs.volatile = false :=
      sliceQuals_vol (object_quals (q := .mk (.array (.mk et eq ew) (.fixed n)) qs w) (by rw [h]; rfl))
    have he : C.hasVolatile (.mk et eq ew) = false := by
      cases et
      case float k =>
        cases k
        case longDouble =>
          simp only [Slice.QualType.object?] at h
          split at h
          · obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 h
            exact ih _ hσ
          · cases h
        all_goals
          simp only [Slice.QualType.object?] at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            simp [C.hasVolatile, sliceQuals_vol hc.1.2]
          · cases h
      all_goals
        simp only [Slice.QualType.object?] at h
        split at h
        · obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 h
          exact ih _ hσ
        · cases h
    simp [C.hasVolatile, hq, he]
  | .mk (.array _ .incomplete) _ _, _, h | .mk (.array _ (.variable _)) _ _, _, h
  | .mk (.array _ .unspecified) _ _, _, h => by
    simp [Slice.QualType.object?, Slice.QualType.slice?, Slice.CType.slice?] at h
  | .mk .void _ _, _, h | .mk (.int _) _ _, _, h | .mk (.enum _) _ _, _, h | .mk (.float _) _ _, _, h
  | .mk (.complex _) _ _, _, h | .mk (.pointer _) _ _, _, h | .mk (.function _) _ _, _, h
  | .mk (.composite _) _ _, _, h | .mk .nullptr _ _, _, h | .mk (.atomic ..) _ _, _, h => by
    obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 (by simpa only [Slice.QualType.object?] using h)
    exact slice_hasVolatile hσ

/-- An object type of the slice has `C.hasVolatile q = false` (its own
qualifiers and its array elements'; a structure's members are the
composite table's checks). -/
theorem ObjTy.hasVolatile {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) : C.hasVolatile q = false := by
  obtain ⟨t, qs, w⟩ := q
  have hq : qs.volatile = false := sliceQuals_vol h.quals
  rcases h with h | h | h
  · obtain ⟨tn, htn⟩ := Option.isSome_iff_exists.1 h
    exact object_hasVolatile htn
  · obtain ⟨⟨c, n⟩, hc⟩ := Option.isSome_iff_exists.1 h
    exact compObject_hasVolatile hc
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have := (flt_parts hk).2.1
    simp only [QualType.ty] at this; subst this
    simp [C.hasVolatile, hq]

theorem ValTy.hasVolatile {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : C.hasVolatile q = false := by
  rcases h with h | h | h
  · obtain ⟨hq, ht⟩ := void_quals h
    obtain ⟨t, qs, w⟩ := q
    simp only [QualType.quals, QualType.ty] at hq ht; subst hq ht; rfl
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    exact slice_hasVolatile hτ
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨hq, ht, -⟩ := flt_parts hk
    obtain ⟨t, qs, w⟩ := q
    simp only [QualType.quals, QualType.ty] at hq ht; subst ht
    simp [C.hasVolatile, sliceQuals_vol hq]

/-! ### `Typed`'s facts at `vo` on the types of `vol := false`

Each fact of `Typed` that reads the flag `vol` reads it through the
slice types of some types (`sliceAt? vol`); where the flags agree on
them (`sliceV? q = slice? q`, which `ValTy` and `ObjTy` give), the fact
at any `vo` is the one at `vol := false`. `vo_simp` is the caller's
`simp only` with the scalar rewrites below added (not `funTypeOk_vo`,
whose agreement over the parameters callers give by hand), discharging
the agreements by `vo_disch`; a fact it cannot discharge is left at `vo`. -/

section
variable {vo : Bool}

theorem sliceV_of_eq {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Slice.QualType.sliceV? es q = Slice.QualType.slice? es q := sliceV_of_isSome (by rw [h]; rfl)

/-- The agreement as a rewrite, for `vo_simp` (its premise discharged by
`vo_disch`). -/
theorem sliceV_agree {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Slice.QualType.sliceV? es q = Slice.QualType.slice? es q := h

theorem tyOf_match_vo {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.tyOf.match_1 (fun _ => Option Ty) vo (fun _ => Slice.QualType.slice? es q) (fun _ => Slice.QualType.sliceV? es q) =
      Slice.QualType.slice? es q := by
  cases vo
  · rfl
  · exact h

theorem tyOf_vo {es : Array EnumInfo} {e : Expr} (h : Slice.QualType.sliceV? es e.ty = Slice.QualType.slice? es e.ty) :
    Typed.tyOf es e vo = Typed.tyOf es e := tyOf_match_vo h

theorem isInt_vo {es : Array EnumInfo} {e : Expr} (h : Slice.QualType.sliceV? es e.ty = Slice.QualType.slice? es e.ty) :
    Typed.isInt es e vo = Typed.isInt es e := by simp only [Typed.isInt, tyOf_vo h]

theorem isPtr_vo {es : Array EnumInfo} {e : Expr} (h : Slice.QualType.sliceV? es e.ty = Slice.QualType.slice? es e.ty) :
    Typed.isPtr es e vo = Typed.isPtr es e := by simp only [Typed.isPtr, tyOf_vo h]

theorem isScalar_vo {es : Array EnumInfo} {e : Expr} (h : Slice.QualType.sliceV? es e.ty = Slice.QualType.slice? es e.ty) :
    Typed.isScalar es e vo = Typed.isScalar es e := by simp only [Typed.isScalar, tyOf_vo h]

theorem qIsInt_vo {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.qIsInt es q vo = Typed.qIsInt es q := by
  simp only [Typed.qIsInt, tyOf_match_vo h]

theorem qIsPtr_vo {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.qIsPtr es q vo = Typed.qIsPtr es q := by
  simp only [Typed.qIsPtr, tyOf_match_vo h]

theorem qIsIntTy_vo {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.qIsIntTy es q vo = Typed.qIsIntTy es q := by
  simp only [Typed.qIsIntTy, tyOf_match_vo h]

theorem isIntTy_vo {es : Array EnumInfo} {e : Expr} (h : Slice.QualType.sliceV? es e.ty = Slice.QualType.slice? es e.ty) :
    Typed.isIntTy es e vo = Typed.isIntTy es e := qIsIntTy_vo h

theorem qIsBool_vo {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.qIsBool es q vo = Typed.qIsBool es q := by
  simp only [Typed.qIsBool, tyOf_match_vo h]

theorem constOk_vo {es : Array EnumInfo} {q : QualType} {v : Int} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.constOk es q v vo = Typed.constOk es q v := by
  simp only [Typed.constOk, tyOf_match_vo h]

theorem sigTyOk_vo {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Typed.sigTyOk es q vo = Typed.sigTyOk es q := by
  simp only [Typed.sigTyOk, tyOf_match_vo h]

theorem rightOk_vo {es : Array EnumInfo} {op : ArithOp} {a b : Expr} (ha : Slice.QualType.sliceV? es a.ty = Slice.QualType.slice? es a.ty)
    (hb : Slice.QualType.sliceV? es b.ty = Slice.QualType.slice? es b.ty) : Typed.rightOk es op a b vo = Typed.rightOk es op a b := by
  simp only [Typed.rightOk, tyOf_vo ha, tyOf_vo hb, isIntTy_vo hb]

theorem rightOkC_vo {es : Array EnumInfo} {op : ArithOp} {r : Expr} {ct : QualType}
    (hr : Slice.QualType.sliceV? es r.ty = Slice.QualType.slice? es r.ty)
    (hc : Slice.QualType.sliceV? es ct = Slice.QualType.slice? es ct) : Typed.rightOkC es op r ct vo = Typed.rightOkC es op r ct := by
  simp only [Typed.rightOkC, tyOf_vo hr, isIntTy_vo hr, tyOf_match_vo hc]

theorem sameVal_vo {es : Array EnumInfo} {a b : QualType} (ha : Slice.QualType.sliceV? es a = Slice.QualType.slice? es a)
    (hb : Slice.QualType.sliceV? es b = Slice.QualType.slice? es b) : Typed.sameVal es a b vo = Typed.sameVal es a b := by
  simp only [Typed.sameVal, tyOf_match_vo ha, tyOf_match_vo hb]

theorem retMatches_vo {es : Array EnumInfo} {f : FunType} {ty : QualType} {fl : Bool}
    (hf : Slice.QualType.sliceV? es f.ret = Slice.QualType.slice? es f.ret)
    (ht : Slice.QualType.sliceV? es ty = Slice.QualType.slice? es ty) : Typed.retMatches es f ty fl vo = Typed.retMatches es f ty fl := by
  cases fl <;> simp only [Typed.retMatches, tyOf_match_vo hf, tyOf_match_vo ht] <;> rfl

theorem funTypeOk_vo {es : Array EnumInfo} {f : FunType} {fl : Bool}
    (hp : ∀ q ∈ f.params, Slice.QualType.sliceV? es q = Slice.QualType.slice? es q)
    (hr : Slice.QualType.sliceV? es f.ret = Slice.QualType.slice? es f.ret) : Typed.funTypeOk es f fl vo = Typed.funTypeOk es f fl := by
  have hall : ∀ g : QualType → Bool, f.params.all (fun q => Typed.sigTyOk es q vo || g q) = f.params.all (fun q => Typed.sigTyOk es q || g q) := by
    intro g; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall_congr' fun q => imp_congr_right fun hq => by rw [sigTyOk_vo (hp q hq)]
  have hall' : f.params.all (Typed.sigTyOk es · vo) = f.params.all (Typed.sigTyOk es ·) := by
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall_congr' fun q => imp_congr_right fun hq => by rw [sigTyOk_vo (hp q hq)]
  cases fl <;> simp only [Typed.funTypeOk, sigTyOk_vo hr, hall, hall']

end

/-- The agreement of the flags on a type, from the context: the agreement
itself, a `ValTy` or `ObjTy` fact of the type, `(slice? q).isSome =
true`, or `slice? q = some τ`. -/
macro "vo_disch_core" : tactic =>
  `(tactic| first
    | assumption
    | (refine ValTy.sliceV ?_; assumption)
    | (refine ObjTy.sliceV ?_; assumption)
    | (refine sliceV_of_isSome ?_; assumption)
    | (apply sliceV_of_eq; assumption))

macro "vo_disch" : tactic =>
  `(tactic| first
    | vo_disch_core
    | (dsimp only; vo_disch_core))

/-- `simp only` with the caller's lemmas and the transfer rewrites
(`sliceV_agree`, `tyOf_match_same`, `tyOf_match_vo`, `isInt_vo`, …,
`retMatches_vo`), each applied where `vo_disch` discharges its
agreements. -/
syntax "vo_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| vo_simp $[[$ls,*]]? $[$loc]?) => do
    let ls := (ls.map (·.getElems)).getD #[]
    `(tactic| simp (disch := vo_disch) only [$ls,*, sliceV_agree, tyOf_match_same, tyOf_match_vo, tyOf_vo, isInt_vo, isPtr_vo,
      isScalar_vo, qIsInt_vo, qIsPtr_vo, qIsIntTy_vo, isIntTy_vo, qIsBool_vo, constOk_vo, sigTyOk_vo, rightOk_vo,
      rightOkC_vo, sameVal_vo, retMatches_vo] $[$loc]?)

/-- A slice type is an object type of the slice. -/
theorem object_of_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Slice.QualType.object? es q = some (τ, 1) := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case array e n => simp [Slice.QualType.slice?, Slice.CType.slice?] at h
  all_goals simp [Slice.QualType.object?, h]

/-- A type of `Lower.slicePG` is a slice type or a scalar of `ScalV`. -/
theorem sliceP_cases {es : Array EnumInfo} {q : QualType} (h : (Lower.slicePG es q).isSome = true) :
    (Slice.QualType.slice? es q).isSome = true ∨ ScalV es q := by
  cases hs : Slice.QualType.slice? es q with
  | some _ => exact .inl rfl
  | none =>
    right
    unfold Lower.slicePG at h
    split at h
    · rename_i hc
      cases hv : Lower.volPtrG q
      · rw [hv, Bool.false_or] at hc; exact .inr ⟨hc, h, hs⟩
      · exact .inl hv
    · rw [hs] at h; cases h

/-- `slicePG` on a type of the slice is `slice?`. -/
theorem sliceP_of_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Lower.slicePG es q = some τ := by
  unfold Lower.slicePG
  split
  · exact Lower.sliceV?_of_slice? h
  · exact h

/-- A type of `sliceV?` that is a pointer to a function is one. -/
theorem isFnPtr_of_sliceV_fn {es : Array EnumInfo} {q : QualType} {r : Ty} {ps : Slice.TyList}
    (h : Slice.QualType.sliceV? es q = some (.ptr (.fn r ps))) : Slice.CType.isFnPtr q.ty = true := by
  have hf := Lower.isFnPtr_sliceV h
  simp only [Slice.Ty.isFnPtr] at hf
  revert hf; unfold Compile.Lower.isFnPtr Slice.CType.isFnPtr; split <;> simp_all

/-- `slicePG` on a pointer to a function of `sliceV?` is `sliceV?`. -/
theorem sliceP_fn {es : Array EnumInfo} {q : QualType} {r : Ty} {ps : Slice.TyList}
    (h : Slice.QualType.sliceV? es q = some (.ptr (.fn r ps))) : Lower.slicePG es q = some (.ptr (.fn r ps)) := by
  unfold Lower.slicePG
  simp [isFnPtr_of_sliceV_fn h, h]

/-- `slicePG` on a scalar of `ScalV` is `sliceV?`. -/
theorem sliceP_of_scalV {es : Array EnumInfo} {q : QualType} (h : ScalV es q) : Lower.slicePG es q = Slice.QualType.sliceV? es q := by
  unfold Lower.slicePG
  rcases h with h | ⟨h, -⟩
  · simp [show Lower.volPtrG q = true from h]
  · simp [h]

/-- What `checkObjTy` admits, at `floats`: an object type of the slice,
or a scalar of `ScalV`. -/
theorem checkObjTy_ok {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (Slice.checkObjTy es loc w q true).rejections.isEmpty = true) : ObjTy es q ∨ ScalV es q := by
  by_cases hp : (Slice.QualType.sliceP? es q).isSome = true
  · rcases sliceP_cases (by rw [Lower.slicePG_eq]; exact hp) with hs | hs
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
      exact .inl (.inl (by rw [object_of_slice hτ]; rfl))
    · exact .inr hs
  · left
    unfold Slice.checkObjTy at h
    unfold ObjTy
    cases ho : Slice.QualType.object? es q <;> cases hc : Slice.QualType.compObject? q <;>
      cases hf : Slice.CType.fnTyOut es q.ty <;> cases hf' : Slice.QualType.flt? q <;> simp_all [reject_ne]

/-- A slice type of an integer type is that integer type. -/
theorem slice_int {q : QualType} {k : IntKind} {P : Program} (h : (Slice.QualType.slice? P.enums q).isSome = true)
    (hk : Check.intKindOf P q.ty = some k) : Slice.QualType.slice? P.enums q = some (.int k) := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
  rcases Lower.ctype_slice ht with ⟨k', -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · simp only [QualType.ty, Check.intKindOf, Option.some.injEq] at hk; subst hk; exact hτ
  · obtain ⟨a, ha, rfl⟩ := Frontend.Slice.enumKind_some (Frontend.Slice.enumSliceKind?_enumKind hes)
    simp only [QualType.ty, Check.intKindOf, ha, Option.map_some, Option.some.injEq] at hk
    subst hk; exact hτ
  · simp [QualType.ty, Check.intKindOf] at hk

theorem isIntTy_of {q : QualType} {P : Program} (h : ValTy P.enums q) (hk : Check.isIntegerTy P q.ty = true) :
    Typed.qIsIntTy P.enums q = true := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  rcases h with h | h | h
  · rw [(void_quals h).2] at hk; simp [Check.intKindOf] at hk
  · simp [Typed.qIsIntTy, slice_int h hk]
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h
    rw [(flt_parts hk').2.1] at hk; simp [Check.intKindOf] at hk

/-- A pointer of a slice type: an object pointer or a pointer to a
function. -/
theorem ptr_of {es : Array EnumInfo} {q : QualType} (h : ValTy es q) (hp : Check.isPointerTy q.ty = true) :
    ∃ τ, Slice.QualType.slice? es q = some (.ptr τ) := by
  rcases h with h | h | h
  · rw [(void_quals h).2] at hp; cases hp
  rotate_left
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 h
    rw [(flt_parts hk').2.1] at hp; cases hp
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
    rcases Lower.ctype_slice ht with ⟨k', -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
    · cases hp
    · cases hp
    · exact ⟨τ', hτ⟩

theorem isPtr_of {es : Array EnumInfo} {q : QualType} (h : ValTy es q) (hp : Check.isPointerTy q.ty = true)
    (hnf : ∀ r ps, Slice.QualType.slice? es q ≠ some (.ptr (.fn r ps))) : Typed.qIsPtr es q = true := by
  obtain ⟨τ, hτ⟩ := ptr_of h hp
  cases τ with
  | fn r ps => exact absurd hτ (hnf r ps)
  | _ => simp [Typed.qIsPtr, hτ]

/-- A pointer of a slice type is an object pointer or a pointer to a
function. -/
theorem isPtrFn_of {es : Array EnumInfo} {q : QualType} (h : ValTy es q) (hp : Check.isPointerTy q.ty = true) :
    (Typed.qIsPtr es q || Typed.qIsFnPtr es q) = true := by
  obtain ⟨τ, hτ⟩ := ptr_of h hp
  cases τ <;> simp [Typed.qIsPtr, Typed.qIsFnPtr, hτ, Slice.Ty.isFnPtr]

/-- A scalar value: of a slice type or, with `floats`, of a floating type. -/
theorem isScalarF_of {q : QualType} {T : Target} {P : Program} (h : ValTy P.enums q) (hs : Check.isScalarTy T P q.ty = true) :
    ((Slice.QualType.slice? P.enums q).isSome || (Slice.QualType.flt? q).isSome) = true := by
  rcases h with h | h | h
  · rw [(void_quals h).2] at hs
    simp [Check.isScalarTy, Check.isArithTy, Check.isRealTy, Check.isIntegerTy, Check.intKindOf,
      Check.isComplexTy] at hs
  · simp [h]
  · simp [h]

/-- A scalar value that is not floating has a slice type. -/
theorem isScalar_of {q : QualType} {T : Target} {P : Program} (h : ValTy P.enums q) (hs : Check.isScalarTy T P q.ty = true)
    (hf : (Slice.QualType.flt? q).isSome = false) : (Slice.QualType.slice? P.enums q).isSome = true := by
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
theorem checkExpr_disc {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} (d : Bool) {rd : Bool}
    (hn : isMemcpyNode n = false) (ha : Slice.isAggAssign ty n = false) :
    checkExpr es (.mk n ty c loc) d true rd = checkExpr es (.mk n ty c loc) false true rd := by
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
  ⟨⟨hs.rd, checkExpr_disc d hn ha ▸ hs.check⟩, hs.comp, hs.refs, hs.va⟩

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
theorem forbidden_none {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d rd : Bool}
    (h : (checkExpr es (.mk n ty c loc) d true rd).rejections.isEmpty = true)
    (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    Slice.ExprNode.forbidden? n = none := by
  unfold checkExpr at h
  split at h
  · exact absurd rfl (hn _)
  cases hf : Slice.ExprNode.forbidden? n with
  | some r => rw [hf] at h; simp [reject_append_ne'] at h
  | none => rfl

/-- `Slice.checkObjTyV` (with `floats`) admits an object type of the
slice, a volatile object of the slice (c-2c), or a scalar of `ScalV`. -/
theorem checkObjTyV_ok {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (Slice.checkObjTyV es loc w q true).rejections.isEmpty = true) :
    ObjTy es q ∨ (C.hasVolatile q = true ∧ volObjTy q = true) ∨ ScalV es q := by
  unfold Slice.checkObjTyV at h
  cases hv : C.hasVolatile q
  · rw [hv] at h
    rcases checkObjTy_ok (by simpa using h) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · rw [hv] at h
    cases ho : Slice.volObjTy q
    · rw [ho] at h; simp [reject_append_ne'] at h
    · exact .inr (.inl ⟨rfl, ho⟩)

/-- **What `checkExpr` says of one node** other than a floating constant:
its form is in the slice, its operands' checks (`checkNode`) find
nothing, and it has a slice type, a floating type or `void`, or, a
designator, an object type of the slice, or (c-2c) a volatile object of the slice,
or a pointer to volatile or to a function (`ScalV`, through `sliceP?`). -/
theorem checkExpr_mk {es : Array LeanCFrontend.Ast.EnumInfo} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {rd : Bool}
    (h : (checkExpr es (.mk n ty c loc) false true rd).rejections.isEmpty = true)
    (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    Slice.ExprNode.forbidden? n = none ∧ (checkNode es loc ty rd n true).rejections.isEmpty = true ∧
      ((Desig n ∧ (ObjTy es ty ∨ (C.hasVolatile ty = true ∧ volObjTy ty = true) ∨ ScalV es ty)) ∨
        (¬ Desig n ∧ (ValTy es ty ∨ ScalV es ty))) := by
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
       exact ⟨hf0, h.2, .inl ⟨trivial, checkObjTyV_ok h.1⟩⟩)
    | (split at h
       · rename_i hv
         refine ⟨hf0, h, .inr ⟨fun hd => ?_, ?_⟩⟩
         · unfold Desig at hd; split at hd <;> simp_all
         simp only [Bool.or_eq_true] at hv
         rcases hv with (hv | hv) | hv
         · exact .inl (.inl hv)
         · exact (sliceP_cases (by rw [Lower.slicePG_eq]; exact hv)).imp_left fun hv => .inr (.inl hv)
         · exact .inl (.inr (.inr hv))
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

theorem slice_void {es : Array EnumInfo} {q : QualType} (hv : q.ty = .void) : Slice.QualType.slice? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hv; subst hv
  simp [Slice.QualType.slice?, Slice.CType.slice?]

theorem flt_of_ty {q : QualType} (h : ∀ k, q.ty ≠ .float k) : (Slice.QualType.flt? q).isSome = false := by
  rw [flt_none h]; rfl

theorem ValTy.void {es : Array EnumInfo} {q : QualType} (h : ValTy es q) (hv : q.ty = .void) : isVoidTy q = true := by
  rcases h with h | h | h
  · exact h
  · rw [slice_void hv] at h; cases h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    rw [(flt_parts hk).2.1] at hv; cases hv

/-- A value type other than `void` and the floating types is a slice type. -/
theorem ValTy.slice {es : Array EnumInfo} {q : QualType} (h : ValTy es q) (hv : q.ty ≠ .void) (hf : (Slice.QualType.flt? q).isSome = false) :
    (Slice.QualType.slice? es q).isSome = true := by
  rcases h with h | h | h
  · exact absurd (void_quals h).2 hv
  · exact h
  · rw [hf] at h; cases h

theorem erase_eq_void {t : CType} (h : t.erase = .void) : t = .void := by
  cases t <;> simp_all [CType.erase]

theorem erase_eq_comp {t : CType} {c : Nat} (h : t.erase = .composite c) : t = .composite c := by
  cases t <;> simp_all [CType.erase]

theorem isPointerTy_erase (t : CType) : Check.isPointerTy t.erase = Check.isPointerTy t := by
  cases t <;> rfl

theorem ValTy.slice_eq {es : Array EnumInfo} {a b : QualType} (ha : ValTy es a) (hb : ValTy es b) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.slice? es a = Slice.QualType.slice? es b :=
  slice_eq_of_erase ha.quals hb.quals h

theorem slice_int_of {q : QualType} {k : IntKind} {P : Program} (h : ValTy P.enums q) (hk : Check.intKindOf P q.ty = some k) :
    Slice.QualType.slice? P.enums q = some (.int k) := by
  refine slice_int (h.slice (fun hv => ?_) (flt_of_ty fun k' hf => ?_)) hk
  · rw [hv] at hk; cases hk
  · rw [hf] at hk; simp [Check.intKindOf] at hk

theorem slice_ty_eq {es : Array EnumInfo} {q : QualType} {k : IntKind} (h : Slice.QualType.slice? es q = some (.int k)) :
    q.ty = .int k ∨ ∃ e, q.ty = .enum e ∧ Slice.enumSliceKind? es e = some k := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k', -, rfl | ⟨eId, rfl, hes⟩, h'⟩ | ⟨q', τ', rfl, h'⟩
  · cases h'; exact .inl rfl
  · cases h'; exact .inr ⟨eId, rfl, hes⟩
  · cases h'

/-- The judgement's integer kind of a type of the slice's integer type `k`
(an integer type, or an enumerated one of compatible type `k`) is `k`. -/
theorem intKindOf_of_slice {q : QualType} {k : IntKind} {P : Program} (h : Slice.QualType.slice? P.enums q = some (.int k)) :
    Check.intKindOf P q.ty = some k := by
  rcases slice_ty_eq h with he | ⟨e, he, hes⟩ <;> rw [he]
  · rfl
  · obtain ⟨a, ha, rfl⟩ := Frontend.Slice.enumKind_some (Frontend.Slice.enumSliceKind?_enumKind hes)
    simp [Check.intKindOf, ha]

theorem slice_ptr_ty {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some (.ptr τ)) :
    ∃ p, q.ty = .pointer p := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k', -, rfl | ⟨eId, rfl, hes⟩, h'⟩ | ⟨q', τ', rfl, h'⟩
  · cases h'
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
    (hq : Slice.QualType.slice? P.enums q = some (.int k')) (ha : Check.arithKindOf Target.x86_64_linux P q.ty = some k)
    (hk : Slice.intKind k = true) : Typed.arithOk k (Slice.QualType.slice? P.enums q) = true := by
  have hik := intKindOf_of_slice hq
  replace ha : (if Target.x86_64_linux.isSigned k' then ArithKind.signed (Target.x86_64_linux.intWidth k')
      else .unsigned (Target.x86_64_linux.intWidth k')) = k := by
    rcases slice_ty_eq hq with h | ⟨e, h, -⟩ <;> rw [h] at ha hik <;>
      simpa only [Check.arithKindOf, hik, Option.map_some, Option.some.injEq] using ha
  rw [hq]
  have hb : k' ≠ .bool := by
    intro hb; subst hb; exact intKind_not_bool hk ha.symm
  simp only [Typed.arithOk, Typed.kindOf, Bool.and_eq_true]
  refine ⟨?_, decide_eq_true ha.symm⟩
  cases k' <;> first | rfl | exact absurd rfl hb

theorem isIntTy_of_slice {es : Array EnumInfo} {q : QualType} {k : IntKind} (hq : Slice.QualType.slice? es q = some (.int k)) :
    Typed.qIsIntTy es q = true := by simp [Typed.qIsIntTy, hq]

theorem isPtr_of_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (hq : Slice.QualType.slice? es q = some (.ptr τ))
    (hnf : ∀ r ps, τ ≠ .fn r ps) : Typed.qIsPtr es q = true := by
  cases τ with
  | fn r ps => exact absurd rfl (hnf r ps)
  | _ => simp [Typed.qIsPtr, hq]

/-- The shapes of a slice type or `void`. -/
theorem ValTy.cases {es : Array EnumInfo} {q : QualType} (h : ValTy es q) :
    q.ty = .void ∨ (∃ k, q.ty = .int k ∧ Slice.QualType.slice? es q = some (.int k)) ∨
      (∃ p τ, q.ty = .pointer p ∧ Slice.QualType.slice? es q = some (.ptr τ)) ∨
      (∃ k, q.ty = .float k ∧ Slice.QualType.flt? q = some k ∧ Slice.QualType.slice? es q = none) ∨
      ∃ e k, q.ty = .enum e ∧ Slice.enumSliceKind? es e = some k ∧ Slice.QualType.slice? es q = some (.int k) := by
  rcases h with h | h | h
  · exact .inl (void_quals h).2
  rotate_left
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have hp := flt_parts hk
    refine .inr (.inr (.inr (.inl ⟨k, hp.2.1, hk, ?_⟩)))
    obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at hp
    rw [hp.2.1]; simp [Slice.QualType.slice?, Slice.CType.slice?]
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
    rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨p, τ', rfl, rfl⟩
    · exact .inr (.inl ⟨k, rfl, hτ⟩)
    · exact .inr (.inr (.inr (.inr ⟨eId, k, rfl, hes, hτ⟩)))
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

/-- An operand free of volatile parts (`Slice.volFreeOperand`) has a type
with no volatile part. -/
theorem volFree_nonvol {e : Expr} (h : Slice.volFreeOperand e = true) : C.hasVolatile e.ty = false := by
  simp only [Slice.volFreeOperand, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-- The operands a node's volatile check (`Slice.ExprNode.volForbidden?`)
asks to be free of volatile parts: all of them (`volOperands`) but a
read's, a decay's, `*`'s and `&`'s operand (a volatile object's address,
#1190 (a)), pointer arithmetic's pointer, and an assignment's left
operand. -/
def freeOps : ExprNode → List Expr
  | .conv .lvalue _ .. | .conv .arrayDecay _ .. | .deref _ _ => []
  | .ptrAdd _ i _ _ => [i]
  | .assign _ r => [r]
  | .addrOf _ => []
  | n => Slice.ExprNode.volOperands n

/-- The slice's forms admit a node only if its volatile check does. -/
theorem volForbidden_none {n : ExprNode} (h : Slice.ExprNode.forbidden? n = none) :
    Slice.ExprNode.volForbidden? n = none := by
  unfold Slice.ExprNode.forbidden? at h
  split at h <;> (try split at h) <;> simp_all

/-- The operand of an `&` the slice admits has no volatile part or is a
volatile object of the slice (#1190 (a)). -/
theorem addrOf_vol {x : Expr} (h : Slice.ExprNode.volForbidden? (.addrOf x) = none) :
    (!C.hasVolatile x.ty || Slice.volObjTy x.ty) = true := by
  simp only [Slice.ExprNode.volForbidden?] at h
  cases hv : C.hasVolatile x.ty <;> cases ho : Slice.volObjTy x.ty <;> simp_all

/-- A check `if b then none else some m` passes only if `b` holds. -/
theorem use_none {b : Bool} {m : String × String} (h : (if b = true then none else some m) = none) : b = true := by
  cases b <;> simp_all

/-- **The operands a node's volatile check asks free are free.** -/
theorem freeOps_free {n : ExprNode} (h : Slice.ExprNode.volForbidden? n = none) :
    ∀ x ∈ freeOps n, Slice.volFreeOperand x = true := by
  intro x hx
  cases n with
  | conv k e _ _ _ =>
    cases k <;> simp_all [Slice.ExprNode.volForbidden?, freeOps, Slice.ExprNode.volOperands, VerifiedCC.C.kidsOf]
  | addrOf e => simp [freeOps] at hx
  | _ =>
    simp only [freeOps] at hx
    simp only [Slice.ExprNode.volForbidden?] at h
    first
      | exact List.all_eq_true.1 (use_none h) x hx
      | (split at h
         · cases h
         · exact List.all_eq_true.1 (use_none h) x hx)
      | (split at h
         · cases h
         · have := use_none h; simp_all)
      | (have := use_none h; simp_all)

/-- The operands of a node the slice admits that its volatile check asks
free are free. -/
theorem SOk.free {X : Typed.Ctx} {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos} {d : Bool}
    (hs : SOk X (.mk n ty c loc) d) (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    ∀ x ∈ freeOps n, Slice.volFreeOperand x = true :=
  freeOps_free (volForbidden_none (forbidden_none hs.check hn))

/-- `Res.strict` on an operand free of volatile parts, of no scalar of
`ScalV`. -/
theorem Res.strictOf {vo : Bool} {X : Typed.Ctx} {e : Expr} (h : Res vo X e) (hv : Slice.volFreeOperand e = true)
    (hp : ¬ ScalV X.P.enums e.ty) : ResS vo X e :=
  h.strict (volFree_nonvol hv) hp

/-- `Res.strict` on an operand of a node the slice admits that its
volatile check asks free (`freeOps`), of no scalar of `ScalV`. -/
theorem Res.strictIn {vo : Bool} {X : Typed.Ctx} {x : Expr} {n : ExprNode} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} {d : Bool} (h : Res vo X x) (hs : SOk X (.mk n ty c loc) d) (hx : x ∈ freeOps n)
    (hp : ¬ ScalV X.P.enums x.ty) (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) : ResS vo X x :=
  h.strictOf (SOk.free hs hn x hx) hp

/-! ### Volatile objects and pointers to them -/

/-- The element type of a volatile object of the slice (`Slice.volObjTy`)
at `vol := true`: an integer or array element type, no function. -/
theorem volObjTy_elemV {es : Array EnumInfo} : ∀ {q : QualType}, Slice.volObjTy q = true →
    ∃ τ, Slice.QualType.elemV? es q = some τ ∧ ∀ r ps, τ ≠ .fn r ps
  | .mk (.array e (.fixed n)) _ _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨τ, hτ, -⟩ := volObjTy_elemV (es := es) h.2
    refine ⟨.arr τ n, ?_, fun _ _ h => by cases h⟩
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · simp [Slice.volObjTy] at h
    rw [Slice.elemV_arr hnc]
    simp [h.1.1, h.1.2, hτ]
  | .mk (.int k) _ _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true] at h
    exact ⟨.int k, by simp [Slice.QualType.elemV?, Slice.CType.sliceV?, Slice.volOkTy, h.1], fun _ _ h => by cases h⟩
  | .mk (.array _ .incomplete) _ _, h | .mk (.array _ (.variable _)) _ _, h
  | .mk (.array _ .unspecified) _ _, h
  | .mk .void _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h | .mk (.complex _) _ _, h
  | .mk (.function _) _ _, h | .mk (.composite _) _ _, h | .mk .nullptr _ _, h
  | .mk (.pointer _) _ _, h | .mk (.atomic ..) _ _, h => by simp [Slice.volObjTy] at h


theorem sliceQualsAt_of {q : Quals} (h : Slice.sliceQuals q = true) : Slice.sliceQualsAt true q = true := by
  simp only [Slice.sliceQuals, Slice.sliceQualsAt, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  simp [h]

/-- **A pointer to volatile of the slice is a pointer of `sliceV?`**, to
no function. -/
theorem VolPtrTy.sliceV {es : Array EnumInfo} : ∀ {q : QualType}, VolPtrTy q →
    ∃ τ, Slice.QualType.sliceV? es q = some (.ptr τ) ∧ ∀ r ps, τ ≠ .fn r ps
  | .mk (.pointer (.mk .void pq pw)) qs w, h => by
    simp only [VolPtrTy, Lower.volPtrG, Bool.and_eq_true] at h
    exact ⟨.void, by simp [Slice.QualType.sliceV?, Slice.CType.sliceV?, Slice.volOkTy, sliceQualsAt_of h.1.1, h.1.2],
      fun _ _ h => by cases h⟩
  | .mk (.pointer (.mk (.pointer p) pq pw)) qs w, h => by
    simp only [VolPtrTy, Lower.volPtrG, Bool.and_eq_true, Bool.or_eq_true] at h
    have h2 : Lower.volPtrG (.mk (.pointer p) pq pw) = true := h.2.resolve_left (by simp [Slice.volObjTy])
    obtain ⟨τ, hτ, -⟩ := VolPtrTy.sliceV (q := .mk (.pointer p) pq pw) h2
    refine ⟨.ptr τ, ?_, fun _ _ h => by cases h⟩
    have he : Slice.QualType.elemV? es (.mk (.pointer p) pq pw) = some (.ptr τ) := by
      simpa [Slice.QualType.elemV?, Slice.QualType.sliceV?] using hτ
    simp [Slice.QualType.sliceV?, Slice.CType.sliceV?, Slice.volOkTy, sliceQualsAt_of h.1, he]
  | .mk (.pointer (.mk (.int k) pq pw)) qs w, h | .mk (.pointer (.mk (.array e n) pq pw)) qs w, h => by
    simp only [VolPtrTy, Lower.volPtrG, Bool.and_eq_true, Bool.or_eq_true] at h
    have ho : Slice.volObjTy _ = true := (h.2.resolve_right (by simp)).2
    obtain ⟨τ, hτ, hnf⟩ := volObjTy_elemV (es := es) ho
    exact ⟨τ, by simp [Slice.QualType.sliceV?, Slice.CType.sliceV?, Slice.volOkTy, sliceQualsAt_of h.1, hτ], hnf⟩
  | .mk (.pointer (.mk (.enum _) _ _)) _ _, h | .mk (.pointer (.mk (.float _) _ _)) _ _, h
  | .mk (.pointer (.mk (.complex _) _ _)) _ _, h | .mk (.pointer (.mk (.function _) _ _)) _ _, h
  | .mk (.pointer (.mk (.composite _) _ _)) _ _, h | .mk (.pointer (.mk .nullptr _ _)) _ _, h
  | .mk (.pointer (.mk (.atomic ..) _ _)) _ _, h => by simp [VolPtrTy, Lower.volPtrG, Slice.volObjTy, C.hasVolatile] at h
  | .mk .void _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.array ..) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk .nullptr _ _, h | .mk (.atomic ..) _ _, h => by simp [VolPtrTy, Lower.volPtrG] at h

theorem VolPtrTy.qIsPtr {es : Array EnumInfo} {q : QualType} (h : VolPtrTy q) : Typed.qIsPtr es q true = true := by
  obtain ⟨τ, hτ, hnf⟩ := h.sliceV (es := es)
  cases τ <;> simp_all [Typed.qIsPtr]

theorem VolPtrTy.isPtr {es : Array EnumInfo} {e : Expr} (h : VolPtrTy e.ty) : Typed.isPtr es e true = true := by
  obtain ⟨τ, hτ, hnf⟩ := h.sliceV (es := es)
  cases τ <;> simp_all [Typed.isPtr, Typed.tyOf]

theorem VolPtrTy.slice {es : Array EnumInfo} {q : QualType} (h : VolPtrTy q) : Slice.QualType.slice? es q = none :=
  Lower.slice_none_of_volPtrG h

/-! ### The scalars of `ScalV` -/

theorem ScalV.ptr {es : Array EnumInfo} {q : QualType} (h : ScalV es q) : ∃ p, q.ty = .pointer p := by
  rcases h with h | ⟨h, -⟩
  · obtain ⟨p, qs, w, rfl⟩ := Lower.volPtrG_ptr h; exact ⟨p, rfl⟩
  · obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at h ⊢
    cases t <;> simp [Slice.CType.isFnPtr] at h
    exact ⟨_, rfl⟩

theorem ScalV.slice {es : Array EnumInfo} {q : QualType} (h : ScalV es q) : Slice.QualType.slice? es q = none := by
  rcases h with h | ⟨-, -, h⟩
  · exact h.slice
  · exact h

theorem ScalV.sliceV {es : Array EnumInfo} {q : QualType} (h : ScalV es q) : ∃ τ, Slice.QualType.sliceV? es q = some (.ptr τ) := by
  rcases h with h | ⟨hf, h, -⟩
  · obtain ⟨τ, hτ, -⟩ := h.sliceV (es := es); exact ⟨τ, hτ⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w, rfl, ht⟩ := Lower.sliceV_ty hτ
    rcases Lower.ctype_sliceV ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨_, τ', -, rfl⟩
    · simp [QualType.ty, Slice.CType.isFnPtr] at hf
    · simp [QualType.ty, Slice.CType.isFnPtr] at hf
    · exact ⟨τ', hτ⟩

theorem not_scalV_of {es : Array EnumInfo} {q : QualType} (h : ∀ p, q.ty ≠ .pointer p) : ¬ ScalV es q := fun hp => by
  obtain ⟨p, hp⟩ := hp.ptr; exact h p hp

/-- A value of `ValTyV true` has a type of `sliceV?` if it is a scalar
that is not floating. -/
theorem isScalarV_of {q : QualType} {T : Target} {P : Program} (h : ValTyV P.enums true q)
    (hs : Check.isScalarTy T P q.ty = true) (hf : (Slice.QualType.flt? q).isSome = false) :
    (Slice.QualType.sliceV? P.enums q).isSome = true := by
  rcases h with h | ⟨-, h⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (isScalar_of h hs hf)
    rw [Lower.sliceV?_of_slice? hτ]; rfl
  · obtain ⟨τ, hτ⟩ := h.sliceV; rw [hτ]; rfl

/-- A scalar value of `ValTyV true`: of a type of `sliceV?` or floating. -/
theorem isScalarFV_of {q : QualType} {T : Target} {P : Program} (h : ValTyV P.enums true q)
    (hs : Check.isScalarTy T P q.ty = true) :
    ((Slice.QualType.sliceV? P.enums q).isSome || (Slice.QualType.flt? q).isSome) = true := by
  cases hf : (Slice.QualType.flt? q).isSome
  · rw [isScalarV_of h hs hf]; rfl
  · simp

/-- A pointer value of `ValTyV true` is a pointer of `sliceV?`. -/
theorem ptrV_of {es : Array EnumInfo} {q : QualType} (h : ValTyV es true q) (hp : Check.isPointerTy q.ty = true) :
    ∃ τ, Slice.QualType.sliceV? es q = some (.ptr τ) := by
  rcases h with h | ⟨-, h⟩
  · obtain ⟨τ, hτ⟩ := ptr_of h hp; exact ⟨τ, Lower.sliceV?_of_slice? hτ⟩
  · exact h.sliceV

/-- A value type of the slice is no scalar of `ScalV`. -/
theorem ValTy.not_scalV {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : ¬ ScalV es q := by
  intro hp
  obtain ⟨p, hp'⟩ := hp.ptr
  rcases h with h | h | h
  · obtain ⟨-, ht⟩ := void_quals h; rw [ht] at hp'; cases hp'
  · rw [hp.slice] at h; cases h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨-, ht, -⟩ := flt_parts hk
    rw [ht] at hp'; cases hp'

/-- An object type of the slice is no scalar of `ScalV`. -/
theorem ObjTy.not_scalV {es : Array EnumInfo} {q : QualType} (h : ObjTy es q) : ¬ ScalV es q := by
  intro hp
  have hs := hp.slice
  obtain ⟨p, hp'⟩ := hp.ptr
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hp'; subst hp'
  rcases h with h | h | h
  · simp [Slice.QualType.object?, hs] at h
  · simp [Slice.QualType.compObject?] at h
  · simp [Slice.QualType.flt?] at h

theorem erase_int {t : CType} {k : IntKind} (h : t.erase = .int k) : t = .int k := by
  cases t <;> simp_all [CType.erase]

theorem erase_pointer {t : CType} {p : QualType} (h : t.erase = .pointer p) : ∃ p', t = .pointer p' := by
  cases t <;> simp_all [CType.erase]

/-- **The value of a volatile object of the slice**: a value type of the
slice `ty` of its type up to typedef names and the object's qualifiers
has its slice type at `vol := true`. -/
theorem volRead {es : Array EnumInfo} {q ty : QualType} (hq : Slice.volObjTy q = true) (hv : ValTy es ty)
    (hTe : ty.ty.erase = q.ty.erase) :
    Slice.QualType.sliceV? es ty = Slice.QualType.sliceV? es q ∧ (Slice.QualType.sliceV? es q).isSome = true := by
  obtain ⟨t, qs, w⟩ := q
  obtain ⟨tt, tq, tw⟩ := ty
  simp only [QualType.ty] at hTe
  rw [ValTy.sliceV hv]
  have htq := hv.quals
  simp only [QualType.quals] at htq
  cases t
  case int k =>
    simp only [Slice.volObjTy, Bool.and_eq_true] at hq
    have := erase_int (k := k) (by simpa [CType.erase] using hTe)
    subst this
    simp [Slice.QualType.slice?, Slice.QualType.sliceV?, Slice.CType.sliceV?, Slice.CType.slice?, Slice.volOkTy, htq, hq.1]
  case array e n =>
    exfalso
    rcases ValTy.cases hv with h | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ <;>
      simp only [QualType.ty] at h <;> subst h <;> simp [CType.erase] at hTe
  all_goals simp [Slice.volObjTy] at hq

/-- A volatile object of the slice has no floating type. -/
theorem volObjTy_flt {q : QualType} (h : Slice.volObjTy q = true) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp_all [Slice.volObjTy, Slice.QualType.flt?]

/-- A volatile object of the slice is no pointer. -/
theorem volObjTy_np {q : QualType} (h : Slice.volObjTy q = true) : ∀ p, q.ty ≠ .pointer p := by
  obtain ⟨t, qs, w⟩ := q
  intro p hp; simp only [QualType.ty] at hp; subst hp; simp [Slice.volObjTy] at h

/-- A volatile object of the slice is of no floating type. -/
theorem volObjTy_nf {q : QualType} (h : Slice.volObjTy q = true) : ∀ k, q.ty ≠ .float k := by
  obtain ⟨t, qs, w⟩ := q
  intro k hk; simp only [QualType.ty] at hk; subst hk; simp [Slice.volObjTy] at h

/-- A value type of the slice is no pointer to an object with a volatile
part. -/
theorem ValTy.volPointee {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : Slice.volPointee q = false := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case pointer p =>
    rcases ValTy.cases h with h' | ⟨_, h', -⟩ | ⟨_, τ, h', hτ⟩ | ⟨_, h', -⟩ | ⟨_, _, h', -⟩ <;> simp only [QualType.ty] at h' <;> cases h'
    simpa [Slice.volPointee] using slice_ptr_hasVolatile hτ rfl
  all_goals rfl

/-- `C.hasVolatile` up to typedef names. -/
theorem hasVolatile_erase : ∀ q : QualType, C.hasVolatile q.erase = C.hasVolatile q
  | .mk (.array e n) q w => by
    simp only [QualType.erase, CType.erase, C.hasVolatile, hasVolatile_erase e]
  | .mk (.int _) _ _ | .mk .void _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _ | .mk (.complex _) _ _
  | .mk (.pointer _) _ _ | .mk (.function _) _ _ | .mk (.composite _) _ _ | .mk .nullptr _ _
  | .mk (.atomic ..) _ _ => by simp [QualType.erase, CType.erase, C.hasVolatile]

/-- **A value of a scalar type of `ScalV` is of no type that is not a
pointer up to typedef names**. -/
theorem ValTyV.strict_ne {es : Array EnumInfo} {a b : QualType} (ha : ValTyV es true a) (h : a.ty.erase = b.ty.erase)
    (hb : ∀ p, b.ty ≠ .pointer p) : ValTy es a := by
  refine ha.strict fun hp => ?_
  obtain ⟨p, hp'⟩ := hp.ptr
  rw [hp'] at h
  obtain ⟨p', hp''⟩ := erase_pointer h.symm
  exact hb p' hp''

/-! ### `sliceV?` up to typedef names -/

theorem volObjTy_erase : ∀ q : QualType, Slice.volObjTy q.erase = Slice.volObjTy q
  | .mk (.array e n) q w => by
    have ih := volObjTy_erase e
    cases n <;> simp [QualType.erase, CType.erase, Slice.volObjTy] at ih ⊢
    rw [ih]
  | .mk (.int _) _ _ | .mk .void _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _ | .mk (.complex _) _ _
  | .mk (.pointer _) _ _ | .mk (.function _) _ _ | .mk (.composite _) _ _ | .mk .nullptr _ _
  | .mk (.atomic ..) _ _ => by simp [QualType.erase, CType.erase, Slice.volObjTy]

theorem volPtrG_erase : ∀ q : QualType, Lower.volPtrG q.erase = Lower.volPtrG q
  | .mk (.pointer (.mk .void _ _)) _ _ => by simp [QualType.erase, CType.erase, Lower.volPtrG]
  | .mk (.pointer (.mk (.pointer p) pq pw)) _ _ => by
    have ih := volPtrG_erase (.mk (.pointer p) pq pw)
    simp only [QualType.erase, CType.erase] at ih ⊢
    simp only [Lower.volPtrG, ih, C.hasVolatile, Slice.volObjTy]
  | .mk (.pointer (.mk (.int k) pq pw)) _ _ | .mk (.pointer (.mk (.enum _) pq pw)) _ _
  | .mk (.pointer (.mk (.float _) pq pw)) _ _ | .mk (.pointer (.mk (.complex _) pq pw)) _ _
  | .mk (.pointer (.mk (.function _) pq pw)) _ _ | .mk (.pointer (.mk (.composite _) pq pw)) _ _
  | .mk (.pointer (.mk .nullptr pq pw)) _ _ | .mk (.pointer (.mk (.atomic ..) pq pw)) _ _ => by
    simp [QualType.erase, CType.erase, Lower.volPtrG, Slice.volObjTy, C.hasVolatile]
  | .mk (.pointer (.mk (.array e n) pq pw)) _ _ => by
    have h1 := hasVolatile_erase (.mk (.array e n) pq pw)
    have h2 := volObjTy_erase (.mk (.array e n) pq pw)
    simp only [QualType.erase, CType.erase] at h1 h2 ⊢
    simp only [Lower.volPtrG, h1, h2]
  | .mk .void _ _ | .mk (.int _) _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _ | .mk (.complex _) _ _
  | .mk (.array ..) _ _ | .mk (.function _) _ _ | .mk (.composite _) _ _ | .mk .nullptr _ _
  | .mk (.atomic ..) _ _ => by simp [QualType.erase, CType.erase, Lower.volPtrG]

theorem volOkTy_erase (t : CType) : Slice.volOkTy t.erase = Slice.volOkTy t := by
  cases t
  case pointer p => obtain ⟨pt, pq, pw⟩ := p; cases pt <;> rfl
  all_goals rfl

mutual
theorem ctype_sliceV_erase {es : Array EnumInfo} : ∀ t : CType, Slice.CType.sliceV? es t.erase = Slice.CType.sliceV? es t
  | .void => rfl
  | .int _ => rfl
  | .enum _ => rfl
  | .float _ => rfl
  | .complex _ => rfl
  | .pointer (.mk t q w) => by
    have ih := qual_elemV_erase (es := es) (.mk t q w)
    cases t
    case function f => exact fn_ptr_sliceV_erase (es := es) f q w
    all_goals simp_all [CType.erase, QualType.erase, Slice.CType.sliceV?]
  | .array _ _ => rfl
  | .function _ => rfl
  | .composite _ => rfl
  | .nullptr => rfl
  | .atomic _ _ _ => rfl

theorem qual_sliceV_erase {es : Array EnumInfo} : ∀ q : QualType, Slice.QualType.sliceV? es q.erase = Slice.QualType.sliceV? es q
  | .mk t q w => by
    simp only [QualType.erase, Slice.QualType.sliceV?, volOkTy_erase]
    rw [ctype_sliceV_erase (es := es) t]

theorem fn_ptr_sliceV_erase {es : Array EnumInfo} : ∀ (f : FunType) (q : Quals) (w : Option String),
    Slice.CType.sliceV? es (.pointer (.mk (.function f.erase) q none)) =
      Slice.CType.sliceV? es (.pointer (.mk (.function f) q w))
  | .mk r ps v p, q, w => by
    have hs : Lower.sigSelG es r.erase = Lower.sigSelG es r := by
      simp only [Lower.sigSelG, qual_sliceV_erase, volPtrG_erase, qual_slice_erase]
    have he : (QualType.eraseList ps).isEmpty = ps.isEmpty := by cases ps <;> rfl
    simp only [FunType.erase, Slice.CType.sliceV?]
    rw [← Lower.sigSelG_eq, ← Lower.sigSelG_eq, ← Lower.sliceParamsVG_eq, ← Lower.sliceParamsVG_eq,
      paramsV_erase, hs, fnRet_erase, sigPart_erase, he]

theorem paramsV_erase {es : Array EnumInfo} : ∀ ps : List QualType,
    Lower.sliceParamsVG es (QualType.eraseList ps) = Lower.sliceParamsVG es ps
  | [] => rfl
  | .mk t q w :: qs => by
    have h := qual_sliceV_erase (es := es) (.mk t q w)
    have h' := volPtrG_erase (.mk t q w)
    simp only [QualType.eraseList, Lower.sliceParamsVG, Lower.sigSelG, h, h', paramsV_erase (es := es) qs, sigPart_erase,
      qual_slice_erase]
    rfl

theorem qual_elemV_erase {es : Array EnumInfo} : ∀ q : QualType, Slice.QualType.elemV? es q.erase = Slice.QualType.elemV? es q
  | .mk (.array e n) q w => by
    have ih := qual_elemV_erase (es := es) e
    cases n
    case fixed n =>
      simp only [QualType.erase, CType.erase]
      rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hc
      · simp only [QualType.erase, CType.erase, Slice.elemV_arr_comp]
      · have hc' : Slice.NotComp e.erase := by
          obtain ⟨t, q', w'⟩ := e
          intro c h
          cases t <;> simp [QualType.erase, CType.erase, QualType.ty] at h
          subst h; exact hc _ rfl
        rw [Slice.elemV_arr hc', Slice.elemV_arr hc, ih]
    all_goals simp [QualType.erase, CType.erase, Slice.QualType.elemV?, Slice.CType.sliceV?]
  | .mk (.pointer p) q w => by
    have ih := ctype_sliceV_erase (es := es) (.pointer p)
    have ho := volOkTy_erase (.pointer p)
    simp only [QualType.erase, CType.erase, Slice.QualType.elemV?] at ih ho ⊢; rw [ih, ho]
  | .mk (.function f) q w => by simp [QualType.erase, CType.erase, Slice.QualType.elemV?, Slice.CType.sliceV?]
  | .mk (.atomic b sz al) q w => by simp [QualType.erase, CType.erase, Slice.QualType.elemV?, Slice.CType.sliceV?]
  | .mk (.float k) q w => by cases k <;> simp [QualType.erase, CType.erase, Slice.QualType.elemV?, Slice.CType.sliceV?]
  | .mk .void q w | .mk (.int _) q w | .mk (.enum _) q w | .mk (.complex _) q w
  | .mk (.composite _) q w | .mk .nullptr q w => by
    simp [QualType.erase, CType.erase, Slice.QualType.elemV?, Slice.CType.sliceV?]
end

/-- **`sliceV?` up to typedef names**: two types of one top-level
qualifier test whose erasures agree have one `sliceV?` type. -/
theorem sliceV_eq_of_erase {es : Array EnumInfo} {a b : QualType} (hq : a.quals = b.quals) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.sliceV? es a = Slice.QualType.sliceV? es b := by
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [QualType.quals] at hq
  simp only [QualType.ty] at h
  subst hq
  simp only [Slice.QualType.sliceV?]
  rw [← volOkTy_erase ta, h, volOkTy_erase, ← ctype_sliceV_erase ta, h, ctype_sliceV_erase]

/-- **`sliceV?` types up to typedef names**: two types of `sliceV?` whose
erasures agree have one `sliceV?` type. -/
theorem sliceV_eq_of_isSome {es : Array EnumInfo} {a b : QualType} (ha : (Slice.QualType.sliceV? es a).isSome = true)
    (hb : (Slice.QualType.sliceV? es b).isSome = true) (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.sliceV? es a = Slice.QualType.sliceV? es b := by
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [QualType.ty] at h
  simp only [Slice.QualType.sliceV?] at ha hb ⊢
  split at ha
  · split at hb
    · rename_i h1 h2
      simp only [h1, h2, ite_true]
      rw [← ctype_sliceV_erase ta, h, ctype_sliceV_erase]
    · cases hb
  · cases ha

theorem isFnPtrS_erase (t : CType) : Slice.CType.isFnPtr t.erase = Slice.CType.isFnPtr t := by
  cases t
  case pointer p => obtain ⟨pt, pq, pw⟩ := p; cases pt <;> rfl
  all_goals rfl

theorem ScalV.quals {es : Array EnumInfo} {q : QualType} (h : ScalV es q) : Slice.sliceQuals q.quals = true := by
  rcases h with h | ⟨hf, h, -⟩
  · obtain ⟨p, qs, w, rfl⟩ := Lower.volPtrG_ptr h
    obtain ⟨pt, pq, pw⟩ := p
    cases pt <;> simp_all [VolPtrTy, Lower.volPtrG, QualType.quals]
  · obtain ⟨t, qs, w⟩ := q
    simp only [QualType.ty] at hf
    cases t <;> simp [Slice.CType.isFnPtr] at hf
    rename_i p; obtain ⟨pt, pq, pw⟩ := p
    cases pt <;> simp at hf
    simp only [Slice.QualType.sliceV?, Slice.volOkTy] at h
    cases hq : Slice.sliceQualsAt false qs
    · simp [hq] at h
    · simpa [Slice.sliceQualsAt, Slice.sliceQuals, QualType.quals] using hq

theorem volPtrG_quals {t : CType} {q q' : Quals} {w w' : Option String}
    (h : Slice.sliceQuals q = Slice.sliceQuals q') : Lower.volPtrG (.mk t q w) = Lower.volPtrG (.mk t q' w') := by
  cases t
  case pointer p => obtain ⟨pt, pq, pw⟩ := p; cases pt <;> simp [Lower.volPtrG, h]
  all_goals simp [Lower.volPtrG]

/-- **A scalar of `ScalV` up to typedef names**: a type with the slice's
qualifiers whose erasure is a scalar of `ScalV`'s is one too. -/
theorem ScalV.of_erase {es : Array EnumInfo} {a b : QualType} (ha : ScalV es a) (hb : Slice.sliceQuals b.quals = true)
    (h : a.ty.erase = b.ty.erase) : ScalV es b := by
  have hqa := ha.quals
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [QualType.quals, QualType.ty] at hqa hb h
  rcases ha with ha | ⟨hf, hs, hn⟩
  · left
    have e1 := volPtrG_erase (.mk ta qa wa)
    have e2 := volPtrG_erase (.mk tb qb wb)
    simp only [QualType.erase] at e1 e2
    rw [VolPtrTy, ← e2, ← h, volPtrG_quals (t := ta.erase) (q := qb) (q' := qa) (w' := none) (by rw [hb, hqa]), e1]
    exact ha
  · right
    have hfb : Slice.CType.isFnPtr tb = true := by
      simp only [QualType.ty] at hf
      rw [← isFnPtrS_erase, ← h, isFnPtrS_erase]; exact hf
    refine ⟨hfb, ?_, ?_⟩
    · have he := sliceV_eq_of_erase (es := es) (a := .mk ta qb wa) (b := .mk tb qb wb) rfl h
      rw [← he]
      simp only [Slice.QualType.sliceV?] at hs ⊢
      have hvo : Slice.volOkTy ta = false := by
        simp only [QualType.ty] at hf
        cases ta with
        | pointer p => obtain ⟨pt, pq, pw⟩ := p; cases pt <;> simp_all [Slice.CType.isFnPtr, Slice.volOkTy]
        | _ => simp [Slice.CType.isFnPtr] at hf
      have hq : ∀ q, Slice.sliceQualsAt false q = Slice.sliceQuals q := fun q => by
        simp [Slice.sliceQualsAt, Slice.sliceQuals]
      rw [hvo, hq] at hs ⊢
      rw [hqa] at hs; rw [hb]; simpa using hs
    · rw [← slice_eq_of_erase (a := .mk ta qa wa) (b := .mk tb qb wb) hqa hb h]; exact hn

theorem ValTyV.not_comp {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ValTyV es vo q) : ∀ k, q.ty ≠ .composite k := by
  rcases h with h | ⟨-, h⟩
  · intro k hk
    rcases ValTy.cases h with h | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ <;> rw [h] at hk <;> cases hk
  · intro k hk; obtain ⟨p, hp⟩ := h.ptr; rw [hp] at hk; cases hk

end VerifiedCC.Proof.WellTyped
