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

/-- The checks of `va_start`, `va_end` and `va_arg` (`Slice.vaExpr`) find
nothing in the expression, at the root or not (varargs PR 2: `va_arg`'s
type, `Slice.vaArgAt`, is checked there, not by `checkExpr`). -/
def VaOk (X : Typed.Ctx) (e : Expr) : Prop := ∃ r, (Slice.vaExpr X.P.composites r e).rejections.isEmpty = true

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
theorem vaList_mem {cs : Array Composite} : ∀ {es : List Expr} {a : Expr},
    (Slice.vaList cs es).rejections.isEmpty = true → a ∈ es → (Slice.vaExpr cs false a).rejections.isEmpty = true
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
  check : (checkExpr e d true).rejections.isEmpty = true
  comp : (compExpr X.P.composites X.P.functions e).rejections.isEmpty = true
  /-- The symbols it refers to are the unit's used ones: it is part of a
  definition of the unit (`C.usedSyms`). -/
  refs : ∀ s ∈ C.exprRefs e, s ∈ C.usedSyms X.P
  /-- The checks of `va_start`, `va_end` and `va_arg` find nothing in it
  (`VaOk`): it is part of a definition's body (`Slice.checkVaUses`). -/
  va : VaOk X e

/-- The slice's checks of an operand of `e`, from `e`'s. -/
theorem SOk.child {X : Typed.Ctx} {e x : Expr} {d d' : Bool} (hs : SOk X e d) (hva : VaOk X x)
    (hc : (checkExpr x d' true).rejections.isEmpty = true) (hm : (compExpr X.P.composites X.P.functions x).rejections.isEmpty = true)
    (hsub : ∀ s ∈ C.exprRefs x, s ∈ C.exprRefs e) : SOk X x d' :=
  ⟨hc, hm, fun s h => hs.refs s (hsub s h), hva⟩

/-- The composite pass of an expression has no rejections only if that of
its node has none (`Slice.compExpr`). -/
theorem compNode_of {cs : Array Composite} {fs : Array FunctionDecl} {n : ExprNode} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} (h : (compExpr cs fs (.mk n ty c loc)).rejections.isEmpty = true) :
    (compNode cs fs loc n).rejections.isEmpty = true := by
  simpa only [compExpr] using h

/-- An object type of the slice: a scalar, structure or union, or an
array of either, or a floating type of the floats slice
(`Slice.checkObjTy` with `floats`). -/
def ObjTy (q : QualType) : Prop :=
  (Slice.QualType.object? q).isSome = true ∨ (Slice.QualType.compObject? q).isSome = true ∨
    (Slice.QualType.flt? q).isSome = true

/-! ### The volatile objects and values (volatile part (c))

The object and value types of the invariant at the flag `vo`: those of
the slice (`ObjTy`, `ValTy`), and with `vo`, the volatile objects of the
slice (`volObjTy`, with a volatile part) and the pointers to them that an
array's decay or pointer arithmetic on it gives (`VolPtrTy`). The slice
admits them (`Slice.volObjTy`, `Slice.volDecay`); an operand its volatile
check asks free of volatile parts (`freeOps`) has the strict facts
(`Res.strictIn`). -/

/-- The object shapes the volatile slice admits (`Slice.volObjTy`), with
`volatile` permitted but not required: an integer type of the slice
other than `_Bool`, or an array of a fixed, positive length of them (of
no `_Bool` either). `ObjTyV`'s second disjunct separately requires a
volatile part (`C.hasVolatile`). -/
abbrev volObjTy (q : QualType) : Bool := Slice.volObjTy q

/-- A pointer type, with the slice's qualifiers, whose target is a
`volObjTy` with a volatile part, such as `volatile int *`. In the volatile
slice of c-2c PR 2 such values come from a volatile array's decay and
pointer arithmetic on it. -/
def VolPtrTy (q : QualType) : Prop :=
  ∃ pq qs w, q = .mk (.pointer pq) qs w ∧ Slice.sliceQuals qs = true ∧ C.hasVolatile pq = true ∧ volObjTy pq = true

/-- The object types of the invariant at `vo`. -/
def ObjTyV (vo : Bool) (q : QualType) : Prop :=
  ObjTy q ∨ (vo = true ∧ C.hasVolatile q = true ∧ volObjTy q = true)

/-- The value types of the invariant at `vo`. -/
def ValTyV (vo : Bool) (q : QualType) : Prop :=
  ValTy q ∨ (vo = true ∧ VolPtrTy q)

theorem ObjTy.objTyV {vo : Bool} {q : QualType} (h : ObjTy q) : ObjTyV vo q := .inl h

theorem ValTy.valTyV {vo : Bool} {q : QualType} (h : ValTy q) : ValTyV vo q := .inl h

/-- **An object type of the invariant with no volatile part is one of the
slice.** -/
theorem ObjTyV.strict {vo : Bool} {q : QualType} (h : ObjTyV vo q) (hv : C.hasVolatile q = false) : ObjTy q :=
  h.resolve_right fun ⟨_, h', _⟩ => by rw [hv] at h'; cases h'

/-- **A value type of the invariant that is not a pointer to a volatile
object is one of the slice.** -/
theorem ValTyV.strict {vo : Bool} {q : QualType} (h : ValTyV vo q) (hv : ¬ VolPtrTy q) : ValTy q :=
  h.resolve_right fun ⟨_, h'⟩ => hv h'

/-- `ValTyV.strict`, for a type whose pointer target, if any, has no
volatile part. -/
theorem ValTyV.strict' {vo : Bool} {q : QualType} (h : ValTyV vo q)
    (hv : ∀ pq qs w, q = .mk (.pointer pq) qs w → C.hasVolatile pq = false) : ValTy q :=
  h.strict fun ⟨pq, qs, w, hq, _, h', _⟩ => by rw [hv pq qs w hq] at h'; cases h'

/-- `Typed`'s fact of an expression, at the flag `vo` (`Typed`'s `vol`):
as a value, `Typed.expr`, of a value type of the invariant (`ValTyV`);
as a designator, `Typed.lvalue`, of an object type of the invariant
(`ObjTyV`). -/
def Res (vo : Bool) (X : Typed.Ctx) (e : Expr) : Prop :=
  (e.cat = .rvalue → Typed.expr X e true false vo = true ∧ ValTyV vo e.ty) ∧
    (e.cat = .lvalue → Typed.lvalue X e true false vo = true ∧ ObjTyV vo e.ty)

/-- `Res` with the strict types of the slice (`ValTy`, `ObjTy`): what a
node proof uses when it needs strict type facts of an operand
(`Res.strict`). -/
def ResS (vo : Bool) (X : Typed.Ctx) (e : Expr) : Prop :=
  (e.cat = .rvalue → Typed.expr X e true false vo = true ∧ ValTy e.ty) ∧
    (e.cat = .lvalue → Typed.lvalue X e true false vo = true ∧ ObjTy e.ty)

/-- **`Res` of an expression whose type has no volatile part and is not a
pointer to a volatile object** (`VolPtrTy`) is `ResS`. -/
theorem Res.strict {vo : Bool} {X : Typed.Ctx} {e : Expr} (h : Res vo X e) (hn : C.hasVolatile e.ty = false)
    (hp : ¬ VolPtrTy e.ty) : ResS vo X e :=
  ⟨fun hc => ⟨(h.1 hc).1, (h.1 hc).2.strict hp⟩, fun hc => ⟨(h.2 hc).1, (h.2 hc).2.strict hn⟩⟩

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

theorem ObjTy.quals {q : QualType} (h : ObjTy q) : Slice.sliceQuals q.quals = true :=
  h.elim object_quals fun h => h.elim compObject_quals flt_quals

/-- **The two views agree on an object type of the slice**: `sliceV? q =
slice? q`, `some` on the slice's integer and pointer object types, `none`
on an array, a structure or union and a floating type. -/
theorem ObjTy.sliceV {q : QualType} (h : ObjTy q) : Slice.QualType.sliceV? q = Slice.QualType.slice? q := by
  obtain ⟨t, qs, w⟩ := q
  apply sliceV_eq
  rcases h with h | h | h
  · cases t
    case array e n => exact .inr ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    all_goals exact .inl (by simpa [Slice.QualType.object?] using h)
  · refine .inr ⟨fun k hk => ?_, fun p hp => ?_⟩
    · simp only [QualType.ty] at hk; subst hk; simp [Slice.QualType.compObject?] at h
    · simp only [QualType.ty] at hp; subst hp; simp [Slice.QualType.compObject?] at h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have hv := (flt_parts hk).2.1
    simp only [QualType.ty] at hv; subst hv
    exact .inr ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem ObjTy.sliceAt {vo : Bool} {q : QualType} (h : ObjTy q) :
    Slice.QualType.sliceAt? vo q = Slice.QualType.slice? q := sliceAt_eq h.sliceV

/-! ### No volatile part

`C.hasVolatile q` is `false` (`q` is not volatile-qualified, nor, for an
array, its elements, C17 6.7.3p10) when `q` has a slice type
(`slice_hasVolatile`), an element type (`elem_hasVolatile`), an object
type (`object_hasVolatile`, `ObjTy.hasVolatile`), or is the target of a
pointer of a slice type (`ptr_hasVolatile`, `slice_ptr_hasVolatile`).
`C.hasVolatile` does not look into the members of a structure or union;
those are the composite table's checks. -/

theorem slice_hasVolatile {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ) :
    C.hasVolatile q = false := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  have hv := Lower.slice_nonvol h
  simp only [QualType.quals] at hv
  rcases Lower.ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨p, τ', rfl, -⟩ <;> simp [C.hasVolatile, hv]

theorem elem_hasVolatile : ∀ {q : QualType} {τ : Ty}, Slice.QualType.elem? q = some τ → C.hasVolatile q = false
  | .mk (.array e (.fixed n)) qs w, τ, h => by
    simp only [Slice.QualType.elem?] at h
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
theorem ptr_hasVolatile {p : QualType} {τ : Ty} (h : Slice.CType.slice? (.pointer p) = some τ) :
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
theorem slice_ptr_hasVolatile {q p : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ)
    (hp : q.ty = .pointer p) : C.hasVolatile p = false := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  simp only [QualType.ty] at hp; subst hp
  exact ptr_hasVolatile ht

theorem object_hasVolatile : ∀ {q : QualType} {tn : Ty × Nat}, Slice.QualType.object? q = some tn →
    C.hasVolatile q = false
  | .mk (.array (.mk et eq ew) (.fixed n)) qs w, tn, h => by
    have ih : ∀ tn, Slice.QualType.object? (.mk et eq ew) = some tn → C.hasVolatile (.mk et eq ew) = false :=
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
theorem ObjTy.hasVolatile {q : QualType} (h : ObjTy q) : C.hasVolatile q = false := by
  obtain ⟨t, qs, w⟩ := q
  have hq : qs.volatile = false := sliceQuals_vol h.quals
  rcases h with h | h | h
  · obtain ⟨tn, htn⟩ := Option.isSome_iff_exists.1 h
    exact object_hasVolatile htn
  · cases t
    case array e len =>
      obtain ⟨et, eq, ew⟩ := e
      cases et <;> cases len <;> simp [Slice.QualType.compObject?] at h
      simp [C.hasVolatile, hq, sliceQuals_vol h.1.2]
    all_goals simp [C.hasVolatile, hq]
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have := (flt_parts hk).2.1
    simp only [QualType.ty] at this; subst this
    simp [C.hasVolatile, hq]

theorem ValTy.hasVolatile {q : QualType} (h : ValTy q) : C.hasVolatile q = false := by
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

/-- An object type of the slice is not a pointer to a volatile object. -/
theorem ObjTy.not_volPtr {q : QualType} (h : ObjTy q) : ¬ VolPtrTy q := by
  rintro ⟨pq, qs, w, rfl, -, hv, -⟩
  rcases h with h | h | h
  · obtain ⟨tn, htn⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 (by simpa only [Slice.QualType.object?] using htn)
    rw [slice_ptr_hasVolatile hσ rfl] at hv; cases hv
  · simp [Slice.QualType.compObject?] at h
  · simp [Slice.QualType.flt?] at h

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

theorem sliceV_of_eq {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ) :
    Slice.QualType.sliceV? q = Slice.QualType.slice? q := sliceV_of_isSome (by rw [h]; rfl)

/-- The agreement as a rewrite, for `vo_simp` (its premise discharged by
`vo_disch`). -/
theorem sliceV_agree {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Slice.QualType.sliceV? q = Slice.QualType.slice? q := h

theorem tyOf_match_vo {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.tyOf.match_1 (fun _ => Option Ty) vo (fun _ => Slice.QualType.slice? q) (fun _ => Slice.QualType.sliceV? q) =
      Slice.QualType.slice? q := by
  cases vo
  · rfl
  · exact h

theorem tyOf_vo {e : Expr} (h : Slice.QualType.sliceV? e.ty = Slice.QualType.slice? e.ty) :
    Typed.tyOf e vo = Typed.tyOf e := tyOf_match_vo h

theorem isInt_vo {e : Expr} (h : Slice.QualType.sliceV? e.ty = Slice.QualType.slice? e.ty) :
    Typed.isInt e vo = Typed.isInt e := by simp only [Typed.isInt, tyOf_vo h]

theorem isPtr_vo {e : Expr} (h : Slice.QualType.sliceV? e.ty = Slice.QualType.slice? e.ty) :
    Typed.isPtr e vo = Typed.isPtr e := by simp only [Typed.isPtr, tyOf_vo h]

theorem isScalar_vo {e : Expr} (h : Slice.QualType.sliceV? e.ty = Slice.QualType.slice? e.ty) :
    Typed.isScalar e vo = Typed.isScalar e := by simp only [Typed.isScalar, tyOf_vo h]

theorem qIsInt_vo {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.qIsInt q vo = Typed.qIsInt q := by
  simp only [Typed.qIsInt, tyOf_match_vo h]

theorem qIsPtr_vo {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.qIsPtr q vo = Typed.qIsPtr q := by
  simp only [Typed.qIsPtr, tyOf_match_vo h]

theorem qIsIntTy_vo {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.qIsIntTy q vo = Typed.qIsIntTy q := by
  simp only [Typed.qIsIntTy, tyOf_match_vo h]

theorem isIntTy_vo {e : Expr} (h : Slice.QualType.sliceV? e.ty = Slice.QualType.slice? e.ty) :
    Typed.isIntTy e vo = Typed.isIntTy e := qIsIntTy_vo h

theorem qIsBool_vo {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.qIsBool q vo = Typed.qIsBool q := by
  simp only [Typed.qIsBool, tyOf_match_vo h]

theorem constOk_vo {q : QualType} {v : Int} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.constOk q v vo = Typed.constOk q v := by
  simp only [Typed.constOk, tyOf_match_vo h]

theorem sigTyOk_vo {q : QualType} (h : Slice.QualType.sliceV? q = Slice.QualType.slice? q) :
    Typed.sigTyOk q vo = Typed.sigTyOk q := by
  simp only [Typed.sigTyOk, tyOf_match_vo h]

theorem rightOk_vo {op : ArithOp} {a b : Expr} (ha : Slice.QualType.sliceV? a.ty = Slice.QualType.slice? a.ty)
    (hb : Slice.QualType.sliceV? b.ty = Slice.QualType.slice? b.ty) : Typed.rightOk op a b vo = Typed.rightOk op a b := by
  simp only [Typed.rightOk, tyOf_vo ha, tyOf_vo hb, isIntTy_vo hb]

theorem rightOkC_vo {op : ArithOp} {r : Expr} {ct : QualType}
    (hr : Slice.QualType.sliceV? r.ty = Slice.QualType.slice? r.ty)
    (hc : Slice.QualType.sliceV? ct = Slice.QualType.slice? ct) : Typed.rightOkC op r ct vo = Typed.rightOkC op r ct := by
  simp only [Typed.rightOkC, tyOf_vo hr, isIntTy_vo hr, tyOf_match_vo hc]

theorem sameVal_vo {a b : QualType} (ha : Slice.QualType.sliceV? a = Slice.QualType.slice? a)
    (hb : Slice.QualType.sliceV? b = Slice.QualType.slice? b) : Typed.sameVal a b vo = Typed.sameVal a b := by
  simp only [Typed.sameVal, tyOf_match_vo ha, tyOf_match_vo hb]

theorem retMatches_vo {f : FunType} {ty : QualType} {fl : Bool}
    (hf : Slice.QualType.sliceV? f.ret = Slice.QualType.slice? f.ret)
    (ht : Slice.QualType.sliceV? ty = Slice.QualType.slice? ty) : Typed.retMatches f ty fl vo = Typed.retMatches f ty fl := by
  cases fl <;> simp only [Typed.retMatches, tyOf_match_vo hf, tyOf_match_vo ht] <;> rfl

theorem funTypeOk_vo {f : FunType} {fl : Bool}
    (hp : ∀ q ∈ f.params, Slice.QualType.sliceV? q = Slice.QualType.slice? q)
    (hr : Slice.QualType.sliceV? f.ret = Slice.QualType.slice? f.ret) : Typed.funTypeOk f fl vo = Typed.funTypeOk f fl := by
  have hall : ∀ g : QualType → Bool, f.params.all (fun q => Typed.sigTyOk q vo || g q) = f.params.all (fun q => Typed.sigTyOk q || g q) := by
    intro g; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall_congr' fun q => imp_congr_right fun hq => by rw [sigTyOk_vo (hp q hq)]
  have hall' : f.params.all (Typed.sigTyOk · vo) = f.params.all (Typed.sigTyOk ·) := by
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

theorem checkObjTy_ok {loc : SrcPos} {w : String} {q : QualType}
    (h : (Slice.checkObjTy loc w q true).rejections.isEmpty = true) : ObjTy q := by
  unfold Slice.checkObjTy at h
  unfold ObjTy
  cases ho : Slice.QualType.object? q <;> cases hc : Slice.QualType.compObject? q <;>
    cases hf : Slice.CType.fnTyOut q.ty <;> cases hf' : Slice.QualType.flt? q <;> simp_all [reject_ne]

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
  ⟨checkExpr_disc d hn ha ▸ hs.check, hs.comp, hs.refs, hs.va⟩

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

/-- `Slice.checkObjTyV` (with `floats`) admits an object type of the
slice, or a volatile object of the slice (c-2c). -/
theorem checkObjTyV_ok {loc : SrcPos} {w : String} {q : QualType}
    (h : (Slice.checkObjTyV loc w q true).rejections.isEmpty = true) :
    ObjTy q ∨ (C.hasVolatile q = true ∧ volObjTy q = true) := by
  unfold Slice.checkObjTyV at h
  cases hv : C.hasVolatile q
  · rw [hv] at h; exact .inl (checkObjTy_ok (by simpa using h))
  · rw [hv] at h
    cases ho : Slice.volObjTy q
    · rw [ho] at h; simp [reject_append_ne'] at h
    · exact .inr ⟨rfl, ho⟩

/-- A volatile array's decay, or pointer arithmetic on it, that the slice
admits (`Slice.volDecay`) has a pointer to a volatile object's type. -/
theorem volDecay_volPtr {n : ExprNode} {ty : QualType} (h : Slice.volDecay n ty = true) : VolPtrTy ty := by
  unfold Slice.volDecay at h
  split at h
  all_goals first
    | (simp only [Bool.and_eq_true] at h; exact ⟨_, _, _, rfl, h.1.1, h.1.2, h.2⟩)
    | (cases h)

/-- **What `checkExpr` says of one node** other than a floating constant:
its form is in the slice, its operands' checks (`checkNode`) find
nothing, and it has a slice type, a floating type or `void`, or, a
designator, an object type of the slice, or (c-2c) a volatile object of the slice
or a volatile array's decay (`Slice.volDecay`). -/
theorem checkExpr_mk {n : ExprNode} {ty : QualType} {c : ValueCat} {loc : SrcPos}
    (h : (checkExpr (.mk n ty c loc) false true).rejections.isEmpty = true)
    (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) :
    Slice.ExprNode.forbidden? n = none ∧ (checkNode loc ty n true).rejections.isEmpty = true ∧
      ((Desig n ∧ (ObjTy ty ∨ (C.hasVolatile ty = true ∧ volObjTy ty = true))) ∨
        (¬ Desig n ∧ (ValTy ty ∨ (Slice.volDecay n ty = true ∧ VolPtrTy ty)))) := by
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
         rcases hv with ((hv | hv) | hv) | hv
         · exact .inl (.inl hv)
         · exact .inl (.inr (.inl hv))
         · exact .inl (.inr (.inr hv))
         · exact .inr ⟨hv, volDecay_volPtr hv⟩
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

/-- A value type of the slice is not a pointer to a volatile object. -/
theorem ValTy.not_volPtr {q : QualType} (h : ValTy q) : ¬ VolPtrTy q := by
  rintro ⟨pq, qs, w, rfl, -, hv, -⟩
  rcases h.cases with h | ⟨k, h, -⟩ | ⟨p, τ, h, hs⟩ | ⟨k, h, -⟩
  · cases h
  · cases h
  · simp only [QualType.ty, CType.pointer.injEq] at h; subst h
    rw [slice_ptr_hasVolatile hs rfl] at hv; cases hv
  · cases h

/-- An operand free of volatile parts (`Slice.volFreeOperand`) has a type
with no volatile part that is not a pointer to a volatile object. -/
theorem volFree_nonvol {e : Expr} (h : Slice.volFreeOperand e = true) :
    C.hasVolatile e.ty = false ∧ ¬ VolPtrTy e.ty := by
  simp only [Slice.volFreeOperand, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  rintro ⟨pq, qs, w, he, -, hv, -⟩
  have := h.2
  rw [he] at this
  simp [Slice.volPointee, hv] at this

/-- The operands a node's volatile check (`Slice.ExprNode.volForbidden?`)
asks to be free of volatile parts: all of them (`volOperands`) but a
read's, a decay's and `*`'s operand, pointer arithmetic's pointer, and an
assignment's left operand. -/
def freeOps : ExprNode → List Expr
  | .conv .lvalue _ .. | .conv .arrayDecay _ .. | .deref _ _ => []
  | .ptrAdd _ i _ _ => [i]
  | .assign _ r => [r]
  | .addrOf e => [e]
  | n => Slice.ExprNode.volOperands n

/-- The slice's forms admit a node only if its volatile check does. -/
theorem volForbidden_none {n : ExprNode} (h : Slice.ExprNode.forbidden? n = none) :
    Slice.ExprNode.volForbidden? n = none := by
  unfold Slice.ExprNode.forbidden? at h
  split at h <;> (try split at h) <;> simp_all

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
  | addrOf e =>
    simp only [freeOps, List.mem_singleton] at hx; subst hx
    simp only [Slice.ExprNode.volForbidden?] at h
    split at h
    · cases h
    · simp_all [Slice.volFreeOperand]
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

/-- `Res.strict` on an operand free of volatile parts. -/
theorem Res.strictOf {vo : Bool} {X : Typed.Ctx} {e : Expr} (h : Res vo X e) (hv : Slice.volFreeOperand e = true) :
    ResS vo X e :=
  h.strict (volFree_nonvol hv).1 (volFree_nonvol hv).2

/-- `Res.strict` on an operand of a node the slice admits that its
volatile check asks free (`freeOps`). -/
theorem Res.strictIn {vo : Bool} {X : Typed.Ctx} {x : Expr} {n : ExprNode} {ty : QualType} {c : ValueCat}
    {loc : SrcPos} {d : Bool} (h : Res vo X x) (hs : SOk X (.mk n ty c loc) d) (hx : x ∈ freeOps n)
    (hn : ∀ v, n ≠ .floatConst v := by intro _ h; cases h) : ResS vo X x :=
  h.strictOf (SOk.free hs hn x hx)

/-! ### Volatile objects and pointers to them -/

/-- The element type of a volatile object of the slice (`Slice.volObjTy`)
at `vol := true`: an integer or array element type, no function. -/
theorem volObjTy_elemV : ∀ {q : QualType}, Slice.volObjTy q = true →
    ∃ τ, Slice.QualType.elemV? q = some τ ∧ ∀ r ps, τ ≠ .fn r ps
  | .mk (.array e (.fixed n)) _ _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨τ, hτ, -⟩ := volObjTy_elemV h.2
    refine ⟨.arr τ n, ?_, fun _ _ h => by cases h⟩
    simp [Slice.QualType.elemV?, h.1.1, h.1.2, hτ]
  | .mk (.int k) _ _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true] at h
    exact ⟨.int k, by simp [Slice.QualType.elemV?, Slice.CType.sliceV?, Slice.volOkTy, h.1, h.2], fun _ _ h => by cases h⟩
  | .mk (.array _ .incomplete) _ _, h | .mk (.array _ (.variable _)) _ _, h
  | .mk (.array _ .unspecified) _ _, h
  | .mk .void _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h | .mk (.complex _) _ _, h
  | .mk (.function _) _ _, h | .mk (.composite _) _ _, h | .mk .nullptr _ _, h
  | .mk (.pointer _) _ _, h | .mk (.atomic ..) _ _, h => by simp [Slice.volObjTy] at h


theorem sliceQualsAt_of {q : Quals} (h : Slice.sliceQuals q = true) : Slice.sliceQualsAt true q = true := by
  simp only [Slice.sliceQuals, Slice.sliceQualsAt, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  simp [h]

/-- **A pointer to a volatile object of the slice is a pointer of
`sliceV?`**, to no function. -/
theorem VolPtrTy.sliceV {q : QualType} (h : VolPtrTy q) :
    ∃ τ, Slice.QualType.sliceV? q = some (.ptr τ) ∧ ∀ r ps, τ ≠ .fn r ps := by
  obtain ⟨pq, qs, w, rfl, hq, -, ho⟩ := h
  obtain ⟨τ, hτ, hnf⟩ := volObjTy_elemV ho
  refine ⟨τ, ?_, hnf⟩
  obtain ⟨t, pqs, pw⟩ := pq
  have hq' := sliceQualsAt_of hq
  cases t <;> simp_all [Slice.QualType.sliceV?, Slice.volObjTy, Slice.CType.sliceV?, Slice.volOkTy]

theorem VolPtrTy.qIsPtr {q : QualType} (h : VolPtrTy q) : Typed.qIsPtr q true = true := by
  obtain ⟨τ, hτ, hnf⟩ := h.sliceV
  cases τ <;> simp_all [Typed.qIsPtr]

theorem VolPtrTy.isPtr {e : Expr} (h : VolPtrTy e.ty) : Typed.isPtr e true = true := by
  obtain ⟨τ, hτ, hnf⟩ := h.sliceV
  cases τ <;> simp_all [Typed.isPtr, Typed.tyOf]

theorem erase_int {t : CType} {k : IntKind} (h : t.erase = .int k) : t = .int k := by
  cases t <;> simp_all [CType.erase]

theorem erase_pointer {t : CType} {p : QualType} (h : t.erase = .pointer p) : ∃ p', t = .pointer p' := by
  cases t <;> simp_all [CType.erase]

/-- **The value of a volatile object of the slice**: a value type of the
slice `ty` of its type up to typedef names and the object's qualifiers
has its slice type at `vol := true`. -/
theorem volRead {q ty : QualType} (hq : Slice.volObjTy q = true) (hv : ValTy ty)
    (hTe : ty.ty.erase = q.ty.erase) :
    Slice.QualType.sliceV? ty = Slice.QualType.sliceV? q ∧ (Slice.QualType.sliceV? q).isSome = true := by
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
    simp [Slice.QualType.slice?, Slice.QualType.sliceV?, Slice.CType.sliceV?, Slice.CType.slice?, Slice.volOkTy, htq, hq.1, hq.2]
  case array e n =>
    exfalso
    rcases ValTy.cases hv with h | ⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ <;>
      simp only [QualType.ty] at h <;> subst h <;> simp [CType.erase] at hTe
  all_goals simp [Slice.volObjTy] at hq

/-- A volatile object of the slice has no floating type. -/
theorem volObjTy_flt {q : QualType} (h : Slice.volObjTy q = true) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp_all [Slice.volObjTy, Slice.QualType.flt?]

/-- A volatile object of the slice is of no floating type. -/
theorem volObjTy_nf {q : QualType} (h : Slice.volObjTy q = true) : ∀ k, q.ty ≠ .float k := by
  obtain ⟨t, qs, w⟩ := q
  intro k hk; simp only [QualType.ty] at hk; subst hk; simp [Slice.volObjTy] at h

/-- A value type of the slice is no pointer to an object with a volatile
part. -/
theorem ValTy.volPointee {q : QualType} (h : ValTy q) : Slice.volPointee q = false := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case pointer p =>
    rcases ValTy.cases h with h' | ⟨_, h', -⟩ | ⟨_, τ, h', hτ⟩ | ⟨_, h', -⟩ <;> simp only [QualType.ty] at h' <;> cases h'
    simpa [Slice.volPointee] using slice_ptr_hasVolatile hτ rfl
  all_goals rfl

theorem VolPtrTy.volPointee {q : QualType} (h : VolPtrTy q) : Slice.volPointee q = true := by
  obtain ⟨pq, qs, w, rfl, -, hv, -⟩ := h
  simpa [Slice.volPointee] using hv

/-- `C.hasVolatile` up to typedef names. -/
theorem hasVolatile_erase : ∀ q : QualType, C.hasVolatile q.erase = C.hasVolatile q
  | .mk (.array e n) q w => by
    simp only [QualType.erase, CType.erase, C.hasVolatile, hasVolatile_erase e]
  | .mk (.int _) _ _ | .mk .void _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _ | .mk (.complex _) _ _
  | .mk (.pointer _) _ _ | .mk (.function _) _ _ | .mk (.composite _) _ _ | .mk .nullptr _ _
  | .mk (.atomic ..) _ _ => by simp [QualType.erase, CType.erase, C.hasVolatile]

/-- **A value of a pointer type to a volatile object is of no value type
of the slice up to typedef names**. -/
theorem ValTyV.strict_erase {a b : QualType} (ha : ValTyV true a) (hb : ValTy b) (h : a.ty.erase = b.ty.erase) :
    ValTy a := by
  refine ha.strict fun hp => ?_
  obtain ⟨pq, qs, w, hq, -, hv, -⟩ := hp
  rw [hq] at h
  change (CType.pointer pq).erase = b.ty.erase at h
  simp only [CType.erase] at h
  rcases ValTy.cases hb with h' | ⟨_, h', -⟩ | ⟨pb, τ, h', hτ⟩ | ⟨_, h', -⟩ <;> rw [h'] at h <;>
    simp [CType.erase] at h
  have := slice_ptr_hasVolatile hτ h'
  rw [← hasVolatile_erase, ← h, hasVolatile_erase, hv] at this
  cases this

end VerifiedCC.Proof.WellTyped
