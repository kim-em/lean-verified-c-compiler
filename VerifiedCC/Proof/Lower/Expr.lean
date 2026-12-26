/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Monad
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Frontend.CopyFacts
import VerifiedCC.Frontend.ElemFacts

/-!
# The lowering of expressions does not fail on `Typed` expressions

Part of `Lower.total` (`docs/design/COMPILER-ARCH.md`, *Lowering*,
*Totality*): on an expression with the typing facts of `Typed`, in a
lowering context compatible with the typing context (`Compat`), the
lowering of the expression succeeds from every state with `OutOk` and
keeps it (`Succ`), and when the expression's type is in the slice its
value has the lowered type of that slice type (`ValOk`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- The width of an integer kind on x86-64 (its size, from the
frontend's layout). -/
def kbits (k : IntKind) : Bits :=
  match (Target.x86_64_linux.intLayout k).size with
  | 1 => .b8 | 2 => .b16 | 4 => .b32 | _ => .b64

/-- The lowered type of a slice type. -/
def sty : Ty → Sty
  | .int k => .int (kbits k) (Target.x86_64_linux.isSigned k)
  | .ptr _ => .ptr
  | .comp _ => .ptr
  | .void => .ptr
  | .fn _ _ => .ptr
  -- Only a pointer's target, never a value's type (`Slice.Ty.arr`).
  | .arr _ _ => .ptr
  -- Only a pointer's target or an array's element, never a value's type
  -- (`Slice.Ty.flt`: a floating value's type is `Slice.QualType.flt?`'s).
  | .flt _ => .ptr
  -- Only a pointer's target or an array's element, never a value's type
  -- (`Slice.Ty.vla`, a run-time length, with `Typed`'s `vla` flag only).
  | .vla _ => .ptr

theorem slice_ty {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ qs.volatile = false ∧ Slice.CType.slice? es t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.slice?] at h
  split at h
  · rename_i hq
    simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨t, qs, w, rfl, hq.1.1, h⟩
  · cases h

/-- A slice type is not volatile (`Slice.sliceQuals`). -/
theorem slice_nonvol {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) : q.quals.volatile = false := by
  obtain ⟨t, qs, w, rfl, hv, -⟩ := slice_ty h; exact hv

/-- The operands of a structure assignment the slice admits are not
volatile (`Slice.aggAssignShape`). -/
theorem aggAssignShape_nonvol {ty rty : QualType} {l e : Ast.Expr} (h : Slice.aggAssignShape ty l e rty = true) :
    l.ty.quals.volatile = false ∧ e.ty.quals.volatile = false := by
  unfold Slice.aggAssignShape at h; split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1.2, h.2⟩
  · cases h

theorem ctype_slice {es : Array EnumInfo} {t : CType} {τ : Ty} (h : Slice.CType.slice? es t = some τ) :
    (∃ k, Slice.intKindOk k = true ∧ (t = .int k ∨ ∃ e, t = .enum e ∧ Slice.enumSliceKind? es e = some k) ∧
      τ = .int k) ∨ ∃ q τ', t = .pointer q ∧ τ = .ptr τ' := by
  unfold Slice.CType.slice? at h
  split at h
  · rename_i k
    split at h
    · cases h; exact .inl ⟨k, by assumption, .inl rfl, rfl⟩
    · cases h
  · rename_i e
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨k, Slice.enumSliceKind?_ok hk, .inr ⟨e, rfl, hk⟩, rfl⟩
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

/-- A slice type is no structure or union (those are only pointees). -/
theorem slice_ne_comp {es : Array EnumInfo} {q : QualType} {c : Nat} (h : Slice.QualType.slice? es q = some (.comp c)) : False := by
  obtain ⟨t, qs, w, -, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'

/-- A slice type is not `void` (which is only a pointee). -/
theorem slice_ne_voidTy {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.slice? es q = some .void) : False := by
  obtain ⟨t, qs, w, -, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'

/-- A slice type is not an array (which is only a pointee). -/
theorem slice_ne_arr {es : Array EnumInfo} {q : QualType} {t : Ty} {n : Nat} (h : Slice.QualType.slice? es q = some (.arr t n)) : False := by
  obtain ⟨t, qs, w, -, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'

/-- A slice type is not a floating type (`Slice.Ty.flt`, only a pointee
or an array's element, #869). -/
theorem slice_ne_flt {es : Array EnumInfo} {q : QualType} {k : FloatKind} (h : Slice.QualType.slice? es q = some (.flt k)) : False := by
  obtain ⟨t, qs, w, -, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'

/-- A run-time length (`Slice.Ty.vla`) is no slice type. -/
theorem slice_ne_vla {es : Array EnumInfo} {q : QualType} {t : Ty} (h : Slice.QualType.slice? es q = some (.vla t)) : False := by
  obtain ⟨t, qs, w, -, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'

/-- A pointer of the slice: to a structure or union, to `void`, to a
slice type, to an unqualified `float` or `double` (#869), or to an array
of a fixed, positive length of them (`Slice.QualType.elem?`). -/
theorem ptr_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.CType.slice? es (.pointer q) = some τ) :
    (∃ c qs w, q = .mk (.composite c) qs w ∧ τ = .ptr (.comp c)) ∨
      (∃ qs w, q = .mk .void qs w ∧ τ = .ptr .void) ∨
      (∃ τ', Slice.QualType.elem? es q = some τ' ∧ τ = .ptr τ') ∨
      ∃ f qs w r ps, q = .mk (.function f) qs w ∧ τ = .ptr (.fn r ps) := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case composite c =>
    left
    simp only [Slice.CType.slice?] at h
    split at h
    · cases h; exact ⟨c, qs, w, rfl, rfl⟩
    · cases h
  case void =>
    right; left
    simp only [Slice.CType.slice?] at h
    split at h
    · cases h; exact ⟨qs, w, rfl, rfl⟩
    · cases h
  case function f =>
    right; right; right
    obtain ⟨r, ps, v, p⟩ := f
    simp only [Slice.CType.slice?] at h
    split at h
    · split at h
      · cases h; exact ⟨_, qs, w, _, _, rfl, rfl⟩
      · cases h
    · cases h
  all_goals
    right; right; left
    simp only [Slice.CType.slice?, Option.map_eq_some_iff] at h
    obtain ⟨σ, h1, h2⟩ := h
    exact ⟨σ, h1, h2.symm⟩

/-- No slice type is a function type: `Slice.Ty.fn` is only a pointee. -/
theorem slice_ne_fn {es : Array EnumInfo} {q : QualType} {r : Slice.Ty} {ps : Slice.TyList} :
    Slice.QualType.slice? es q ≠ some (.fn r ps) := by
  intro h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'

/-- No element type of the slice (`Slice.QualType.elem?`) is a function
type. -/
theorem elem_ne_fn {es : Array EnumInfo} {q : QualType} {r : Slice.Ty} {ps : Slice.TyList} :
    Slice.QualType.elem? es q ≠ some (.fn r ps) := by
  intro h
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | array e n =>
    cases n with
    | fixed n =>
      rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hc
      · rw [Slice.elem_arr_comp] at h; split at h <;> cases h
      · rw [Slice.elem_arr hc] at h
        split at h
        · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.1 h; cases h'
        · cases h
    | _ => simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | float k =>
    cases k <;> simp only [Slice.QualType.elem?] at h <;> split at h <;> cases h
  | _ =>
    simp only [Slice.QualType.elem?] at h
    split at h
    · rcases ctype_slice h with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'
    · cases h

/-- A slice `CType` is a pointer to a function exactly when its slice
type is one (`Slice.Ty.isFnPtr`, fn-ptr F3a). -/
theorem isFnPtr_ctypeSlice {es : Array EnumInfo} {t : CType} {τ : Slice.Ty} (ht : Slice.CType.slice? es t = some τ) :
    isFnPtr t = τ.isFnPtr := by
  rcases ctype_slice ht with ⟨k, -, hk', rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · rcases hk' with rfl | ⟨_, rfl, -⟩ <;> rfl
  · rcases ptr_slice ht with ⟨c, qs', w', rfl, h'⟩ | ⟨qs', w', rfl, h'⟩ | ⟨τ'', h1, h'⟩ | ⟨f, qs', w', r, ps, rfl, h'⟩
    · cases h'; rfl
    · cases h'; rfl
    · cases h'
      obtain ⟨t'', qs'', w''⟩ := q'
      have hnf : ∀ f, t'' ≠ .function f := by
        rintro f rfl; simp [Slice.QualType.elem?, Slice.CType.slice?] at h1
      cases τ' with
      | fn r ps => exact absurd h1 elem_ne_fn
      | _ =>
        cases t'' <;> first | rfl | exact absurd rfl (hnf _)
    · cases h'; rfl

/-- A slice type is a pointer to a function exactly when its slice type
is one (`Slice.Ty.isFnPtr`, fn-ptr F3a). -/
theorem isFnPtr_slice {es : Array EnumInfo} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? es q = some τ) :
    isFnPtr q.ty = τ.isFnPtr := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  exact isFnPtr_ctypeSlice ht

/-- A type holding no pointer to a function (`Slice.CType.fnPtrHeld`)
is no pointer to a function. -/
theorem isFnPtr_noFn {t : CType} (h : Slice.CType.fnPtrHeld t = false) : isFnPtr t = false := by
  unfold isFnPtr
  split
  · simp [Slice.CType.fnPtrHeld] at h
  · rfl

/-- An object or `void` pointer of the typing (`Typed.qIsPtr`): a pointer
slice type whose pointee is no function (fn-ptr F3a). -/
theorem qIsPtr_inv {es : Array EnumInfo} {q : QualType} (h : Typed.qIsPtr es q = true) :
    ∃ τ, Slice.QualType.slice? es q = some (.ptr τ) ∧ ∀ r ps, τ ≠ .fn r ps := by
  unfold Typed.qIsPtr at h
  cases hq : Slice.QualType.slice? es q with
  | none => rw [hq] at h; cases h
  | some σ =>
    rw [hq] at h
    cases σ with
    | ptr τ =>
      cases τ with
      | fn => simp at h
      | _ => exact ⟨_, rfl, fun _ _ h => by cases h⟩
    | _ => cases h

theorem isPtr_inv {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isPtr es e = true) :
    ∃ τ, Slice.QualType.slice? es e.ty = some (.ptr τ) ∧ ∀ r ps, τ ≠ .fn r ps :=
  qIsPtr_inv (q := e.ty) h

theorem isFnPtr_ptr_obj {τ : Ty} (h : ∀ r ps, τ ≠ .fn r ps) : (Ty.ptr τ).isFnPtr = false := by
  cases τ <;> first | rfl | exact absurd rfl (h _ _)

/-- The lowering's scalar type of an integer kind of the slice. -/
theorem styOf?_int {es : Array EnumInfo} {k : IntKind} (hk : Slice.intKindOk k = true) :
    styOf? es Target.x86_64_linux (.int k) = some (sty (.int k)) := by
  cases k <;> first | rfl | cases hk

/-- The lowering's scalar type of a slice type. -/
theorem styOf?_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    styOf? es Target.x86_64_linux q.ty = some (sty τ) := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨k, hk, rfl | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · exact styOf?_int hk
  · simp only [QualType.ty, styOf?, he, Option.bind_some]
    cases k <;> first | exact absurd rfl (Slice.enumSliceKind?_ne_bool he) | rfl | cases hk
  · rfl

theorem alignOf_slice {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    (C.alignOf Target.x86_64_linux es q.ty).isSome := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨k, hk, hk' | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · subst hk'; rfl
  · simp [QualType.ty, C.alignOf, C.scalarAlign, Slice.enumSliceKind?_enumKind he]
  · rfl

/-! ### The lowering's flag on the slice's types

`styOf?` with `floats` differs from `styOf?` without only on floating
types (`styOf?_true`, for a C type that is not floating), so it agrees
with it on every slice type (`slice_not_float`), and `sigOf?` agrees on
every signature with `Typed.funTypeOk f false = true`, the typing
without the floats slice (`sigOf?_fl`). -/

theorem styOf?_true {es : Array EnumInfo} {T : Target} {c : CType} (h : ∀ k, c ≠ .float k) : styOf? es T c true = styOf? es T c := by
  cases c with
  | int k => cases k <;> rfl
  | enum e => rfl
  | float k => exact absurd rfl (h k)
  | _ => rfl

theorem slice_not_float {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) : ∀ k, q.ty ≠ .float k := by
  intro k hk
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hk; subst hk
  simp [Slice.QualType.slice?, Slice.CType.slice?] at h

/-- `styOf?` of a slice type, with or without `floats`. -/
theorem styOf?_sliceFl {es : Array EnumInfo} {q : QualType} {τ : Ty} {fl : Bool} (h : Slice.QualType.slice? es q = some τ) :
    styOf? es Target.x86_64_linux q.ty fl = some (sty τ) := by
  cases fl
  · exact styOf?_slice h
  · rw [styOf?_true (slice_not_float h), styOf?_slice h]

theorem succ_styOf {es : Array EnumInfo} {q : QualType} {τ : Ty} {fl : Bool} (h : Slice.QualType.slice? es q = some τ) :
    Succ (styOf es Target.x86_64_linux q fl) (· = sty τ) := by
  unfold styOf; rw [styOf?_sliceFl h]; exact Succ.pure rfl

theorem succ_alignOfQ {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Succ (alignOfQ Target.x86_64_linux es q) (fun _ => True) := by
  unfold alignOfQ
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (alignOf_slice h)
  rw [ha]; exact Succ.pure trivial

theorem succ_asTy {t : Sty} {v : AExpr} (h : v.1 = t) : Succ (asTy t v) (fun _ => True) := by
  unfold asTy; rw [dite_eq_left h]; exact Succ.pure trivial

/-- An integer type of the intermediate languages. -/
def IsIntSty (t : Sty) : Prop := ∃ w s, t = .int w s

theorem isIntSty_int (w : Bits) (s : Bool) : IsIntSty (.int w s) := ⟨w, s, rfl⟩

theorem succ_asInt {v : AExpr} {w : Bits} {s : Bool} (h : v.1 = .int w s) :
    Succ (asInt v) (fun r => r.1 = w ∧ r.2.1 = s) := by
  obtain ⟨t, e⟩ := v
  cases h
  exact Succ.pure ⟨rfl, rfl⟩

theorem succ_asInt' {v : AExpr} (h : IsIntSty v.1) : Succ (asInt v) (fun _ => True) := by
  obtain ⟨w, s, h⟩ := h
  exact Succ.mono (succ_asInt h) fun _ _ => trivial

theorem succ_needVal {r : Option AExpr} {v : AExpr} (h : r = some v) : Succ (needVal r) (· = v) := by
  subst h; exact Succ.pure rfl

theorem succ_condOf {v : AExpr} {fl : Bool} (h : IsIntSty v.1 ∨ v.1 = .ptr) :
    Succ (condOf v fl) (fun _ => True) := by
  obtain ⟨t, e⟩ := v
  rcases h with ⟨w, s, h⟩ | h <;> cases h <;> cases fl
  all_goals first
    | exact Succ.pure trivial
    | (unfold condOf
       exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial)

theorem succ_truthInto {x : Temp .cint} {v : AExpr} {fl : Bool} (h : IsIntSty v.1 ∨ v.1 = .ptr) :
    Succ (truthInto x v fl) (fun _ => True) := by
  obtain ⟨t, e⟩ := v
  rcases h with ⟨w, s, h⟩ | h <;> cases h <;> cases fl <;> exact succ_emitI _

theorem succ_setFresh (e : AExpr) : Succ (setFresh e) (fun r => r.1 = e.1) := by
  unfold setFresh
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure rfl

theorem succ_convFresh {v : AExpr} {t : Sty} (hv : IsIntSty v.1) (ht : IsIntSty t) :
    Succ (convFresh t v) (fun r => r.1 = t) := by
  unfold convFresh
  refine Succ.bind (succ_asInt' hv) fun _ _ => ?_
  obtain ⟨w, s, rfl⟩ := ht
  exact succ_setFresh _

theorem succ_ptrAddFresh {p : Expr .ptr} {k : AExpr} (hk : IsIntSty k.1) (scale : Nat) (sub : Bool) :
    Succ (ptrAddFresh p k scale sub) (fun _ => True) := by
  unfold ptrAddFresh
  refine Succ.bind (succ_asInt' hk) fun _ _ => ?_
  refine Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => ?_
  refine Succ.bind (Q := fun _ => True) ?_ fun _ _ => ?_
  · cases sub
    · exact Succ.pure trivial
    · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial
  · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem succ_offsetAddr (base : Expr .ptr) (off : Nat) : Succ (offsetAddr base off) (fun _ => True) := by
  unfold offsetAddr
  split
  · exact Succ.pure trivial
  · exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

/-- `arithExpr` at the left operand's integer type `t`: the right operand
has `t` too, or (a shift) some integer type. -/
theorem succ_arithExpr (op : ArithOp) {a b : AExpr} {t : Sty} (ha : a.1 = t) (ht : IsIntSty t)
    (hb : IsIntSty b.1) (hb' : shiftOf op = none → b.1 = t) :
    Succ (arithExpr op a b) (fun r => r.1 = t) := by
  obtain ⟨w, s, rfl⟩ := ht
  unfold arithExpr
  refine Succ.bind (succ_asInt ha) fun ⟨w', s', _⟩ ⟨hw, hs⟩ => ?_
  simp only at hw hs; subst hw hs
  cases op <;> simp only [shiftOf, binOf] at hb' ⊢
  all_goals first
    | exact Succ.bind (succ_asTy (hb' trivial)) fun _ _ => Succ.pure rfl
    | exact Succ.bind (succ_asInt' hb) fun _ _ => Succ.pure (rfl : (⟨_, _⟩ : AExpr).1 = _)

/-- The lowered type of an integer kind of the slice. -/
theorem sty_intK (k : IntKind) : sty (.int k) = .int (kbits k) (Target.x86_64_linux.isSigned k) := rfl

theorem isIntSty_sty (k : IntKind) : IsIntSty (sty (.int k)) := ⟨_, _, rfl⟩

/-- The kind of an operation in integer type `.int k` of the slice is that
of its lowered type, as `checkKind` checks. -/
theorem kindR_of_arithOk {k : ArithKind} {τ : Ty} (hk : Typed.arithOk k (some τ) = true) :
    ∃ ik, τ = .int ik ∧ k = Typed.kindOf ik := by
  cases τ with
  | int ik => exact ⟨ik, rfl, by simp only [Typed.arithOk, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2⟩
  | ptr _ => simp [Typed.arithOk] at hk
  | comp _ => simp [Typed.arithOk] at hk
  | void => simp [Typed.arithOk] at hk
  | fn _ _ => simp [Typed.arithOk] at hk
  | arr _ _ => simp [Typed.arithOk] at hk
  | flt _ => simp [Typed.arithOk] at hk
  | vla _ => simp [Typed.arithOk] at hk

/-- An operation is never performed in `_Bool` (`Typed.arithOk`). -/
theorem arithOk_not_bool {k : ArithKind} {ik : IntKind} (hk : Typed.arithOk k (some (.int ik)) = true) :
    ik ≠ .bool := by
  rintro rfl
  simp only [Typed.arithOk, Bool.and_eq_true] at hk
  exact absurd hk.1 (by decide)

/-- The integer kind of a slice type of the slice is one of `intKindOk`. -/
theorem intKindOk_of_slice {es : Array EnumInfo} {q : QualType} {ik : IntKind} (h : Slice.QualType.slice? es q = some (.int ik)) :
    Slice.intKindOk ik = true := by
  obtain ⟨t, qs, w, -, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨k, hk, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'
  exact hk

theorem succ_checkKind' {es : Array EnumInfo} {T : Target} {k : ArithKind} {q : QualType} {τ : Ty}
    (hτ : Slice.QualType.slice? es q = some τ) (hk : Typed.arithOk k (some τ) = true) :
    Succ (checkKind T k (sty τ)) (fun _ => True) := by
  have hnb := hk
  obtain ⟨ik, rfl, rfl⟩ := kindR_of_arithOk hk
  have hnb := arithOk_not_bool hnb
  have hok := intKindOk_of_slice hτ
  cases ik <;> simp [Slice.intKindOk] at hok hnb <;> exact Succ.pure trivial

end VerifiedCC.Proof.Lower

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-! ### Typing facts as equations -/

theorem tyOf_int {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isInt es e = true) : Typed.tyOf es e = some (.int .int) := by
  simpa [Typed.isInt] using h

theorem slice_intTy {es : Array EnumInfo} {q : QualType} (h : Typed.qIsIntTy es q = true) :
    ∃ k, Slice.QualType.slice? es q = some (.int k) := by
  unfold Typed.qIsIntTy at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem tyOf_intTy {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isIntTy es e = true) : ∃ k, Typed.tyOf es e = some (.int k) :=
  slice_intTy h

theorem tyOf_ptr {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isPtr es e = true) : ∃ τ, Typed.tyOf es e = some (.ptr τ) := by
  unfold Typed.isPtr at h
  split at h
  · cases h
  · exact ⟨_, by assumption⟩
  · cases h

theorem tyOf_scalar {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isScalar es e = true) : ∃ τ, Typed.tyOf es e = some τ :=
  Option.isSome_iff_exists.mp h

theorem slice_int {es : Array EnumInfo} {q : QualType} (h : Typed.qIsInt es q = true) : Slice.QualType.slice? es q = some (.int .int) := by
  simpa [Typed.qIsInt] using h

theorem slice_bool {es : Array EnumInfo} {q : QualType} (h : Typed.qIsBool es q = true) : Slice.QualType.slice? es q = some (.int .bool) := by
  simpa [Typed.qIsBool] using h

/-- An integer type of the slice that is not `_Bool`. -/
theorem ne_bool_of {es : Array EnumInfo} {q : QualType} {k : IntKind} (hi : Typed.qIsIntTy es q = true) (hb : Typed.qIsBool es q = false)
    (hq : q.ty = .int k) : k ≠ .bool := by
  rintro rfl
  unfold Typed.qIsIntTy at hi
  split at hi
  · rename_i k' hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    simp only [QualType.ty] at hq; subst hq
    rcases ctype_slice ht with ⟨k'', -, h1, h2⟩ | ⟨_, _, h1, _⟩
    · rcases h1 with h1 | ⟨_, h1, -⟩ <;> cases h1; cases h2; simp [Typed.qIsBool, hτ] at hb
    · cases h1
  · cases hi

/-- The computation type of arithmetic is not `_Bool`. -/
theorem ne_bool_arith {es : Array EnumInfo} {k : ArithKind} {q : QualType} {kc : IntKind}
    (h : Typed.arithOk k (Slice.QualType.slice? es q) = true) (hq : q.ty = .int kc) : kc ≠ .bool := by
  rintro rfl
  cases hs : Slice.QualType.slice? es q with
  | none => rw [hs] at h; cases h
  | some τ =>
    rw [hs] at h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hs
    simp only [QualType.ty] at hq; subst hq
    rcases ctype_slice ht with ⟨k', -, h1, rfl⟩ | ⟨_, _, h1, _⟩
    · rcases h1 with h1 | ⟨_, h1, -⟩ <;> cases h1; exact arithOk_not_bool h rfl
    · cases h1

theorem slice_ptr {es : Array EnumInfo} {q : QualType} (h : Typed.qIsPtr es q = true) : ∃ τ, Slice.QualType.slice? es q = some (.ptr τ) := by
  unfold Typed.qIsPtr at h
  split at h
  · cases h
  · exact ⟨_, by assumption⟩
  · cases h

theorem slice_void {es : Array EnumInfo} {q : QualType} (h : Slice.isVoidTy q = true) : Slice.QualType.slice? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp_all [Slice.isVoidTy, Slice.QualType.slice?, Slice.CType.slice?]

/-- `Typed`'s arm for a one-operand builtin other than `va_start` and
`va_end` (varargs-defs PR 1b): a byte swap or bit count
(`Typed.bitBuiltinOk`). -/
theorem node'_bit {X : Typed.Ctx} {ty : QualType} {b : Builtin} {e : Ast.Expr} {nm : String} {fe fl vla vo am bf : Bool}
    (hb : b ≠ .vaStart ∧ b ≠ .vaEnd) :
    Typed.node' X ty (.builtin b ⟨[e]⟩ nm fe) fl vla vo am bf = (Typed.expr X e fl vla vo am bf &&
      Typed.bitBuiltinOk b (Typed.tyOf X.P.enums e vo) (match vo with | false => Slice.QualType.slice? X.P.enums ty | true => Slice.QualType.sliceV? X.P.enums ty)) := by
  cases b <;> first | exact absurd rfl hb.1 | exact absurd rfl hb.2 | (simp only [Typed.node']; done) | rfl

/-- The value of a lowered expression of type `ty`: if `ty` is a slice
type, a value of its lowered type. -/
def ValOk (es : Array EnumInfo) (ty : QualType) (r : Option AExpr) : Prop :=
  ∀ τ, Slice.QualType.slice? es ty = some τ → ∃ v, r = some v ∧ v.1 = sty τ

theorem valOk_some {es : Array EnumInfo} {ty : QualType} {v : AExpr} (h : ∀ τ, Slice.QualType.slice? es ty = some τ → v.1 = sty τ) :
    ValOk es ty (some v) := fun τ hτ => ⟨v, rfl, h τ hτ⟩

/-- A designator `Typed.lvalue` takes is no bit-field designator (a
bit-field has no address; `Typed.bfLvalue` types it, BF-3), so the
lowering takes it by its ordinary branches (`isBfDesig`). -/
theorem isBfDesig_of_lvalue {Y : Typed.Ctx} {l : Ast.Expr} {fl vl vo atom bf : Bool}
    (h : Typed.lvalue Y l fl vl vo atom bf = true) : isBfDesig l = false := by
  obtain ⟨n, ty, c, lc⟩ := l
  cases n <;> first | rfl | simp [Typed.lvalue] at h

/-- The side condition of `rvalueNode`'s equations for an ordinary
designator: it is no bit-field designator. -/
theorem not_bfDesig {l : Ast.Expr} (h : isBfDesig l = false) :
    ∀ x c i ty cat loc, l = .mk (.bitField x c i) ty cat loc → False := by
  rintro _ _ _ _ _ _ rfl; simp [isBfDesig] at h

/-- The lowering of a scalar assignment: the address, the value, the
store. -/
theorem rvalueNode_assign {X : ECtx} {ty : QualType} {l r : Ast.Expr} {fl : Bool} (h : ∀ c, l.ty.ty ≠ .composite c)
    (hb : isBfDesig l = false) :
    rvalueNode X ty (.assign l r) fl = (do
      let a ← lvalue X l fl
      let t ← styOf X.P.enums X.T l.ty fl
      let v ← asTy t (← needVal (← rvalue X r fl))
      storeI X.T X.P.enums a v (← alignOfQ X.T X.P.enums l.ty) l.ty
      pure (some ⟨t, v⟩)) := by
  rw [rvalueNode.eq_def]; dsimp only; split
  · rename_i hc; exact absurd hc (h _)
  · split
    · simp [isBfDesig] at hb
    · rfl

/-- The lowering of a structure assignment `l = e` (`e` under its lvalue
conversion): the two addresses, then the `copy` of the structure's size. -/
theorem rvalueNode_assignAgg {X : ECtx} {ty : QualType} {l e : Ast.Expr} {cf fe : Bool} {rp} {rty : QualType} {c : ValueCat}
    {lc : LeanCFrontend.SrcPos} {fl : Bool} {k : Nat} (h : l.ty.ty = .composite k)
    (hok : Frontend.Slice.copyOk X.P.composites X.P.enums k = true) (hlv : l.ty.quals.volatile = false)
    (hev : e.ty.quals.volatile = false) :
    rvalueNode X ty (.assign l (.mk (.conv .lvalue e cf fe rp) rty c lc)) fl = (do
      let a ← lvalue X l fl
      let b ← lvalue X e fl
      match C.objSize X.T X.P.composites X.P.enums l.ty.ty with
      | some n =>
        emitI (.copy a b n (Compile.aggPad X.T X.P.composites X.P.enums k n))
        pure none
      | none => fail "a structure or union assignment of unknown size") := by
  rw [rvalueNode.eq_def]; dsimp only; split
  · rename_i hk'; rw [h] at hk'; cases hk'; simp only [hlv, hev, Bool.or_false, Bool.false_eq_true, hok, if_true, if_false]; rfl
  · rename_i hc; exact absurd h (hc k)

/-- The left operand of a structure assignment has no lowered scalar type. -/
theorem styOf?_comp {es : Array EnumInfo} {T : Target} {k : Nat} {fl : Bool} : styOf? es T (.composite k) fl = none := by
  cases fl <;> rfl

theorem valOk_none {es : Array EnumInfo} {ty : QualType} (h : Slice.QualType.slice? es ty = none) : ValOk es ty none :=
  fun τ hτ => by rw [h] at hτ; cases hτ

/-- The value of an expression of slice type `τ`. -/
theorem valOk_get {es : Array EnumInfo} {ty : QualType} {τ : Ty} {r : Option AExpr} (h : ValOk es ty r)
    (hτ : Slice.QualType.slice? es ty = some τ) : ∃ v, r = some v ∧ v.1 = sty τ := h τ hτ

theorem sty_scalar (τ : Ty) : IsIntSty (sty τ) ∨ sty τ = .ptr := by
  cases τ
  · exact .inl ⟨_, _, rfl⟩
  all_goals exact .inr rfl

/-! ### The lowering's context agrees with the typing context -/

/-- The expression context of the lowering and the typing context
`Typed.Ctx` describe the same function, of units that agree on the
lowering's view (`Lower.UnitView`: the typing context's unit's view is
the lowering's), every variable it types having a slot, for the same
target (the typing's facts of an atomic object's access are at its
target, `Typed.atomTyOf`). -/
structure Compat (X : ECtx) (Y : Typed.Ctx) : Prop where
  T : X.T = Target.x86_64_linux
  P : X.P = Y.P.view
  slot : ∀ x, (Y.varTy x).isSome → (X.slotOf x).isSome
  YT : Y.T = X.T

/-- The typing context's target is x86-64 (`Compat.YT`, `Compat.T`). -/
theorem Compat.typedT {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) : Y.T = Target.x86_64_linux :=
  hc.YT.trans hc.T

theorem succ_styOf' {es : Array EnumInfo} {T : Target} (hT : T = Target.x86_64_linux) {q : QualType} {τ : Ty} {fl : Bool}
    (h : Slice.QualType.slice? es q = some τ) : Succ (styOf es T q fl) (· = sty τ) := by
  subst hT; exact succ_styOf h

theorem succ_alignOfQ' {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} (hT : T = Target.x86_64_linux) {q : QualType} {τ : Ty}
    (h : Slice.QualType.slice? es q = some τ) : Succ (alignOfQ T es q) (fun _ => True) := by
  subst hT; exact succ_alignOfQ h

theorem succ_symRef {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {s : String}
    (h : (C.declLinkage Y.P s).isSome = true) : Succ (symRef X s) (fun _ => True) := by
  unfold symRef
  rw [hc.P]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  rw [show Y.P.view.linkage s = C.declLinkage Y.P s from rfl, hl]; exact Succ.pure trivial

/-- A parameter or result type lowers as `styOf?` does (`sigStyOf?`;
an enumerated one as its compatible integer type, docs/design/ENUMS.md
E3-ii). -/
theorem sigStyOf?_some {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (h : sigStyOf? es T t fl = some s) : styOf? es T t fl = some s := h

/-- `styOf?` is `sigStyOf?`. -/
theorem sigStyOf?_of_styOf? {es : Array EnumInfo} {fl : Bool} {T : Target} {t : CType} {s : Sty}
    (h : styOf? es T t fl = some s) : sigStyOf? es T t fl = some s := h

theorem sigStyOf?_notEnum {es : Array EnumInfo} {T : Target} {fl : Bool} {c : CType} (_h : ∀ e, c ≠ .enum e) :
    sigStyOf? es T c fl = styOf? es T c fl := rfl

theorem mapM_sigStyOf?_some {es : Array EnumInfo} {fl : Bool} {T : Target} :
    ∀ {l : List QualType} {ps : List Sty}, l.mapM (fun q => sigStyOf? es T q.ty fl) = some ps →
      l.mapM (fun q => styOf? es T q.ty fl) = some ps
  | [], _, h => h
  | q :: qs, ps, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨s, hs, ss, hss, rfl⟩ := h
    exact ⟨s, sigStyOf?_some hs, ss, mapM_sigStyOf?_some hss, rfl⟩

theorem sigOf?_params {es : Array EnumInfo} {T : Target} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? es T f fl = some sig) :
    f.params.mapM (fun q => styOf? es T q.ty fl) = some sig.params := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    refine mapM_sigStyOf?_some (hm.trans ?_)
    split at h
    · cases h; rfl
    · cases hs : sigStyOf? es T f.ret.ty fl <;> rw [hs] at h <;> cases h; rfl

/-- The lowered result type of a function type of a result other than
`void`, at either flag: the lowered type of its result type. -/
theorem sigOf?_ret_of {es : Array EnumInfo} {T : Target} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? es T f fl = some sig)
    (hv : f.ret.ty ≠ .void) : sig.ret = styOf? es T f.ret.ty fl := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases hs : sigStyOf? es T f.ret.ty fl with
    | none => rw [hs] at h; cases h
    | some t => rw [hs] at h; cases h; exact (sigStyOf?_some hs).symm

/-- A function type `f` with a signature `sigOf? T f fl` returns no
structure or union (`styOf?` has no aggregate type). The lowering of a
definition returning its result in memory (`Lower.funcMem`) takes the
signature of its `entryType`, not of its own type. -/
theorem sigOf?_notComp {es : Array EnumInfo} {T : Target} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? es T f fl = some sig) :
    ∀ k, f.ret.ty ≠ .composite k := by
  intro k hk
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some, hk] at h
    dsimp only [sigStyOf?] at h
    cases fl <;> simp [styOf?] at h

theorem sigOf?_ok {es : Array EnumInfo} {f : FunType} (h : Typed.funTypeOk es f = true) :
    ∃ sig, sigOf? es Target.x86_64_linux f = some sig ∧
      ∀ τ, Slice.QualType.slice? es f.ret = some τ → sig.ret = some (sty τ) := by
  simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨-, hps⟩, hret⟩ := h
  have key : ∀ l : List QualType, (∀ q ∈ l, Typed.sigTyOk es q = true) →
      ∃ ps, l.mapM (fun q => sigStyOf? es Target.x86_64_linux q.ty) = some ps := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons q qs ih =>
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (Typed.sigTyOk_slice (hl q (by simp)))
      obtain ⟨ps, hps2⟩ := ih fun q' hq' => hl q' (by simp [hq'])
      exact ⟨sty τ :: ps, by
        simp [List.mapM_cons, sigStyOf?_of_styOf? (styOf?_slice hτ), hps2]⟩
  have hps' := key f.params hps
  obtain ⟨ps, hps2⟩ := hps'
  simp only [sigOf?, hps2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rcases hret with hret | hret
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (Typed.sigTyOk_slice hret)
    refine ⟨{ params := ps, ret := some (sty τ), fnParams := fnMarks f.params, fnRet := isFnPtr f.ret.ty }, ?_, fun τ' hτ' => by rw [hτ] at hτ'; cases hτ'; rfl⟩
    have hs := sigStyOf?_of_styOf? (styOf?_slice hτ)
    obtain ⟨t, qs, w, hq, -, ht⟩ := slice_ty hτ
    rw [hq] at hs ⊢
    rcases ctype_slice ht with ⟨k, hk, rfl | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
    · simp only [QualType.ty] at hs ⊢; simp [hs]
    · simp only [QualType.ty] at hs ⊢; simp [hs]
    · rfl
  · refine ⟨{ params := ps, ret := none, fnParams := fnMarks f.params }, ?_, fun τ' hτ' => by rw [slice_void hret] at hτ'; cases hτ'⟩
    revert hret
    obtain ⟨t, qs, w⟩ := f.ret
    cases t <;> simp [Slice.isVoidTy] <;> intro <;> rfl

theorem void_not_float {q : QualType} (h : Slice.isVoidTy q = true) : ∀ k, q.ty ≠ .float k := by
  intro k hk
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at hk; subst hk
  simp [Slice.isVoidTy] at h

/-- A type the flag-off lowering takes, the flag-on one takes alike. -/
theorem styOf?_mono {es : Array EnumInfo} {T : Target} {c : CType} {x : Sty} (h : styOf? es T c = some x) :
    styOf? es T c true = some x := by
  cases c with
  | int k => cases k <;> simpa [styOf?] using h
  | _ => simp [styOf?] at h ⊢ <;> exact h

/-- `sigStyOf?_true`: `styOf?_true` for parameter and result types. -/
theorem sigStyOf?_true {es : Array EnumInfo} {T : Target} {c : CType} (h : ∀ k, c ≠ .float k) :
    sigStyOf? es T c true = sigStyOf? es T c := by
  cases c <;> first | rfl | exact styOf?_true (es := es) h

/-- `styOf?_mono` for parameter and result types. -/
theorem sigStyOf?_mono {es : Array EnumInfo} {T : Target} {c : CType} {x : Sty} (h : sigStyOf? es T c = some x) :
    sigStyOf? es T c true = some x := by
  exact sigStyOf?_of_styOf? (styOf?_mono (sigStyOf?_some h))

theorem sigOf?_fl {es : Array EnumInfo} {T : Target} {f : FunType} (h : Typed.funTypeOk es f = true) {fl : Bool} :
    sigOf? es T f fl = sigOf? es T f := by
  cases fl
  · rfl
  simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨-, hps⟩, hret⟩ := h
  have key : ∀ l : List QualType, (∀ q ∈ l, (Slice.QualType.slice? es q).isSome = true) →
      l.mapM (fun q => sigStyOf? es T q.ty true) = l.mapM (fun q => sigStyOf? es T q.ty) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q qs ih =>
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hl q (by simp))
      simp only [List.mapM_cons, sigStyOf?_true (slice_not_float hτ), ih fun q' hq' => hl q' (by simp [hq'])]
  have hr : ∀ k, f.ret.ty ≠ .float k := by
    rcases hret with hret | hret
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (Typed.sigTyOk_slice hret); exact slice_not_float hτ
    · exact void_not_float hret
  unfold sigOf?
  rw [key _ fun q hq => Typed.sigTyOk_slice (hps q hq)]
  generalize f.ret.ty = t at hr ⊢
  cases t with
  | void => rfl
  | _ => simp only [sigStyOf?_true hr]

/-- A function type's signature records no trailing argument type (a
call's does, `Sig.vaTys`). -/
theorem sigOf?_vaTys {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s) : s.vaTys = [] := by
  unfold sigOf? at h
  cases hp : f.params.mapM fun q => sigStyOf? es T q.ty fl with
  | none => simp [hp] at h
  | some ps =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases hr : sigStyOf? es T f.ret.ty fl <;> simp [hr] at h
      cases h; rfl

/-- A function type's signature is not a call's through a variadic
prototype (`Sig.va`). -/
theorem sigOf?_va {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s) : s.va = false := by
  unfold sigOf? at h
  cases hp : f.params.mapM fun q => sigStyOf? es T q.ty fl with
  | none => simp [hp] at h
  | some ps =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases hr : sigStyOf? es T f.ret.ty fl <;> simp [hr] at h
      cases h; rfl

/-- A call's signature with its trailing argument types dropped is the
signature of the function type it passes its arguments at. -/
theorem sigOf?_call {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s)
    (tys : List CType) (b : Bool) :
    sigOf? es T f fl = some { ({ s with vaTys := tys, va := b } : Sig) with vaTys := [], va := false } := by
  have hv := sigOf?_vaTys h
  have hb := sigOf?_va h
  rw [h]; cases s; simp only at hv hb; subst hv hb; rfl

/-- A signature that records no trailing argument type is itself with
none recorded. -/
theorem sig_noVa {s : Sig} (h : s.vaTys = []) (h' : s.va = false) : ({ s with vaTys := [], va := false } : Sig) = s := by
  cases s; simp only at h h'; subst h h'; rfl

/-- A call through a type that is not a variadic prototype is not marked
as one (`Sig.va`). -/
theorem vaCallOf_false {fty : FunType} (h : fty.prototyped = true → fty.variadic = false) :
    vaCallOf fty = false := by
  unfold vaCallOf
  cases hp : fty.prototyped
  · rfl
  · rw [h hp]; rfl

/-- A call through a type that is not a variadic prototype records no
trailing argument type. -/
theorem vaTysOf_nil {fty : FunType} {args : Array Ast.Expr} (h : fty.prototyped = true → fty.variadic = false) :
    vaTysOf fty args = [] := by
  unfold vaTysOf
  cases hp : fty.prototyped
  · rfl
  · rw [h hp]; rfl

/-- A signature at either flag is the flag-on one. -/
theorem sigOf?_atTrue {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s) :
    sigOf? es T f true = some s := by
  cases fl
  · have key : ∀ (l : List QualType) r, l.mapM (fun q => sigStyOf? es T q.ty) = some r →
        l.mapM (fun q => sigStyOf? es T q.ty true) = some r := by
      intro l
      induction l with
      | nil => intro r h; exact h
      | cons q qs ih =>
        intro r h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h ⊢
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        exact ⟨a, sigStyOf?_mono ha, b, ih b hb, rfl⟩
    unfold sigOf? at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨ps, hps, h⟩ := h
    refine ⟨ps, key _ _ hps, ?_⟩
    generalize f.ret.ty = t at h ⊢
    cases t with
    | void => exact h
    | _ =>
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, h⟩ := h
      exact ⟨x, sigStyOf?_mono hx, h⟩
  · exact h

/-! ### Typing facts as slice types -/

theorem int_of {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isInt es e = true) : Slice.QualType.slice? es e.ty = some (.int .int) :=
  tyOf_int h

theorem intTy_of {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isIntTy es e = true) : ∃ k, Slice.QualType.slice? es e.ty = some (.int k) :=
  tyOf_intTy h

/-- A pointer to `void` that is a slice type is `void *` (`Slice.Ty`
forgets the qualifiers of the slice: `const void *` too); `volatile void *`
is no slice type. -/
theorem voidPtr_slice {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Typed.qIsVoidPtr q = true)
    (hτ : Slice.QualType.slice? es q = some τ) : τ = .ptr .void := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | pointer q' =>
    obtain ⟨t', qs', w'⟩ := q'
    cases t' with
    | void =>
      simp only [Slice.QualType.slice?, Slice.CType.slice?] at hτ
      split at hτ
      · split at hτ
        · cases hτ; rfl
        · cases hτ
      · cases hτ
    | _ => simp [Typed.qIsVoidPtr, C.fromVoidPtr, QualType.ty] at h
  | _ => simp [Typed.qIsVoidPtr, C.fromVoidPtr, QualType.ty] at h

/-- A pointer value, for an expression of type `void *` or `const void *`. -/
theorem valOk_voidPtr {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsVoidPtr ty = true) (e : Expr .ptr) :
    ValOk es ty (some ⟨.ptr, e⟩) :=
  valOk_some fun τ hτ => by rw [voidPtr_slice h hτ]; rfl

theorem memcpySize_some {es : Array EnumInfo} {ty : QualType} {v w : Int} (h : Slice.memcpySize? es ty v = some w) :
    w = v ∧ Slice.QualType.slice? es ty = some (.int .ulong) ∧ 0 ≤ v ∧ v ≤ 4096 := by
  unfold Slice.memcpySize? at h
  split at h
  · rename_i hc; cases h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
  · cases h

/-- The three shapes of a size `Slice.memcpyLen?` admits: the constant
itself, `sizeof`, or the constant under an assignment conversion or a
cast; each of type `size_t`, from 0 to 4096. -/
theorem memcpyLen_shape {es : Array EnumInfo} {nd : ExprNode} {ty c l} {v : Int} (h : Slice.memcpyLen? es (.mk nd ty c l) = some v) :
    (Slice.QualType.slice? es ty = some (.int .ulong) ∧ 0 ≤ v ∧ v ≤ 4096) ∧
    (nd = .intConst v ∨ (∃ t, ∃ n : Nat, ∃ e, nd = .sizeofType t n e ∧ v = n) ∨
      ∃ k ity ic il cf fe rp, nd = .conv k (.mk (.intConst v) ity ic il) cf fe rp ∧ (k = .assign ∨ k = .cast)) := by
  cases nd with
  | intConst w =>
    obtain ⟨rfl, hs⟩ := memcpySize_some (by simpa only [Slice.memcpyLen?] using h)
    exact ⟨hs, .inl rfl⟩
  | sizeofType t n e =>
    cases e
    · obtain ⟨rfl, hs⟩ := memcpySize_some (by simpa only [Slice.memcpyLen?] using h)
      exact ⟨hs, .inr (.inl ⟨t, n, false, rfl, rfl⟩)⟩
    · simp [Slice.memcpyLen?] at h
  | conv k x cf fe =>
    obtain ⟨nd', ity, ic, il⟩ := x
    cases nd' with
    | intConst w =>
      simp only [Slice.memcpyLen?] at h
      split at h
      · rename_i hk
        obtain ⟨rfl, hs⟩ := memcpySize_some h
        refine ⟨hs, .inr (.inr ⟨k, ity, ic, il, cf, fe, _, rfl, ?_⟩)⟩
        cases k <;> first | exact .inl rfl | exact .inr rfl | (exfalso; simp only [Bool.and_eq_true] at hk; exact absurd hk.1 (by decide))
      · cases h
    | _ => simp [Slice.memcpyLen?] at h
  | _ => simp [Slice.memcpyLen?] at h

/-- The size of `__builtin_memcpy` the slice admits (`Slice.memcpyLen?`)
is a `size_t` from 0 to 4096. -/
theorem memcpyLen_spec {es : Array EnumInfo} {e : Ast.Expr} {v : Int} (h : Slice.memcpyLen? es e = some v) :
    Slice.QualType.slice? es e.ty = some (.int .ulong) ∧ 0 ≤ v ∧ v ≤ 4096 := by
  obtain ⟨nd, ty, c, l⟩ := e
  exact (memcpyLen_shape h).1

theorem ptr_of {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isPtr es e = true) : ∃ τ, Slice.QualType.slice? es e.ty = some (.ptr τ) :=
  tyOf_ptr h

/-- A pointer to a function of the slice (fn-ptr F3a) has a pointer
slice type. -/
theorem fnPtr_of {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isFnPtrE es e = true) : ∃ τ, Slice.QualType.slice? es e.ty = some (.ptr τ) := by
  unfold Typed.isFnPtrE Typed.tyOf at h
  cases hq : Slice.QualType.slice? es e.ty with
  | none => rw [hq] at h; cases h
  | some τ =>
    rw [hq] at h
    cases τ <;> first | exact ⟨_, rfl⟩ | simp [Slice.Ty.isFnPtr] at h

theorem ptrOrFn_of {es : Array EnumInfo} {e : Ast.Expr} (h : (Typed.isPtr es e || Typed.isFnPtrE es e) = true) :
    ∃ τ, Slice.QualType.slice? es e.ty = some (.ptr τ) :=
  (Bool.or_eq_true_iff.1 h).elim ptr_of fnPtr_of

theorem scalar_of {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isScalar es e = true) : ∃ τ, Slice.QualType.slice? es e.ty = some τ :=
  tyOf_scalar h

theorem valOk_int {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsInt es ty = true) (e : Expr .cint) : ValOk es ty (some ⟨.cint, e⟩) :=
  valOk_some fun τ hτ => by rw [slice_int h] at hτ; cases hτ; rfl

theorem valOk_bool {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsBool es ty = true) (e : Expr (.int .b8 false)) :
    ValOk es ty (some ⟨.int .b8 false, e⟩) :=
  valOk_some fun τ hτ => by rw [slice_bool h] at hτ; cases hτ; rfl

theorem valOk_ptr {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsPtr es ty = true) (e : Expr .ptr) : ValOk es ty (some ⟨.ptr, e⟩) :=
  valOk_some fun τ hτ => by
    obtain ⟨τ', h'⟩ := slice_ptr h
    rw [h'] at hτ; cases hτ; rfl

/-- A pointer to a function of the slice (fn-ptr F3a) is lowered as a
pointer. -/
theorem valOk_fnPtr {es : Array EnumInfo} {ty : QualType} (h : Typed.qIsFnPtr es ty = true) (e : Expr .ptr) : ValOk es ty (some ⟨.ptr, e⟩) :=
  valOk_some fun τ hτ => by
    unfold Typed.qIsFnPtr at h; rw [hτ] at h
    cases τ <;> first | rfl | simp [Slice.Ty.isFnPtr] at h

theorem valOk_ptrFn {es : Array EnumInfo} {ty : QualType} (h : (Typed.qIsPtr es ty || Typed.qIsFnPtr es ty) = true) (e : Expr .ptr) :
    ValOk es ty (some ⟨.ptr, e⟩) :=
  (Bool.or_eq_true_iff.1 h).elim (fun h => valOk_ptr h e) (fun h => valOk_fnPtr h e)

/-- The result type of a pointer conversion `Typed` accepts: to an object
pointer or `void *` from an object pointer, or between two pointers to
functions (fn-ptr F3b-i). -/
theorem ptrConvTy_of {es : Array EnumInfo} {e : Ast.Expr} {ty : QualType} {vo : Bool}
    (h : (Typed.isPtr es e vo && (Typed.qIsPtr es ty vo || Typed.qIsVoidPtr ty) || Typed.isFnPtrE es e vo && Typed.qIsFnPtr es ty vo) = true) :
    Typed.qIsPtr es ty vo = true ∨ Typed.qIsVoidPtr ty = true ∨ Typed.qIsFnPtr es ty vo = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h | h⟩ | ⟨-, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- The result type of an address `Typed` accepts: an object pointer, or a
pointer to a function (`&f`, fn-ptr F3b-i). -/
theorem addrOf_ty {es : Array EnumInfo} {e : Ast.Expr} {ty : QualType} {vo : Bool}
    (h : (Typed.qIsPtr es ty vo || Typed.fnDesignator e && Typed.qIsFnPtr es ty vo &&
      (match vo with | false => Slice.QualType.slice? es ty | true => Slice.QualType.sliceV? es ty) ==
        (match vo with | false => Slice.CType.slice? es (.pointer e.ty) | true => Slice.CType.sliceV? es (.pointer e.ty))) = true) :
    (Typed.qIsPtr es ty vo || Typed.qIsFnPtr es ty vo) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨⟨-, h⟩, -⟩
  · exact .inl h
  · exact .inr h

theorem valOk_sty {es : Array EnumInfo} {ty : QualType} {τ : Ty} (hτ : Slice.QualType.slice? es ty = some τ) (e : Expr (sty τ)) :
    ValOk es ty (some ⟨sty τ, e⟩) :=
  valOk_some fun τ' h' => by rw [hτ] at h'; cases h'; rfl

/-- Lower an operand of slice type `τ` as a value. -/
theorem Succ.bindVal {es : Array EnumInfo} {β : Type} {x : LM (Option AExpr)} {ty : QualType} {τ : Ty} (hx : Succ x (ValOk es ty))
    (hτ : Slice.QualType.slice? es ty = some τ) {f : AExpr → LM β} {P : β → Prop}
    (hf : ∀ v : AExpr, v.1 = sty τ → Succ (f v) P) : Succ (x >>= fun r => needVal r >>= f) P :=
  Succ.bind hx fun r hr => by
    obtain ⟨v, rfl, hv⟩ := hr τ hτ
    exact Succ.bind (succ_needVal rfl) fun _ h => h ▸ hf v hv

theorem sty_int : sty (.int .int) = .cint := rfl

theorem sty_ptr (τ : Ty) : sty (.ptr τ) = .ptr := rfl

/-- The operand of a byte swap or bit count the typing accepts is an integer. -/
theorem bitBuiltin_arg {b : Builtin} {t res : Option Ty} (hb : Typed.bitBuiltinOk b t res = true) :
    ∃ k, t = some (.int k) := by
  cases b <;> simp only [Typed.bitBuiltinOk, Bool.and_eq_true] at hb <;>
    first
    | (revert hb
       cases t with
       | none => simp [Typed.bitOperandOk]
       | some t => cases t <;> simp_all [Typed.bitOperandOk])
    | simp at hb

end VerifiedCC.Proof.Lower
