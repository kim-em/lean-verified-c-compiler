/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Monad
import VerifiedCC.Frontend.Typed1

/-!
# The lowering of expressions does not fail on `Typed1` expressions

Part of `Lower.total` (`docs/design/COMPILER-ARCH.md`, *Lowering*,
*Totality*): on an expression with the typing facts of `Typed1`, the
lowering of the expression succeeds from every state, and its value has
the lowered type of the expression's slice type.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice1 (Ty)

/-- The lowered type of a slice type. -/
def sty : Ty → Sty
  | .int => .cint
  | .ptr _ => .ptr

theorem slice_ty {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ qs.isNone = true ∧ Slice1.CType.slice? t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice1.QualType.slice?] at h
  split at h
  · exact ⟨t, qs, w, rfl, by assumption, h⟩
  · cases h

theorem ctype_slice {t : CType} {τ : Ty} (h : Slice1.CType.slice? t = some τ) :
    (t = .int .int ∧ τ = .int) ∨ ∃ q τ', t = .pointer q ∧ τ = .ptr τ' := by
  unfold Slice1.CType.slice? at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · rename_i q
    cases h' : Slice1.QualType.slice? q <;> simp [h'] at h
    exact .inr ⟨q, _, rfl, h.symm⟩
  · cases h

/-- The lowering's scalar type of a slice type. -/
theorem styOf?_slice {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    styOf? Target.x86_64_linux q.ty = some (sty τ) := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;> rfl

theorem alignOf_slice {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    (C.alignOf Target.x86_64_linux q.ty).isSome := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;> rfl

theorem succ_styOf {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    Succ (styOf Target.x86_64_linux q) (· = sty τ) := by
  unfold styOf; rw [styOf?_slice h]; exact Succ.pure rfl

theorem succ_alignOfQ {q : QualType} {τ : Ty} (h : Slice1.QualType.slice? q = some τ) :
    Succ (alignOfQ Target.x86_64_linux q) (fun _ => True) := by
  unfold alignOfQ
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (alignOf_slice h)
  rw [ha]; exact Succ.pure trivial

theorem succ_asTy {t : Sty} {v : AExpr} (h : v.1 = t) : Succ (asTy t v) (fun _ => True) := by
  unfold asTy; rw [dite_eq_left h]; exact Succ.pure trivial

theorem succ_asInt {v : AExpr} (h : v.1 = .cint) : Succ (asInt v) (fun r => r.1 = .b32 ∧ r.2.1 = true) := by
  obtain ⟨t, e⟩ := v
  cases h
  exact Succ.pure ⟨rfl, rfl⟩

theorem succ_needVal {r : Option AExpr} {v : AExpr} (h : r = some v) : Succ (needVal r) (· = v) := by
  subst h; exact Succ.pure rfl

theorem succ_condOf {v : AExpr} (h : v.1 = .cint ∨ v.1 = .ptr) : Succ (condOf v) (fun _ => True) := by
  obtain ⟨t, e⟩ := v
  rcases h with h | h <;> cases h
  · exact Succ.pure trivial
  · unfold condOf
    exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure trivial

theorem succ_truthInto {x : Temp .cint} {v : AExpr} (h : v.1 = .cint ∨ v.1 = .ptr) :
    Succ (truthInto x v) (fun _ => True) := by
  obtain ⟨t, e⟩ := v
  rcases h with h | h <;> cases h <;> exact succ_emitI _

theorem succ_setFresh (e : AExpr) : Succ (setFresh e) (fun r => r.1 = e.1) := by
  unfold setFresh
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ => Succ.pure rfl

theorem succ_convFresh {v : AExpr} {t : Sty} (hv : v.1 = .cint) (ht : t = .cint) :
    Succ (convFresh t v) (fun r => r.1 = t) := by
  unfold convFresh
  refine Succ.bind (succ_asInt hv) fun _ _ => ?_
  subst ht
  exact succ_setFresh _

theorem succ_ptrAddFresh {p : Expr .ptr} {k : AExpr} (hk : k.1 = .cint) (scale : Nat) (sub : Bool) :
    Succ (ptrAddFresh p k scale sub) (fun _ => True) := by
  unfold ptrAddFresh
  refine Succ.bind (succ_asInt hk) fun _ _ => ?_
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

theorem succ_arithExpr (op : ArithOp) {a b : AExpr} (ha : a.1 = .cint) (hb : b.1 = .cint) :
    Succ (arithExpr op a b) (fun r => r.1 = .cint) := by
  unfold arithExpr
  refine Succ.bind (succ_asInt ha) fun ⟨w, s, _⟩ ⟨hw, hs⟩ => ?_
  simp only at hw hs; subst hw hs
  cases op <;> simp only [shiftOf, binOf]
  all_goals first
    | exact Succ.bind (succ_asInt hb) fun _ _ => Succ.pure rfl
    | exact Succ.bind (succ_asTy hb) fun _ _ => Succ.pure rfl

theorem succ_checkKind {k : ArithKind} (hk : Typed1.intArith k = true) :
    Succ (checkKind Target.x86_64_linux k .cint) (fun _ => True) := by
  unfold Typed1.intArith at hk
  split at hk
  · exact Succ.pure trivial
  · cases hk

end VerifiedCC.Proof.Lower

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice1 (Ty)

/-! ### Typing facts as equations -/

theorem tyOf_int {e : Ast.Expr} (h : Typed1.isInt e = true) : Typed1.tyOf e = some .int := by
  simpa [Typed1.isInt] using h

theorem tyOf_ptr {e : Ast.Expr} (h : Typed1.isPtr e = true) : ∃ τ, Typed1.tyOf e = some (.ptr τ) := by
  unfold Typed1.isPtr at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem tyOf_scalar {e : Ast.Expr} (h : Typed1.isScalar e = true) : ∃ τ, Typed1.tyOf e = some τ :=
  Option.isSome_iff_exists.mp h

theorem slice_int {q : QualType} (h : Typed1.qIsInt q = true) : Slice1.QualType.slice? q = some .int := by
  simpa [Typed1.qIsInt] using h

theorem slice_ptr {q : QualType} (h : Typed1.qIsPtr q = true) : ∃ τ, Slice1.QualType.slice? q = some (.ptr τ) := by
  unfold Typed1.qIsPtr at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem slice_void {q : QualType} (h : Slice1.isVoidTy q = true) : Slice1.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp_all [Slice1.isVoidTy, Slice1.QualType.slice?, Slice1.CType.slice?]

/-- The value of a lowered expression of type `ty`: if `ty` is a slice
type, a value of its lowered type. -/
def ValOk (ty : QualType) (r : Option AExpr) : Prop :=
  ∀ τ, Slice1.QualType.slice? ty = some τ → ∃ v, r = some v ∧ v.1 = sty τ

theorem valOk_some {ty : QualType} {v : AExpr} (h : ∀ τ, Slice1.QualType.slice? ty = some τ → v.1 = sty τ) :
    ValOk ty (some v) := fun τ hτ => ⟨v, rfl, h τ hτ⟩

theorem valOk_none {ty : QualType} (h : Slice1.QualType.slice? ty = none) : ValOk ty none :=
  fun τ hτ => by rw [h] at hτ; cases hτ

/-- The value of an expression of slice type `τ`. -/
theorem valOk_get {ty : QualType} {τ : Ty} {r : Option AExpr} (h : ValOk ty r)
    (hτ : Slice1.QualType.slice? ty = some τ) : ∃ v, r = some v ∧ v.1 = sty τ := h τ hτ

theorem sty_scalar (τ : Ty) : sty τ = .cint ∨ sty τ = .ptr := by cases τ <;> simp [sty]

/-! ### The lowering's context agrees with the typing context -/

/-- The expression context of the lowering and the typing context
`Typed1.Ctx` describe the same function of the same unit. -/
structure Compat (X : ECtx) (Y : Typed1.Ctx) : Prop where
  T : X.T = Target.x86_64_linux
  P : X.P = Y.P
  slot : ∀ x, (Y.varTy x).isSome → (X.slotOf x).isSome

theorem succ_styOf' {T : Target} (hT : T = Target.x86_64_linux) {q : QualType} {τ : Ty}
    (h : Slice1.QualType.slice? q = some τ) : Succ (styOf T q) (· = sty τ) := by
  subst hT; exact succ_styOf h

theorem succ_alignOfQ' {T : Target} (hT : T = Target.x86_64_linux) {q : QualType} {τ : Ty}
    (h : Slice1.QualType.slice? q = some τ) : Succ (alignOfQ T q) (fun _ => True) := by
  subst hT; exact succ_alignOfQ h

theorem succ_checkKind' {T : Target} {k : ArithKind} (hk : Typed1.intArith k = true) :
    Succ (checkKind T k .cint) (fun _ => True) := by
  unfold Typed1.intArith at hk
  split at hk
  · exact Succ.pure trivial
  · cases hk

theorem succ_symRef {X : ECtx} {Y : Typed1.Ctx} (hc : Compat X Y) {s : String}
    (h : (C.declLinkage Y.P s).isSome = true) : Succ (symRef X s) (fun _ => True) := by
  unfold symRef
  rw [hc.P]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  rw [hl]; exact Succ.pure trivial

theorem sigOf?_params {T : Target} {f : FunType} {sig : Sig} (h : sigOf? T f = some sig) :
    f.params.mapM (fun q => styOf? T q.ty) = some sig.params := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases hs : styOf? T _ <;> rw [hs] at h <;> cases h; rfl

theorem sigOf?_ok {f : FunType} (h : Typed1.funTypeOk f = true) :
    ∃ sig, sigOf? Target.x86_64_linux f = some sig ∧
      ∀ τ, Slice1.QualType.slice? f.ret = some τ → sig.ret = some (sty τ) := by
  simp only [Typed1.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hps, hret⟩ := h
  have key : ∀ l : List QualType, (∀ q ∈ l, (Slice1.QualType.slice? q).isSome = true) →
      ∃ ps, l.mapM (fun q => styOf? Target.x86_64_linux q.ty) = some ps := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons q qs ih =>
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (hl q (by simp))
      obtain ⟨ps, hps2⟩ := ih fun q' hq' => hl q' (by simp [hq'])
      exact ⟨sty τ :: ps, by simp [List.mapM_cons, styOf?_slice hτ, hps2]⟩
  have hps' := key f.params hps
  obtain ⟨ps, hps2⟩ := hps'
  simp only [sigOf?, hps2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rcases hret with hret | hret
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hret
    refine ⟨⟨ps, some (sty τ)⟩, ?_, fun τ' hτ' => by rw [hτ] at hτ'; cases hτ'; rfl⟩
    have hs := styOf?_slice hτ
    obtain ⟨t, qs, w, hq, -, ht⟩ := slice_ty hτ
    rw [hq] at hs ⊢
    rcases ctype_slice ht with ⟨rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;> rfl
  · refine ⟨⟨ps, none⟩, ?_, fun τ' hτ' => by rw [slice_void hret] at hτ'; cases hτ'⟩
    revert hret
    obtain ⟨t, qs, w⟩ := f.ret
    cases t <;> simp [Slice1.isVoidTy] <;> intro <;> rfl

/-! ### Typing facts as slice types -/

theorem int_of {e : Ast.Expr} (h : Typed1.isInt e = true) : Slice1.QualType.slice? e.ty = some .int :=
  tyOf_int h

theorem ptr_of {e : Ast.Expr} (h : Typed1.isPtr e = true) : ∃ τ, Slice1.QualType.slice? e.ty = some (.ptr τ) :=
  tyOf_ptr h

theorem scalar_of {e : Ast.Expr} (h : Typed1.isScalar e = true) : ∃ τ, Slice1.QualType.slice? e.ty = some τ :=
  tyOf_scalar h

theorem valOk_int {ty : QualType} (h : Typed1.qIsInt ty = true) (e : Expr .cint) : ValOk ty (some ⟨.cint, e⟩) :=
  valOk_some fun τ hτ => by rw [slice_int h] at hτ; cases hτ; rfl

theorem valOk_ptr {ty : QualType} (h : Typed1.qIsPtr ty = true) (e : Expr .ptr) : ValOk ty (some ⟨.ptr, e⟩) :=
  valOk_some fun τ hτ => by
    obtain ⟨τ', h'⟩ := slice_ptr h
    rw [h'] at hτ; cases hτ; rfl

theorem valOk_sty {ty : QualType} {τ : Ty} (hτ : Slice1.QualType.slice? ty = some τ) (e : Expr (sty τ)) :
    ValOk ty (some ⟨sty τ, e⟩) :=
  valOk_some fun τ' h' => by rw [hτ] at h'; cases h'; rfl

/-- Lower an operand of slice type `τ` as a value. -/
theorem Succ.bindVal {β : Type} {x : LM (Option AExpr)} {ty : QualType} {τ : Ty} (hx : Succ x (ValOk ty))
    (hτ : Slice1.QualType.slice? ty = some τ) {f : AExpr → LM β} {P : β → Prop}
    (hf : ∀ v : AExpr, v.1 = sty τ → Succ (f v) P) : Succ (x >>= fun r => needVal r >>= f) P :=
  Succ.bind hx fun r hr => by
    obtain ⟨v, rfl, hv⟩ := hr τ hτ
    exact Succ.bind (succ_needVal rfl) fun _ h => h ▸ hf v hv

theorem sty_int : sty .int = .cint := rfl

theorem sty_ptr (τ : Ty) : sty (.ptr τ) = .ptr := rfl

end VerifiedCC.Proof.Lower
