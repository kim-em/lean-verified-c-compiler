/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Frontend.CallTypeFacts

/-!
# The conjuncts of `Typed.check`, by name

Named accessors of `Typed`'s conjuncts, for the proofs, so that a new
conjunct does not move every proof's projections. They are in their own
module, apart from the trusted check, so that a mutation of the check
(scripts/mutation_check.py) is not caught here, before its named test.
-/

namespace VerifiedCC.Frontend

section
open LeanCFrontend LeanCFrontend.Ast
variable {p : Program}

/-- A parameter or result type `Typed.sigTyOk` accepts is a slice type. -/
theorem Typed.sigTyOk_slice {es : Array EnumInfo} {q : QualType} (h : Typed.sigTyOk es q = true) :
    (Slice.QualType.slice? es q).isSome = true := by
  simp only [Typed.sigTyOk, Bool.and_eq_true] at h; exact h.2

/-- A parameter or result type `Typed.sigTyOk` accepts is not an
enumerated type (until docs/design/ENUMS.md E3-ii). -/
theorem Typed.sigTyOk_not_enum {es : Array EnumInfo} {q : QualType} {vo : Bool} (h : Typed.sigTyOk es q vo = true) :
    ∀ e, q.ty ≠ .enum e := by
  intro e he
  simp [Typed.sigTyOk, he, Slice.CType.enumHeld] at h

/-- `Typed.sigTyOk`, or a floating type. -/
theorem Typed.sigTyOk_or_slice {es : Array EnumInfo} {q : QualType}
    (h : (Typed.sigTyOk es q || (Slice.QualType.flt? q).isSome) = true) :
    ((Slice.QualType.slice? es q).isSome || (Slice.QualType.flt? q).isSome) = true := by
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp_left Typed.sigTyOk_slice

/-- The facts of a typed string step (`Typed.initStep`, `Slice.strArrOk`):
the array it initialises, of `n` elements of an integer kind `k` of the
slice, within the object, with no volatile part and not inside a
volatile object, and the counts `C.Step.initString` asks for. -/
theorem Typed.strStep_facts {X : Typed.Ctx} {ty : QualType} {path : Array SubobjectStep} {units : Array Nat}
    {count : Nat} {fl vla vo : Bool} (h : Typed.initStep X ty (.string path units count) fl vla vo = true) :
    ∃ off sty k qs a n, C.subobject X.T X.P.composites X.P.enums ty path.toList = some (off, sty) ∧
      sty.ty = .array (.mk (.int k) qs a) (.fixed n) ∧ Slice.intKindOk k = true ∧ C.hasVolatile sty = false ∧
      C.volAbove X.P.composites ty path.toList = false ∧ count = min n units.size ∧ units.size ≤ n + 1 ∧
      Typed.fits X ty off sty = true := by
  simp only [Typed.initStep] at h
  split at h <;> try cases h
  rename_i off sty hsub
  simp only [Bool.and_eq_true] at h
  obtain ⟨hf, ha⟩ := h
  unfold Slice.strArrOk at ha
  split at ha
  · rename_i k qs a n hty
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨hk, hv⟩, hva⟩, hc⟩, hn⟩ := ha
    exact ⟨off, sty, k, qs, a, n, hsub, hty, hk, hv, hva, hc, hn, hf⟩
  · cases ha

/-- `Typed.check` is `checkAt` at `vla := false` and `vol := true`: the
language the compiler accepts has volatile lvalues of the objects the
slice admits (c-2c's first flip). -/
theorem Typed.check_eq_checkAt (p : Program) : Typed.check p = Typed.checkAt true p false true := rfl

theorem Typed.funcsNodup (h : Typed p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
theorem Typed.funcs (h : Typed p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b true false true
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped ||
        f.type.params.isEmpty && !f.type.variadic) = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2
theorem Typed.usedDecls (h : Typed p) : Typed.usedDeclsOk p true true = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true] at h; exact h.2

/-- A function `Typed.func` accepts has no volatile parameter (they are
of slice types, which are not `volatile`). -/
theorem Typed.func_noVolParam {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body = true) : C.hasVolParam body = false := by
  simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
  have hs := h.1.1.1.1.1.1.1.2
  simp only [C.hasVolParam, List.any_eq_false]
  intro q hq hv
  have key : ∀ t : QualType, (Slice.QualType.slice? p.enums t).isSome = true → t.quals.volatile = false := by
    rintro ⟨t, qs, w⟩ h
    simp only [Slice.QualType.slice?] at h
    split at h
    · rename_i hn
      simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hn
      exact hn.1.1
    · simp at h
  rw [key _ (Typed.sigTyOk_slice (hs q hq))] at hv
  cases hv
/-! ### At either flag (`TypedAt`) -/

/-- The facts of `Typed.checkAt` at the flags `fl` and `vo` (not `vla`),
of which `TypedAt`'s are the instances at `vo := true`. -/
theorem Typed.checkAt_defsNodup {fl vo : Bool} (h : Typed.checkAt fl p false vo = true) :
    (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup := by
  simp only [Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
theorem Typed.checkAt_globalSize {fl vo : Bool} (h : Typed.checkAt fl p false vo = true) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      (C.objSize Target.x86_64_linux p.composites p.enums g.type.ty).any (0 < ·) = true := by
  simp only [Typed.checkAt, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact fun g hg hk => h.1.1.2 g ⟨hg, hk⟩
theorem Typed.checkAt_funcsNodup {fl vo : Bool} (h : Typed.checkAt fl p false vo = true) :
    (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
theorem Typed.checkAt_funcs {fl vo : Bool} (h : Typed.checkAt fl p false vo = true) :
    ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b fl false vo
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped ||
        f.type.params.isEmpty && !f.type.variadic) = true := by
  simp only [Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2

theorem TypedAt.defsNodup {fl : Bool} (h : TypedAt fl p) :
    (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup :=
  Typed.checkAt_defsNodup h
theorem TypedAt.globalSize {fl : Bool} (h : TypedAt fl p) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      (C.objSize Target.x86_64_linux p.composites p.enums g.type.ty).any (0 < ·) = true :=
  Typed.checkAt_globalSize h
theorem TypedAt.funcsNodup {fl : Bool} (h : TypedAt fl p) : (p.functions.toList.map (·.symbol)).Nodup :=
  Typed.checkAt_funcsNodup h
theorem TypedAt.funcs {fl : Bool} (h : TypedAt fl p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b fl false true
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped ||
        f.type.params.isEmpty && !f.type.variadic) = true :=
  Typed.checkAt_funcs h

/-- **A variadic definition `Typed.func` accepts has a prototype** (C17
6.7.6p1: a function declarator with an identifier list has no ellipsis;
`Typed.func` asks it). -/
theorem Typed.func_variadicProto {fl vo : Bool} {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body fl false vo = true) (hv : d.type.variadic = true) : d.type.prototyped = true := by
  cases hp : d.type.prototyped
  · cases fl <;> simp [Typed.func, hv, hp] at h
  · rfl

/-- A floating type of the slice is not `volatile` (`QualType.flt?`
asks the slice's qualifiers, `sliceQuals`). -/
theorem flt_notVolatile {t : QualType} (h : (Slice.QualType.flt? t).isSome = true) : t.quals.volatile = false := by
  obtain ⟨t, qs, w⟩ := t
  show qs.volatile = false
  cases t <;> simp [Slice.QualType.flt?] at h
  rename_i k
  cases k <;> simp [Slice.sliceQuals] at h <;> exact h.1.1

/-- `Typed.func_noVolParam` at either flag: a floating parameter's type
is unqualified (`QualType.flt?`). -/
theorem Typed.func_noVolParamAt {fl : Bool} {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body fl = true) : C.hasVolParam body = false := by
  cases fl
  · exact Typed.func_noVolParam h
  · simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
    have hs := h.1.1.1.1.1.1.1.1.2
    simp only [C.hasVolParam, List.any_eq_false]
    intro q hq hv
    have key : ∀ t : QualType, ((Slice.QualType.slice? p.enums t).isSome || (Slice.QualType.flt? t).isSome) = true →
        t.quals.volatile = false := by
      rintro ⟨t, qs, w⟩ h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [Slice.QualType.slice?] at h
        split at h
        · rename_i hn
          simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hn
          exact hn.1.1
        · simp at h
      · exact flt_notVolatile h
    rw [key _ (Typed.sigTyOk_or_slice (hs q hq))] at hv
    cases hv
end

end VerifiedCC.Frontend
