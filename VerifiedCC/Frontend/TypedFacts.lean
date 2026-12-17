/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed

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

theorem Typed.defsNodup (h : Typed p) :
    (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
theorem Typed.funcsNodup (h : Typed p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
theorem Typed.globalSize (h : Typed p) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      (C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·) = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact fun g hg hk => h.1.1.2 g ⟨hg, hk⟩
theorem Typed.funcs (h : Typed p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b
    | none => !(C.usedSyms p).contains f.symbol || (f.type.prototyped && !f.type.variadic)) = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2
theorem Typed.usedDecls (h : Typed p) : Typed.usedDeclsOk p = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true] at h; exact h.2

/-- A function `Typed.func` accepts is not variadic (`Typed.funTypeOk`). -/
theorem Typed.func_noVariadic {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body = true) : d.type.variadic = false := by
  simp only [Typed.func, Typed.funTypeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.1.2.1.1.1

/-- A function `Typed.func` accepts has no volatile parameter (they are
of slice types, which are not `volatile`). -/
theorem Typed.func_noVolParam {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body = true) : C.hasVolParam body = false := by
  simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at h
  have hs := h.1.1.1.1.1.1.1.2
  simp only [C.hasVolParam, List.any_eq_false]
  intro q hq hv
  have key : ∀ t : QualType, (Slice.QualType.slice? t).isSome = true → t.quals.volatile = false := by
    rintro ⟨t, qs, w⟩ h
    simp only [Slice.QualType.slice?] at h
    split at h
    · rename_i hn
      simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hn
      exact hn.1
    · simp at h
  rw [key _ (hs q hq)] at hv
  cases hv
/-! ### At either flag (`TypedAt`) -/

theorem TypedAt.funcsNodup {fl : Bool} (h : TypedAt fl p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [TypedAt, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
theorem TypedAt.funcs {fl : Bool} (h : TypedAt fl p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b fl
    | none => !(C.usedSyms p).contains f.symbol || (f.type.prototyped && !f.type.variadic)) = true := by
  simp only [TypedAt, Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2

/-- `Typed.func_noVariadic` at either flag. -/
theorem Typed.func_noVariadicAt {fl : Bool} {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body fl = true) : d.type.variadic = false := by
  cases fl
  · exact Typed.func_noVariadic h
  · simp only [Typed.func, Typed.funTypeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1.2.1.1.1

/-- A floating type of the slice is not `volatile` (`QualType.flt?`
asks plain qualifiers). -/
theorem flt_notVolatile {t : QualType} (h : (Slice.QualType.flt? t).isSome = true) : t.quals.volatile = false := by
  obtain ⟨t, qs, w⟩ := t
  show qs.volatile = false
  cases t <;> simp [Slice.QualType.flt?] at h
  rename_i k
  cases k <;> simp [Slice.plainQuals, Quals.isNone] at h <;> exact h.1.1.2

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
    have key : ∀ t : QualType, ((Slice.QualType.slice? t).isSome || (Slice.QualType.flt? t).isSome) = true →
        t.quals.volatile = false := by
      rintro ⟨t, qs, w⟩ h
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · simp only [Slice.QualType.slice?] at h
        split at h
        · rename_i hn
          simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hn
          exact hn.1
        · simp at h
      · exact flt_notVolatile h
    rw [key _ (hs q hq)] at hv
    cases hv
end

end VerifiedCC.Frontend
