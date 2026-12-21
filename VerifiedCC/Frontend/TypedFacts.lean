/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.DeclType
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
theorem Typed.sigTyOk_slice {q : QualType} (h : Typed.sigTyOk q = true) :
    (Slice.QualType.slice? q).isSome = true := by
  simp only [Typed.sigTyOk, Bool.and_eq_true] at h; exact h.1

/-- A parameter or result type `Typed.sigTyOk` accepts holds no pointer
to a function (fn-ptr F3b's). -/
theorem Typed.sigTyOk_noFn {q : QualType} (h : Typed.sigTyOk q = true) :
    Slice.CType.fnPtrHeld q.ty = false := by
  simp only [Typed.sigTyOk, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

/-- `Typed.sigTyOk`, or a floating type. -/
theorem Typed.sigTyOk_or_slice {q : QualType}
    (h : (Typed.sigTyOk q || (Slice.QualType.flt? q).isSome) = true) :
    ((Slice.QualType.slice? q).isSome || (Slice.QualType.flt? q).isSome) = true := by
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp_left Typed.sigTyOk_slice

/-- The facts of a typed string step (`Typed.initStep`, `Slice.strArrOk`):
the array it initialises, of `n` elements of an integer kind `k` of the
slice, within the object, with no volatile part and not inside a
volatile object, and the counts `C.Step.initString` asks for. -/
theorem Typed.strStep_facts {X : Typed.Ctx} {ty : QualType} {path : Array SubobjectStep} {units : Array Nat}
    {count : Nat} {fl : Bool} (h : Typed.initStep X ty (.string path units count) fl = true) :
    ∃ off sty k qs a n, C.subobject X.T X.P.composites ty path.toList = some (off, sty) ∧
      sty.ty = .array (.mk (.int k) qs a) (.fixed n) ∧ Slice.intKindOk k = true ∧ C.hasVolatile sty = false ∧
      C.volAbove X.P.composites ty path.toList = false ∧ count = min n units.size ∧ units.size ≤ n + 1 ∧
      Typed.fits X ty off sty = true := by
  cases fl <;> simp only [Typed.initStep] at h <;> split at h <;> try cases h
  all_goals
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

theorem Typed.funcsNodup (h : Typed p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
theorem Typed.funcs (h : Typed p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b true
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped) = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2
theorem Typed.usedDecls (h : Typed p) : Typed.usedDeclsOk p true = true := by
  simp only [Typed, Typed.check, Typed.checkAt, Bool.and_eq_true] at h; exact h.2

/-- A function `Typed.func` accepts is not variadic (`Typed.funTypeOk`). -/
theorem Typed.func_noVariadic {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body = true) : d.type.variadic = false := by
  simp only [Typed.func, Typed.funTypeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact (Slice.defType_variadic d body).symm.trans h.1.1.1.1.1.2.1.1.1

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
      exact hn.1.1
    · simp at h
  rw [key _ (hs q hq)] at hv
  cases hv
/-! ### At either flag (`TypedAt`) -/

theorem TypedAt.defsNodup {fl : Bool} (h : TypedAt fl p) :
    (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup := by
  simp only [TypedAt, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
/-- A kept global has a type of positive size, or is a declaration of
an array of unknown length of elements of positive size (#1207). -/
theorem TypedAt.globalSize {fl : Bool} (h : TypedAt fl p) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      ((C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·) ||
        (g.status == .declaration && (C.incElemSize Target.x86_64_linux p.composites g.type.ty).isSome)) = true := by
  simp only [TypedAt, Typed.checkAt, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact fun g hg hk => h.1.1.2 g ⟨hg, hk⟩

/-- A kept global with a size has a positive one. -/
theorem TypedAt.globalSize_sized {fl : Bool} (h : TypedAt fl p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hk : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true)
    (hs : (C.objSize Target.x86_64_linux p.composites g.type.ty).isSome = true) :
    (C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·) = true := by
  have := h.globalSize g hg hk
  rw [C.incElemSize_eq_none hs] at this
  simpa using this

/-- A global the unit defines has a type of positive size. -/
theorem TypedAt.globalSize_def {fl : Bool} (h : TypedAt fl p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hd : (g.status != .declaration) = true) :
    (C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·) = true := by
  have := h.globalSize g hg (by simp [hd])
  have hd' : (g.status == .declaration) = false := by
    revert hd; cases g.status <;> decide
  simpa [hd'] using this
theorem TypedAt.funcsNodup {fl : Bool} (h : TypedAt fl p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [TypedAt, Typed.checkAt, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2
theorem TypedAt.funcs {fl : Bool} (h : TypedAt fl p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed.func Target.x86_64_linux p f b fl
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped) = true := by
  simp only [TypedAt, Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2

/-- `Typed.func_noVariadic` at either flag. -/
theorem Typed.func_noVariadicAt {fl : Bool} {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body fl = true) : d.type.variadic = false := by
  cases fl
  · exact Typed.func_noVariadic h
  · simp only [Typed.func, Typed.funTypeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (Slice.defType_variadic d body).symm.trans h.1.1.1.1.1.2.1.1.1

/-- **A variadic definition `Typed.func` accepts has a prototype** (C17
6.7.6.3: an identifier list has no ellipsis). The simulation of a call
into a variadic definition reads it (`Proof.Lower.lc_of_c`,
`Proof.Lower.call_reach`), not `func_noVariadicAt`, so it survives the
acceptance of variadic definitions (varargs-defs 1a-ii), which must
check it. Today it holds as no definition `Typed.func` accepts is
variadic. -/
theorem Typed.func_variadicProto {fl : Bool} {T : Target} {d : FunctionDecl} {body : FunctionBody}
    (h : Typed.func T p d body fl = true) (hv : d.type.variadic = true) : d.type.prototyped = true := by
  rw [Typed.func_noVariadicAt h] at hv; cases hv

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
    have key : ∀ t : QualType, ((Slice.QualType.slice? t).isSome || (Slice.QualType.flt? t).isSome) = true →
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
    rw [key _ (hs q hq)] at hv
    cases hv
end

end VerifiedCC.Frontend
