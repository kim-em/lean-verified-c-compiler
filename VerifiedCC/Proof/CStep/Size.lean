/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Sizes of object types with structures and unions

`C.objSize` and `C.objAlign` (the sizes and alignments of object types
with a unit's composite table) agree with `C.sizeOf` and `C.alignOf` on
the types those give a size: scalars and arrays of scalars.
-/

namespace VerifiedCC.Proof.CStep

open CFrontend CFrontend.Ast VerifiedCC.C

theorem elemSize_of_scalar {T : Target} {cs : Array Composite} {t : CType} {n : Nat}
    (h : scalarSize T t = some n) : elemSize T cs t = some n := by
  cases t <;> simp_all [elemSize, scalarSize]

theorem elemAlign_of_scalar {T : Target} {cs : Array Composite} {t : CType} {n : Nat}
    (h : scalarAlign T t = some n) : elemAlign T cs t = some n := by
  cases t <;> simp_all [elemAlign, scalarAlign]

/-- `objSize` is `sizeOf` where that has a size. -/
theorem objSize_of_sizeOf {T : Target} {cs : Array Composite} {t : CType} {n : Nat}
    (h : C.sizeOf T t = some n) : objSize T cs t = some n := by
  match t, h with
  | .array (.mk e _ _) (.fixed k), h =>
    simp only [C.sizeOf, objSize] at h ⊢
    obtain ⟨n', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [elemSize_of_scalar h1]; rfl
  | .array _ .incomplete, h => simp [C.sizeOf, scalarSize] at h
  | .int _, h | .pointer _, h | .float _, h | .complex _, h => simpa [C.sizeOf, objSize, elemSize] using h
  | .void, h | .enum _, h | .function _, h | .composite _, h | .nullptr, h =>
    simp [C.sizeOf, scalarSize] at h

/-- `objAlign` is `alignOf` where that has an alignment. -/
theorem objAlign_of_alignOf {T : Target} {cs : Array Composite} {t : CType} {n : Nat}
    (h : alignOf T t = some n) : objAlign T cs t = some n := by
  match t, h with
  | .array (.mk e _ _) (.fixed k), h =>
    simp only [alignOf, objAlign] at h ⊢
    exact elemAlign_of_scalar h
  | .array _ .incomplete, h => simp [alignOf, scalarAlign] at h
  | .int _, h | .pointer _, h | .float _, h | .complex _, h => simpa [alignOf, objAlign, elemAlign] using h
  | .void, h | .enum _, h | .function _, h | .composite _, h | .nullptr, h =>
    simp [alignOf, scalarAlign] at h

/-- A scalar's size. -/
theorem objSize_scalar {T : Target} {cs : Array Composite} {t : CType} {n : Nat}
    (h : scalarSize T t = some n) : objSize T cs t = some n := by
  cases t <;> simp_all [objSize, elemSize, scalarSize]

end VerifiedCC.Proof.CStep

namespace VerifiedCC.Proof.CStep

open CFrontend CFrontend.Ast VerifiedCC.C

/-- The composite table of a unit of the linked program. -/
theorem comps_of_unit {L : Linked} {u : Nat} {P : Program} (h : L.units[u]? = some P) : L.comps u = P.composites := by
  simp [Linked.comps, h]

/-- A local's block alignment (`C.localAlign`) is positive and divides 16
when the frontend's is and does. -/
theorem localAlign_ok {T : Target} {cs : Array Composite} {lv : LocalVar} (h0 : 0 < lv.align)
    (h16 : 16 % lv.align = 0) : 0 < C.localAlign T cs lv ∧ 16 % C.localAlign T cs lv = 0 := by
  have hle : lv.align ≤ 16 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h16)
  unfold C.localAlign
  split
  · split
    · rw [Nat.max_eq_right hle]; decide
    · exact ⟨h0, h16⟩
  · exact ⟨h0, h16⟩

/-- An object of no array type has the frontend's alignment. -/
theorem localAlign_of_not_array {T : Target} {cs : Array Composite} {lv : LocalVar}
    (h : ∀ e n, lv.type.ty ≠ .array e n) : C.localAlign T cs lv = lv.align := by
  unfold C.localAlign
  split
  · rename_i heq _; exact absurd heq (h _ _)
  · rfl

/-- The steps the lowering runs for an initialisation (`C.initPre`): the
frontend's, and the zeroing of a structure or union. -/
theorem mem_initPre {ty : QualType} {steps : Array InitStep} {st : InitStep} :
    st ∈ C.initPre ty steps ↔ (C.holdsComp ty.ty = true ∧ st = .zero #[]) ∨ st ∈ steps.toList := by
  unfold C.initPre
  split <;> simp_all

/-- A store step of `C.initPre` is one of the frontend's. -/
theorem store_mem_initPre {ty ty' : QualType} {steps : Array InitStep} {path e}
    (h : InitStep.store path e ∈ C.initPre ty steps) : InitStep.store path e ∈ C.initPre ty' steps := by
  rw [mem_initPre] at h ⊢
  rcases h with ⟨-, h⟩ | h
  · cases h
  · exact .inr h

end VerifiedCC.Proof.CStep
