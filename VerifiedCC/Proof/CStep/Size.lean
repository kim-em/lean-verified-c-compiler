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

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- A scalar's size. -/
theorem objSize_scalar {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType} {n : Nat}
    (h : scalarSize T es t = some n) : objSize T cs es t = some n := by
  cases t <;> simp_all [objSize, scalarSize]
  all_goals (obtain ⟨h1, rfl⟩ := h; exact h1)

/-- A scalar's alignment. -/
theorem objAlign_scalar {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType} {n : Nat}
    (h : scalarAlign T es t = some n) : objAlign T cs es t = some n := by
  cases t <;> simp_all [objAlign, scalarAlign]

/-- `objSize` is `sizeOf` where that has a size. -/
theorem objSize_of_sizeOf {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType} {n : Nat}
    (h : C.sizeOf T es t = some n) : objSize T cs es t = some n := by
  match t, h with
  | .array (.mk e _ _) (.fixed k), h =>
    simp only [C.sizeOf, objSize] at h ⊢
    obtain ⟨n', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [objSize_scalar h1]; rfl
  | .array _ .incomplete, h | .array _ (.variable _), h | .array _ .unspecified, h =>
    simp [C.sizeOf, scalarSize] at h
  | .int _, h | .pointer _, h | .float _, h | .complex _, h | .nullptr, h => simpa [C.sizeOf, objSize] using h
  | .atomic .., h => simpa [C.sizeOf, objSize] using h
  | .void, h | .enum _, h | .function _, h | .composite _, h =>
    simp [C.sizeOf, scalarSize] at h

/-- `objAlign` is `alignOf` where that has an alignment. -/
theorem objAlign_of_alignOf {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType} {n : Nat}
    (h : alignOf T es t = some n) : objAlign T cs es t = some n := by
  match t, h with
  | .array (.mk e _ _) (.fixed k), h =>
    simp only [alignOf, objAlign] at h ⊢
    exact objAlign_scalar h
  | .array _ .incomplete, h | .array _ (.variable _), h | .array _ .unspecified, h =>
    simp [alignOf, scalarAlign] at h
  | .int _, h | .pointer _, h | .float _, h | .complex _, h | .nullptr, h => simpa [alignOf, objAlign] using h
  | .atomic .., h => simpa [alignOf, objAlign] using h
  | .void, h | .enum _, h | .function _, h | .composite _, h =>
    simp [alignOf, scalarAlign] at h

end VerifiedCC.Proof.CStep

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The composite table of a unit of the linked program. -/
theorem comps_of_unit {L : Linked} {u : Nat} {P : Program} (h : L.units[u]? = some P) : L.comps u = P.composites := by
  simp [Linked.comps, h]

theorem enums_of_unit {L : Linked} {u : Nat} {P : Program} (h : L.units[u]? = some P) : L.enums u = P.enums := by
  simp [Linked.enums, h]

/-- A local's block alignment (`C.localAlign`) is positive and divides 16
when the frontend's is and does. -/
theorem localAlign_ok {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {lv : LocalVar} (h0 : 0 < lv.align)
    (h16 : 16 % lv.align = 0) : 0 < C.localAlign T cs es lv ∧ 16 % C.localAlign T cs es lv = 0 := by
  have hle : lv.align ≤ 16 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h16)
  unfold C.localAlign
  split
  · split
    · rw [Nat.max_eq_right hle]; decide
    · exact ⟨h0, h16⟩
  · exact ⟨h0, h16⟩

/-- An object of no array type has the frontend's alignment. -/
theorem localAlign_of_not_array {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {lv : LocalVar}
    (h : ∀ e n, lv.type.ty ≠ .array e n) : C.localAlign T cs es lv = lv.align := by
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
