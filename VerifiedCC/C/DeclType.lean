/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Declared types of objects (`C.DeclTypeOK`, issue #1207)

A used declaration has a size (`objSize`) or is an array of unknown
length of elements with a positive size (`incElemSize`). These lemmas
give `Linked.WF`'s clauses for incomplete arrays (`elemDiv`, `envSized`)
of a link in which every used declaration has a size, as every link
without a used declaration of an array of unknown length has.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A type with a size is no array of unknown length. -/
theorem incElemSize_eq_none {T : Target} {cs : Array Composite} {t : CType}
    (h : (objSize T cs t).isSome = true) : incElemSize T cs t = none := by
  match t, h with
  | .array _ .incomplete, h => simp [objSize, scalarSize] at h
  | .array _ (.fixed _), _ => rfl
  | .array _ (.variable _), _ => rfl
  | .array _ .unspecified, _ => rfl
  | .void, _ | .int _, _ | .enum _, _ | .float _, _ | .complex _, _ | .pointer _, _ | .function _, _
  | .composite _, _ | .nullptr, _ | .atomic _ _ _, _ => rfl

theorem incElemSize_ne_some {T : Target} {cs : Array Composite} {t : CType} {e : Nat}
    (h : (objSize T cs t).isSome = true) : incElemSize T cs t ≠ some e := by
  rw [incElemSize_eq_none h]; simp

/-- A type with a size is a `DeclTypeOK` one. -/
theorem DeclTypeOK.of_size {T : Target} {cs : Array Composite} {t : CType}
    (h : (objSize T cs t).isSome = true) : DeclTypeOK T cs t := .inl h

/-- A `DeclTypeOK` type is one with a size or an array of unknown length
with an element size. -/
theorem DeclTypeOK.cases {T : Target} {cs : Array Composite} {t : CType} (h : DeclTypeOK T cs t) :
    (objSize T cs t).isSome = true ∨ ∃ e n, t = .array e .incomplete ∧ objSize T cs e.ty = some n ∧ 0 < n := by
  rcases h with h | h
  · exact .inl h
  · right
    match t, h with
    | .array e .incomplete, h =>
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
      simp only [incElemSize, Option.filter_eq_some_iff] at hn
      exact ⟨e, n, rfl, hn.1, by simpa using hn.2⟩

theorem not_incElem {T : Target} {cs : Array Composite} {t : CType}
    (h : (objSize T cs t).isSome = true) : ¬ (incElemSize T cs t).isSome = true := by
  rw [incElemSize_eq_none h]; simp

/-- An array of unknown length of elements with a positive size is one
`incElemSize` gives the element size of. -/
theorem incElemSize_of {T : Target} {cs : Array Composite} {e : QualType} {n : Nat}
    (he : objSize T cs e.ty = some n) (hn : 0 < n) : incElemSize T cs (.array e .incomplete) = some n := by
  simp [incElemSize, he, hn]

/-- **A used declaration of an object with a volatile part has a size**
(`Linked.WF.objTypes` and `Linked.WF.volSized`, #1207): its type is
`DeclTypeOK`, and an array of unknown length with a volatile part is
refused. -/
theorem Linked.WF.used_sized_of_volatile {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms)
    {d : Nat × GlobalVar} (hd : d ∈ L.objDecls s) (hu : L.DeclUsed d) (hv : hasVolatile d.2.type = true) :
    ∃ n, objSize L.target (L.comps d.1) d.2.type.ty = some n := by
  rcases (hwf.objTypes s hs d hd hu).cases with h | ⟨e, n, ht, he, hn⟩
  · exact Option.isSome_iff_exists.1 h
  · have hi : (incElemSize L.target (L.comps d.1) d.2.type.ty).isSome = true := by
      rw [ht, incElemSize_of he hn]; rfl
    rw [hwf.volSized s hs d hd hu hi] at hv; cases hv

/-- A used declaration of an object no unit defines has a size
(`Linked.WF.envSized`). -/
theorem Linked.WF.used_sized_of_env {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms)
    (hdefs : L.objDefs s = []) {d : Nat × GlobalVar} (hd : d ∈ L.objDecls s) (hu : L.DeclUsed d) :
    ∃ n, objSize L.target (L.comps d.1) d.2.type.ty = some n :=
  Option.isSome_iff_exists.1 (hwf.envSized s hs hdefs d hd hu)

end VerifiedCC.C
