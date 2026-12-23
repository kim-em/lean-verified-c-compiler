/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

/-!
# The load interface and the run's interface of Theorem 2D

`Main.RefinesDynAt` reads two interfaces. Its load premises
(`Open.LinkLoaded`, the footprint inside `E.imageArea`) read
`Main.dynIface T exe lib`: the interface of the units resolved with the
fixed choice `Main.extChoice`. Its run (`Open.lts (dynImage … F)`) and
`abiRel F P st` read `F := Open.ifaceOf (srcOf T R) (R.map (·.1.unitTag))`,
for `R` the units of the
existentially chosen admitted resolution `L'`, of some `C.LinkChoice`.

Binding across the images (`C.Linked.demoteLosers`) happens before any
choice, and both sides read the same demoted link: the number of images
plays no part. What a `LinkChoice` changes in a resolution is confined
to inline-only definitions (C17 6.7.4p7): the names of their internal
copies (`LinkChoice.copy`) and, at each direct call position of their
unit, whether the call is redirected to the copy (`LinkChoice.inlineAt`,
through `RefMap.callee`, which fires only for an `inlineUsable` name).

This module proves that when no unit has an inline-only definition, every
resolution is the `extChoice` one (`resolveWith_choice`), so every
admitted resolution has the load interface (`dynIface_agree`), and the
two readings of Theorem 2D coincide. With inline-only definitions the
units of two resolutions can differ (copy names and call targets), and
whether their interfaces agree is left open here.
-/

namespace VerifiedCC.Compile.DynIfaceAgree

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Main

theorem mem_of_mem_zipIdx {α : Type} {l : List α} {a : α} {i : Nat} (h : (a, i) ∈ l.zipIdx) : a ∈ l :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h)

/-- No unit of `L` has an inline-only function definition. -/
def NoInlineOnly (L : C.Linked) : Prop :=
  ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition ≠ .inlineOnly

theorem beq_inlineOnly {d : FunctionDef} (h : d ≠ .inlineOnly) : (d == .inlineOnly) = false := by
  cases d <;> first | rfl | exact absurd rfl h

theorem inlineUsable_false {P : Ast.Program} (h : ∀ f ∈ P.functions.toList, f.definition ≠ .inlineOnly)
    (s : String) : C.inlineUsable P s = false := by
  unfold C.inlineUsable
  rw [List.any_eq_false]
  intro g hg
  simp [beq_inlineOnly (h g hg)]

/-- Without inline-only definitions, a unit's reference map is the same
for every choice. -/
theorem refMap_choice {LE : C.LinkEnv} {L : C.Linked} {u : Nat} {P : Ast.Program}
    (h : ∀ f ∈ P.functions.toList, f.definition ≠ .inlineOnly) (ch ch' : C.LinkChoice) :
    L.refMap LE ch u P = L.refMap LE ch' u P := by
  simp only [C.Linked.refMap, inlineUsable_false h, Bool.and_false, Bool.false_eq_true, ite_false]

/-- Without inline-only definitions, a unit resolves the same for every choice. -/
theorem resolveUnit_choice {LE : C.LinkEnv} {L : C.Linked} {u : Nat} {P : Ast.Program}
    (h : ∀ f ∈ P.functions.toList, f.definition ≠ .inlineOnly) (ch ch' : C.LinkChoice) :
    L.resolveUnit LE ch u P = L.resolveUnit LE ch' u P := by
  have hnil : (P.functions.toList.filter fun f =>
      f.definition == .inlineOnly && !C.bodyDeadIn (C.liveFns P) f && !C.usesVaPack f) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    simp [beq_inlineOnly (h f hf)]
  simp only [C.Linked.resolveUnit, refMap_choice (L := L) (LE := LE) (u := u) h ch ch', hnil,
    List.map_nil]

/-- **Without inline-only definitions, resolution depends on no choice.** -/
theorem resolveWith_choice {LE : C.LinkEnv} {L : C.Linked} (h : NoInlineOnly L) (ch ch' : C.LinkChoice) :
    L.resolveWith LE ch = L.resolveWith LE ch' := by
  unfold C.Linked.resolveWith
  split
  · rfl
  · congr 1
    apply List.map_congr_left
    intro ⟨P, u⟩ hm
    exact resolveUnit_choice (h P (mem_of_mem_zipIdx hm)) ch ch'

/-- Demotion across images keeps every function's kind of definition. -/
theorem noInlineOnly_demote {D : C.Images} {L : C.Linked} (h : NoInlineOnly L) :
    NoInlineOnly (L.demoteLosers D) := by
  unfold C.Linked.demoteLosers
  split
  · intro P hP f hf
    simp only [List.mem_map] at hP
    obtain ⟨⟨Q, u⟩, hQ, rfl⟩ := hP
    simp only [List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have := h Q (mem_of_mem_zipIdx hQ) g hg
    unfold C.Linked.demoteFun
    split <;> simpa using this
  · exact h

theorem noInlineOnly_srcOf {T : Target} {units : List (Opts × Ast.Program)}
    (h : ∀ u ∈ units, ∀ f ∈ u.2.functions.toList, f.definition ≠ .inlineOnly) :
    NoInlineOnly (srcOf T units) := by
  intro P hP
  simp only [srcOf, List.mem_map] at hP
  obtain ⟨u, hu, rfl⟩ := hP
  exact h u hu

/-- **Every admitted resolution is the `extChoice` one** when no unit of
either image has an inline-only definition. -/
theorem resolvesIn_eq_ext {T : Target} {exe lib : DynImage} {L' : C.Linked}
    (h : DynNoInlineOnly exe lib)
    (hL : (srcOf T (dynUnits exe lib)).ResolvesIn (dynImages exe lib) (dynEnv exe lib) L') :
    L' = ((srcOf T (dynUnits exe lib)).demoteLosers (dynImages exe lib)).resolveWith (dynEnv exe lib)
      extChoice := by
  obtain ⟨_, ch, _, rfl⟩ := hL
  exact resolveWith_choice (noInlineOnly_demote (noInlineOnly_srcOf h)) ch extChoice

/-- **The run's interface is the load interface** (Theorem 2D,
`Main.RefinesDynAt`): when no unit of either image has an inline-only
definition, every admitted resolution `L'` of the joint units has the
interface `dynIface` that the load premises read. -/
theorem dynIface_agree {T : Target} {exe lib : DynImage} {L' : C.Linked}
    (h : ∀ u ∈ dynUnits exe lib, ∀ f ∈ u.2.functions.toList, f.definition ≠ .inlineOnly)
    (hL : (srcOf T (dynUnits exe lib)).ResolvesIn (dynImages exe lib) (dynEnv exe lib) L') :
    Open.ifaceOf (srcOf T (resUnits (dynUnits exe lib) L'))
      ((resUnits (dynUnits exe lib) L').map (·.1.unitTag)) = dynIface T exe lib := by
  rw [resolvesIn_eq_ext h hL]
  rfl

end VerifiedCC.Compile.DynIfaceAgree
