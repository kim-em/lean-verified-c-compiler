/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

/-!
# The retained declarations change nothing for the units as elaborated

`C.Linked.retained` (docs/design/COMMONS.md, section 3) is empty for the
units as elaborated (`Main.srcOf`'s structure literal leaves it at its
default). With no retained declaration, `unitSyms`' keep list is empty,
and `Linked.syms` is the old definition: the symbols a unit defines, or
declares and uses.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- An empty keep list is `unitSyms`' default: the symbols a unit
defines, or declares and uses. -/
theorem unitSyms_nil (u : Nat) (P : Ast.Program) : unitSyms u P [] = unitSyms u P := rfl

/-- With no retained declaration, `unitSyms` keeps exactly the
definitions and the used declarations (the definition before
`Linked.retained`). -/
theorem unitSyms_nil_eq (u : Nat) (P : Ast.Program) : unitSyms u P [] =
    (P.globals.toList.filter fun g => g.status != .declaration || (usedSyms P).contains g.symbol).map
        (fun g => symOf u g.symbol g.linkage) ++
      (P.functions.toList.filter fun f => f.body.isSome || (usedSyms P).contains f.symbol).map
        (fun f => symOf u f.symbol f.linkage) := by
  simp [unitSyms]

/-- **A link that retains no declaration has the old symbols**:
`Linked.syms` with `retained` empty is the deduplicated symbols each
unit defines, or declares and uses. -/
theorem syms_of_retained_nil (L : Linked) (h : L.retained = fun _ => []) :
    L.syms = dedup (L.units.zipIdx.flatMap fun (P, u) => unitSyms u P) := by
  simp only [Linked.syms, h]

/-- The units as elaborated retain nothing: a `Linked` built without the
field (as `Main.srcOf` builds it) has the old symbols, by `rfl`. -/
theorem syms_mk (T : Target) (units : List Ast.Program) (prof : Nat → Profile) :
    (Linked.mk T units prof (fun _ => []) []).syms =
      dedup (units.zipIdx.flatMap fun (P, u) => unitSyms u P) := rfl

end VerifiedCC.C

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Compile

/-- `srcOf` retains nothing, so its symbols are the old ones (`rfl`). -/
theorem srcOf_syms (T : Target) (units : List (Opts × Ast.Program)) :
    (srcOf T units).syms = C.dedup ((units.map (·.2)).zipIdx.flatMap fun (P, u) => C.unitSyms u P) := rfl

end VerifiedCC.Main


namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- `rewriteCommon` leaves an entry that is no common definition alone. -/
theorem rewriteCommon_of_not {names : List String} {g : GlobalVar} (h : g.isCommonDef = false) :
    rewriteCommon names g = g := by
  simp [rewriteCommon, h]

/-- A unit with no common definition has none to retain. -/
theorem commonsOf_of_not {names : List String} {P : Ast.Program}
    (h : ∀ g ∈ P.globals.toList, g.isCommonDef = false) : commonsOf names P = [] := by
  simp only [commonsOf, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro g hg
  simp [h g hg]

/-- **The rewrites change nothing when no unit has a common
definition**: with no retained declaration either, `rewriteCommons` is
the identity, whatever the names. -/
theorem rewriteCommons_of_noCommons {L : Linked} (names : List String)
    (h : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.isCommonDef = false) (hr : L.retained = fun _ => []) :
    L.rewriteCommons names = L := by
  have hu : (L.units.map fun P => { P with globals := P.globals.map (rewriteCommon names) }) = L.units := by
    conv => rhs; rw [← List.map_id L.units]
    apply List.map_congr_left
    intro P hP
    have : P.globals.map (rewriteCommon names) = P.globals := by
      apply Array.ext'
      simp only [Array.toList_map]
      conv => rhs; rw [← List.map_id P.globals.toList]
      exact List.map_congr_left fun g hg => rewriteCommon_of_not (h P hP g hg)
    simp [this]
  have hk : (fun u => L.retained u ++ ((L.units[u]?).map (commonsOf names)).getD []) = L.retained := by
    funext u
    rw [hr]
    cases hP : L.units[u]? with
    | none => rfl
    | some P => simp [commonsOf_of_not (h P (List.mem_of_getElem? hP))]
  cases L
  simp only [Linked.rewriteCommons] at hu hk ⊢
  rw [hu, hk]

end VerifiedCC.C

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Compile

/-- **With no common definition in the units, the resolved source is the
source as elaborated**: `srcJ` and `srcAt` are `srcOf`. -/
theorem srcAt_eq_srcOf {T : Target} {units : List (Opts × Ast.Program)} (foreign : List VerifiedCC.Target.Link.Component)
    (h : ∀ u ∈ units, ∀ g ∈ u.2.globals.toList, g.isCommonDef = false) :
    srcJ T units = srcOf T units ∧ srcAt T units foreign = srcOf T units := by
  have hs : ∀ P ∈ (srcOf T units).units, ∀ g ∈ P.globals.toList, g.isCommonDef = false := by
    intro P hP g hg
    simp only [srcOf, List.mem_map] at hP
    obtain ⟨u, hu, rfl⟩ := hP
    exact h u hu g hg
  have hj : srcJ T units = srcOf T units := C.rewriteCommons_of_noCommons _ hs rfl
  refine ⟨hj, ?_⟩
  simp only [srcAt, C.Linked.overrideCommons, hj]
  exact C.rewriteCommons_of_noCommons _ hs rfl

end VerifiedCC.Main
