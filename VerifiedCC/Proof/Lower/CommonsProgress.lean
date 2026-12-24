/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsAt
import VerifiedCC.Proof.Progress.Main

/-!
# Progress at the linked source the statements read (`srcAt`)

Lane A's progress (`C.progress`) is stated of any linked units with the
facts of `UnitsAt fl`: their target, and per unit `TypedAt fl`, `Scoped`
the incoming parameter types (their floating types only at
`fl = true`), which `IncomingOK` gives unconditionally, and `AutoNoVol`;
`unitsAt_srcAt` is the instance at `true` (and `vol := false`). The
commons' rewrites of `srcAt` keep each: `typed_rewriteProg` and
`scoped_rewriteProg` (`CommonsIntake.lean`), and `IncomingOK` and
`AutoNoVol` read only the functions and the composites, which the
rewrites keep. So `unitsAt_srcAt`: the units as the link resolves
them have the facts when the units as elaborated do.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile

theorem incomingOK_rewriteProg (N : List String) {P : Ast.Program} (h : Proof.Progress.IncomingOK P) :
    Proof.Progress.IncomingOK (rewriteProg N P) := by
  intro d hd; rw [rewriteProg_functions] at hd; exact h d hd

theorem autoNoVol_rewriteProg (N : List String) {P : Ast.Program}
    (h : Proof.Progress.AutoNoVol Target.x86_64_linux P) :
    Proof.Progress.AutoNoVol Target.x86_64_linux (rewriteProg N P) := by
  intro d hd; rw [rewriteProg_functions] at hd; rw [rewriteProg_composites]; exact h d hd

theorem memResOK_rewriteProg (N : List String) {P : Ast.Program}
    (h : Proof.Progress.MemResOK Target.x86_64_linux P) :
    Proof.Progress.MemResOK Target.x86_64_linux (rewriteProg N P) := by
  intro d hd; rw [rewriteProg_functions] at hd; rw [rewriteProg_composites, rewriteProg_enums]; exact h d hd

/-- **The units of `srcAt` have `UnitsAt`'s facts at `true`** (at
`vol := true`, `Frontend.Typed`'s) when the units as elaborated are `Typed`, `Scoped`,
`IncomingOK`, `MemResOK` and `AutoNoVol`. -/
theorem unitsAt_srcAt (units : List (Opts × Ast.Program)) (foreign : List VerifiedCC.Target.Link.Component)
    (ht : ∀ u ∈ units, Frontend.Typed u.2) (hs : ∀ u ∈ units, Proof.Progress.Scoped u.2)
    (hi : ∀ u ∈ units, Proof.Progress.IncomingOK u.2)
    (hmr : ∀ u ∈ units, Proof.Progress.MemResOK Target.x86_64_linux u.2)
    (hv : ∀ u ∈ units, Proof.Progress.AutoNoVol Target.x86_64_linux u.2) :
    Proof.Progress.UnitsAt true true (Main.srcAt .x86_64_linux units foreign) := by
  have hm : ∀ P ∈ (Main.srcAt .x86_64_linux units foreign).units, ∃ u ∈ units,
      P = rewriteProg (overriddenAt units foreign) (rewriteProg (shadowedAt units) u.2) := by
    intro P hP
    rw [srcAt_units] at hP
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hP
    obtain ⟨u, hu, rfl⟩ := hP
    exact ⟨u, hu, rfl⟩
  refine ⟨rfl, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hm P hP
    exact typed_rewriteProg _ _ _ (typed_rewriteProg _ _ _ (show Frontend.Typed.checkAt true u.2 false true = true from ht u hu))
  · obtain ⟨u, hu, rfl⟩ := hm P hP
    exact (scoped_rewriteProg _ _).trans ((scoped_rewriteProg _ _).trans (hs u hu))
  · obtain ⟨u, hu, rfl⟩ := hm P hP
    intro d hd b hb p hp
    have h := incomingOK_rewriteProg _ (incomingOK_rewriteProg _ (hi u hu)) d hd b hb p hp
    exact ⟨h.1, fun _ => h.2.1⟩
  · obtain ⟨u, hu, rfl⟩ := hm P hP
    exact memResOK_rewriteProg _ (memResOK_rewriteProg _ (hmr u hu))
  · obtain ⟨u, hu, rfl⟩ := hm P hP
    intro d hd b hb p hp
    exact (incomingOK_rewriteProg _ (incomingOK_rewriteProg _ (hi u hu)) d hd b hb p hp).2.2
  · obtain ⟨u, hu, rfl⟩ := hm P hP
    exact autoNoVol_rewriteProg _ (autoNoVol_rewriteProg _ (hv u hu))

end VerifiedCC.Proof.Lower
