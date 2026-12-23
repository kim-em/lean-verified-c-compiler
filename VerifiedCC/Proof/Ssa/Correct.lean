/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Fwd
import VerifiedCC.Proof.Ssa.Construct

/-!
# `Ssa.correct_gen`: construction refines, given consistent certificates

docs/design/SSA.md, section 3.3. For units whose functions are all
constructible (`AllOk`) and whose certificates are consistent (`Good`),
the constructed units refine the originals, by a backward simulation
(`bsim`): every step of the constructed units is a step of the originals
with the same label (`step_back`), except an added entry's jump, which
decreases the index; and the constructed units step wherever the
originals do (`step_fwd`), or are at an added entry's jump, which always
steps. `Ssa.correct` (`Proof/Ssa/Construct.lean`) discharges both
premises.
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

variable (gs : List Cfg.Unit) (E : C.EnvSpec)

/-- The simulation of the original units by the constructed ones. -/
def bsim (hG : Good) (hall : AllOk gs) : BSim (Cfg.lts (gs.map ssa) E) (Cfg.lts gs E) where
  R i t s := SR i t.1 s.1 ∧ t.2 = s.2
  final := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hf
    refine .inr ⟨(s, sl), Star.refl _, ?_⟩
    cases hr with
    | wait hstk =>
      cases hstk with
      | nil => trivial
      | cons _ _ => exact hf.elim
    | halted => trivial
    | _ => exact hf.elim
  ub := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | wrong => exact ⟨_, Star.refl _, .inl trivial⟩
    | _ => exact hu.elim
  envBad := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | envWrong => exact ⟨_, Star.refl _, .inr trivial⟩
    | _ => exact hu.elim
  trap := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | trapped => exact .inr ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  progress := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, rfl⟩ hnf
    cases hr with
    | start hst _ =>
      obtain ⟨t₁, ht⟩ := hst.progress (gs := gs) (E := E) (log := tl)
      exact .inr (.inr (.inr (.inr ⟨none, (t₁, tl ++ []), ht, rfl⟩)))
    | @run a' body' term' stk' a body term stk m hrr hstk =>
      by_cases hex : ∃ l s₁, Step instrSem gs E tl (.run body term a stk m) l s₁
      · obtain ⟨l, s₁, hs⟩ := hex
        obtain ⟨t₁, ht⟩ := step_fwd hG hall (.run hrr hstk) hs
        exact .inr (.inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩)))
      · exact .inr (.inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h,
          fun l s' h => hex ⟨l, s'.1, h.1⟩⟩)
    | @wait stk' stk m hstk =>
      cases hstk with
      | nil => exact (hnf trivial).elim
      | @cons f' f s' s hf hs' =>
        by_cases hex : ∃ l s₁, Step instrSem gs E tl (.wait (f :: s) m) l s₁
        · obtain ⟨l, s₁, hs⟩ := hex
          obtain ⟨t₁, ht⟩ := step_fwd hG hall (.wait (.cons hf hs')) hs
          exact .inr (.inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩)))
        · exact .inr (.inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h,
            fun l s' h => hex ⟨l, s'.1, h.1⟩⟩)
    | wrong => exact .inl ⟨_, Star.refl _, .inl trivial⟩
    | envWrong => exact .inl ⟨_, Star.refl _, .inr trivial⟩
    | halted => exact (hnf trivial).elim
    | trapped => exact .inr (.inr (.inr (.inl trivial)))
    | refused => exact .inr (.inr (.inl trivial))
  step := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ l ⟨t', tl'⟩ ⟨hr, rfl⟩ ⟨ht, ht2⟩
    rcases step_back hG hall hr ht with ⟨s', j, hs, hr'⟩ | ⟨rfl, rfl, hr'⟩
    · refine .inr ⟨j, (s', tl ++ l.toList), ⟨hr', ht2⟩, .inl ?_⟩
      simpa using Plus.step (L := Cfg.lts gs E) (s' := (s', tl ++ l.toList)) ⟨hs, rfl⟩ (Star.refl _)
    · exact .inr ⟨0, (s, tl), ⟨hr', by simpa using ht2⟩, .inr ⟨Star.refl _, by omega⟩⟩

/-- **Construction refines**, given constructible functions with
consistent certificates. -/
theorem correct_gen (hG : Good) (hall : AllOk gs) (m₀ : C.Mem) :
    Refines (Cfg.lts (gs.map ssa) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  (bsim gs E hG hall).refines (i := 0) ⟨.wait .nil, rfl⟩

/-- **Every certificate the construction uses is consistent.** -/
theorem good : Good := by
  intro f hok
  simp only [ok, nodupB_nil, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨_, hnd⟩, hp⟩ := hok
  apply cert_consistent
  · intro l b hb
    rcases mem_pre_blocks (Func.block_mem hb) with h | rfl
    · exact hnd _ h
    · simp [entryBlock]
  · exact hasPred_false hp

/-- The functions of well-formed units with distinct block parameters
are all constructible. -/
theorem allOk {gs : List Cfg.Unit} (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) : AllOk gs := by
  intro u sym fn h
  unfold funcIn at h
  cases hu : gs[u]? with
  | none => rw [hu] at h; cases h
  | some g =>
    rw [hu] at h
    have hg := List.mem_of_getElem? hu
    have hf := List.mem_of_find?_eq_some h
    exact ok_of (hok g hg fn hf) (hnd g hg fn hf)

/-- **SSA construction refines** (docs/design/SSA.md, 3.3): for
well-formed units with distinct block parameters, the constructed units
refine the originals from every startup memory. -/
theorem correct (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) (m₀ : C.Mem) :
    Refines (Cfg.lts (gs.map ssa) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  correct_gen gs E good (allOk hok hnd) m₀

end VerifiedCC.Proof.Ssa
