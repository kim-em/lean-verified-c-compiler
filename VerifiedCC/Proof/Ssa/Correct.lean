/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Fwd
import VerifiedCC.Proof.Ssa.Construct
import VerifiedCC.Proof.Opt.BSim

/-!
# `Ssa.correct_gen`: construction refines, given consistent certificates

docs/design/SSA.md, section 3.3. For units whose functions are all
constructible (`AllOk`) and whose certificates are consistent (`Good`),
the constructed units refine the originals, by a backward simulation
(`bsim`): every step of the constructed units is a step of the originals
with the same label (`step_back`), except an added entry's jump, which
decreases the index; and the constructed units step wherever the
originals do (`step_fwd`), or are at an added entry's jump, which always
steps. `Ssa.correct`, below, discharges both (consistency from
`Proof/Ssa/Construct.lean`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

section
variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} (E : C.EnvSpec)

/-- The simulation of the original units by the output units, which
construct the functions where `En` says (`Mix`). It matches every
failure and takes no escape (`Opt.MxBSim`): the output fails only where
the input does. -/
def bsim (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) : Opt.MxBSim (Cfg.lts gs' E) (Cfg.lts gs E) where
  R i t s := SR i t.1 s.1 ∧ t.2 = s.2
  final := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hf
    refine ⟨(s, sl), Star.refl _, ?_⟩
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
    | wrong => exact ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  envBad := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | envWrong => exact ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  trap := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, _⟩ hu
    cases hr with
    | trapped => exact ⟨_, Star.refl _, trivial⟩
    | _ => exact hu.elim
  progress := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ ⟨hr, rfl⟩ hnf hnu hne
    cases hr with
    | start hst _ =>
      obtain ⟨t₁, ht⟩ := hst.progress (gs' := gs') (E := E) (log := tl)
      exact .inr (.inr (.inr ⟨none, (t₁, tl ++ []), ht, rfl⟩))
    | @run a' body' term' stk' a body term stk m hrr hstk =>
      by_cases hex : ∃ l s₁, Step instrSem gs E tl (.run body term a stk m) l s₁
      · obtain ⟨l, s₁, hs⟩ := hex
        obtain ⟨t₁, ht⟩ := step_fwd hK hG hall (.run hrr hstk) hs
        exact .inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩))
      · exact .inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h,
          fun l s' h => hex ⟨l, s'.1, h.1⟩⟩
    | @runId body term a stk' stk m hstk =>
      by_cases hex : ∃ l s₁, Step instrSem gs E tl (.run body term a stk m) l s₁
      · obtain ⟨l, s₁, hs⟩ := hex
        obtain ⟨t₁, ht⟩ := step_fwd hK hG hall (.runId hstk) hs
        exact .inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩))
      · exact .inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h,
          fun l s' h => hex ⟨l, s'.1, h.1⟩⟩
    | @wait stk' stk m hstk =>
      cases hstk with
      | nil => exact (hnf trivial).elim
      | @cons f' f s' s hf hs' =>
        by_cases hex : ∃ l s₁, Step instrSem gs E tl (.wait (f :: s) m) l s₁
        · obtain ⟨l, s₁, hs⟩ := hex
          obtain ⟨t₁, ht⟩ := step_fwd hK hG hall (.wait (.cons hf hs')) hs
          exact .inr (.inr (.inr ⟨l, (t₁, tl ++ l.toList), ht, rfl⟩))
        · exact .inl ⟨_, Star.refl _, fun h => h, fun h => h, fun h => h, fun h => h, fun h => h,
            fun l s' h => hex ⟨l, s'.1, h.1⟩⟩
    | wrong => exact (hnu trivial).elim
    | envWrong => exact (hne trivial).elim
    | halted => exact (hnf trivial).elim
    | trapped => exact .inr (.inr (.inl trivial))
    | refused => exact .inr (.inl trivial)
  step := by
    rintro _ ⟨t, tl⟩ ⟨s, sl⟩ l ⟨t', tl'⟩ ⟨hr, rfl⟩ ⟨ht, ht2⟩
    rcases step_back hK hG hall hr ht with ⟨s', j, hs, hr'⟩ | ⟨rfl, rfl, hr'⟩
    · refine ⟨j, (s', tl ++ l.toList), ⟨hr', ht2⟩, .inl ?_⟩
      simpa using Plus.step (L := Cfg.lts gs E) (s' := (s', tl ++ l.toList)) ⟨hs, rfl⟩ (Star.refl _)
    · exact ⟨0, (s, tl), ⟨hr', by simpa using ht2⟩, .inr ⟨Star.refl _, by omega⟩⟩

/-- **Construction of some functions refines with no escape**, for every
marking of model-only failures, given that the functions constructed are
constructible with consistent certificates: the form a pass's contract
asks (`Opt.Pass.Correct.correct`). -/
theorem correct_mixOpt (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) (m₀ : C.Mem)
    (MO : State × List C.Event → Prop) :
    Opt.Refines MO (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  (bsim E hK hG hall).refines_all (i := 0) ⟨.wait .nil, rfl⟩ MO

/-- **Construction of some functions refines**, given that those are
constructible with consistent certificates. -/
theorem correct_mix (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) (m₀ : C.Mem) :
    Refines (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  (bsim E hK hG hall).refines (i := 0) ⟨.wait .nil, rfl⟩

end

/-- **Construction refines**, given constructible functions with
consistent certificates. -/
theorem correct_gen (gs : List Cfg.Unit) (E : C.EnvSpec) (hG : Good)
    (hall : ∀ u sym fn, funcIn gs u sym = some fn → ok fn = true) (m₀ : C.Mem) :
    Refines (Cfg.lts (gs.map ssa) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  correct_mix E (mix_ssa gs) hG (fun u sym fn h _ => hall u sym fn h) m₀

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
theorem allOk {En : Nat → Func → Bool} {gs : List Cfg.Unit} (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) : AllOk En gs := by
  intro u sym fn h _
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
theorem correct (gs : List Cfg.Unit) (E : C.EnvSpec) (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) (m₀ : C.Mem) :
    Refines (Cfg.lts (gs.map ssa) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, []) :=
  correct_gen gs E good (fun u sym fn h => allOk (En := fun _ _ => true) hok hnd u sym fn h rfl) m₀

end VerifiedCC.Proof.Ssa
