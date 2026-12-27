/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Correct
import VerifiedCC.Bridge.Inv

/-!
# Fresh allocations of the constructed units

The memory bridge takes of its `Cfg` units that every `alloc` names
distinct slots with no live instance (`Bridge.FreshAllocs'`), in every
execution. Every execution of the constructed units is one of the
originals, step by step (`step_back`, which never needs the originals to
go wrong), in a related state (`reach`), and an `alloc` of the constructed
units is the original's, in an activation with the same slots
(`freshAllocs`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} {E : C.EnvSpec}

/-- **Every state the constructed units reach is related to one the
originals reach**, with the same trace. -/
theorem reach (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {t₀ t : State × List C.Event}
    {tr : List C.Event} (h : Star (Cfg.lts gs' E) t₀ tr t) :
    ∀ {i : Nat} {s₀ : State × List C.Event}, SR i t₀.1 s₀.1 → t₀.2 = s₀.2 →
      ∃ j s, SR j t.1 s.1 ∧ t.2 = s.2 ∧ Star (Cfg.lts gs E) s₀ tr s := by
  induction h with
  | refl => intro i s₀ hr hl; exact ⟨i, s₀, hr, hl, .refl _⟩
  | @step t₁ t₂ t₃ l tr ht _ ih =>
    intro i s₀ hr hl
    obtain ⟨ht, ht2⟩ := ht
    rw [hl] at ht
    rcases step_back hK hG hall hr ht with ⟨s', j, hs, hr'⟩ | ⟨-, rfl, hr'⟩
    · obtain ⟨j', s, h1, h2, h3⟩ := ih (s₀ := (s', s₀.2 ++ l.toList)) hr' (by rw [ht2, hl])
      exact ⟨j', s, h1, h2, .step ⟨hs, rfl⟩ h3⟩
    · obtain ⟨j', s, h1, h2, h3⟩ := ih (s₀ := s₀) hr' (by rw [ht2, hl]; simp)
      exact ⟨j', s, h1, h2, h3⟩

theorem rwBody_alloc {N : Nat} {σ : Env} {n : Nat} {is : List Inst} {ss : List SlotId} {rest : List Inst}
    (h : rwBody N σ n is = .alloc ss :: rest) : ∃ rest', is = .alloc ss :: rest' := by
  cases is with
  | nil => cases h
  | cons i is =>
    cases i with
    | op _ => cases h
    | alloc ss' => simp only [rwBody, rwInst, List.cons.injEq, Inst.alloc.injEq] at h; exact ⟨is, by rw [h.1]⟩
    | free _ | dynAlloc _ _ _ | alloca _ _ | callMem _ _ _ _ _ _ | endFull => cases h

/-- **Construction of some functions keeps the bridge's fresh
allocations.** -/
theorem freshAllocs_mix (hK : Mix En gs gs') (hall : AllOk En gs) {m₀ : C.Mem}
    (h : Bridge.FreshAllocs' gs E m₀) : Bridge.FreshAllocs' gs' E m₀ := by
  intro tr ss body term a stk m log hst
  obtain ⟨j, ⟨s, sl⟩, hr, hl, hs⟩ := reach hK good hall hst (s₀ := (.wait [] m₀, [])) (.wait .nil) rfl
  simp only at hr hl
  cases hr with
  | run hrr _ =>
    obtain ⟨l, b, done, hra⟩ := hrr
    obtain ⟨rest, rfl⟩ := rwBody_alloc hra.cbody.symm
    obtain ⟨hnd', hfr⟩ := h _ ss rest _ _ _ _ _ hs
    have hsl := hra.same.slots
    have hlv := hra.same.live
    refine ⟨hnd', fun x hx => ?_⟩
    simp only [Act.instances, hsl, hlv]
    exact hfr x hx
  | start hst _ => cases hst.cbody
  | runId _ => exact h _ ss body _ _ _ _ _ hs

/-- **Construction keeps the bridge's fresh allocations.** -/
theorem freshAllocs (hok : ∀ g ∈ gs, Cfg.Ok g)
    (hnd : ∀ g ∈ gs, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup) {m₀ : C.Mem}
    (h : Bridge.FreshAllocs' gs E m₀) : Bridge.FreshAllocs' (gs.map ssa) E m₀ :=
  freshAllocs_mix (mix_ssa gs) (allOk hok hnd) h
