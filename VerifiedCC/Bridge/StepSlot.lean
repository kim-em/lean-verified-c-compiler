/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.SlotLemmas

/-!
# The memory bridge: instructions, `alloc` and `free`

The cases `OpSim` and `SlotSim` of the step obligation
(`Bridge/StepCases.lean`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

theorem SlotStep.plus_one {s s' : Cfg.State} {l : Option Event} (h : (Cfg.lts gs E).step s l s') :
    Plus (Cfg.lts gs E) s l.toList s' := by
  simpa using Plus.step h (Star.refl s')

theorem SlotStep.reach_step {s s' : Cfg.State} {l : Option Event}
    (h : ∃ tr, Star (Cfg.lts gs E) (.wait [] m₀) tr s) (hs : (Cfg.lts gs E).step s l s') :
    ∃ tr, Star (Cfg.lts gs E) (.wait [] m₀) tr s' := by
  obtain ⟨tr, h⟩ := h
  exact ⟨_, h.trans (Star.single hs)⟩

/-- **Instructions other than calls.** -/
theorem opSim : OpSim gs E FL m₀ := by
  intro ta fa i body term fstk f s l t' hi hI hst
  obtain ⟨hreach, hrel, hgeo, hown, hfn, hcode, hmap⟩ := hI
  match s, hrel, hown, hfn, hcode, hreach with
  | .run body' term' a stk m, ⟨hb, ht, hMI, hsr, ha, hs, hfi⟩, hown, hfn, hcode, hreach =>
    subst hb; subst ht
    have hsym := ha.addrSym hsr
    have hslot : AddrRel ta m (a.ctx gs).slot fa.slotAddr := ha.slots
    have hρ : TempsRel ta m a.temps fa.temps := ha.temps
    have bad : (¬ ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m') →
        SilentBad (Cfg.lts gs E) (.run (.op i :: body) term a stk m) :=
      fun hex => ⟨.wrong, Star.single (l := none) (Step.opUB (R := instrSem) hi hex), Or.inl trivial⟩
    cases hst with
    | instr hf =>
      rename_i temps f'
      by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
      · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
        obtain ⟨ρ', m', temps₂, f₂, heq, hs', hI', hext, hk, hρ'⟩ :=
          instr_sim hMI hsym hslot hρ hfi.reserved hfi.readOnly hs₁
        rw [hf] at heq; cases heq
        have h0 := ha.keeps hext hk
        have hstep : (Cfg.lts gs E).step (.run (.op i :: body) term a stk m) none
            (.run body term { a with temps := ρ' } stk m') := Step.op (R := instrSem) hi hs'
        refine .inr ⟨_, .inr (.inr ⟨ta, ?_⟩), SlotStep.plus_one hstep⟩
        refine ⟨SlotStep.reach_step hreach hstep,
          ⟨rfl, rfl, hI', hsr.ext hext, ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup⟩,
            hs.keeps hext hk, hfi.keeps hk⟩, ⟨⟨hgeo.1.1, hgeo.1.2, hgeo.1.3, hgeo.1.4⟩, hgeo.2⟩, hown.keeps hk, hfn.keeps hk, ?_, ?_⟩
        · obtain ⟨⟨hu, l', blk, hl, hsuf, hterm⟩, hstk⟩ := hcode
          exact ⟨⟨hu, l', blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩, hstk⟩
        · exact hmap.instr hf
      · exact .inl (bad hex)
    | instrWrong _ hf =>
      by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
      · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
        obtain ⟨_, _, _, _, heq, _⟩ := instr_sim hMI hsym hslot hρ hfi.reserved hfi.readOnly hs₁
        rw [hf] at heq; cases heq
      · exact .inl (bad hex)
    | call => simp [isCall] at hi
    | callWrong => simp [isCall] at hi

end VerifiedCC.Bridge
