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

/-! ### `free` -/

theorem SlotStep.freeSim {ta : TA} {fa : FAct} {ss : List SlotId} {body : List Inst} {term : Term}
    {fstk : List FFrame} {f : FMem} {s : Cfg.State} {l : Option Event} {t' : FState}
    (hwf : FL.WF gs) (hI : Inv gs E FL m₀ ta (.run fa (.free ss :: body) term fstk f) s)
    (hst : FStep gs FL (.run fa (.free ss :: body) term fstk f) l t') : StepGoal gs E FL m₀ s l t' := by
  obtain ⟨hreach, hrel, hgeo, hown, hfn, hcode, hmap⟩ := hI
  cases hst
  match s, hrel, hown, hfn, hcode, hreach with
  | .run body' term' a stk m, ⟨hb, ht, hMI, hsr, ha, hs, hfi⟩, hown, hfn, hcode, hreach =>
    subst hb; subst ht
    obtain ⟨hf, hn⟩ := hgeo
    have hstep : (Cfg.lts gs E).step (.run (.free ss :: body) term a stk m) none
        (.run body term { a with live := eraseEach a.live (a.instances ss) } stk (m.freeAll (a.instances ss))) :=
      Step.free
    refine .inr ⟨_, .inr (.inr ⟨ta, ?_⟩), SlotStep.plus_one hstep⟩
    have hinst : ∀ b ∈ a.instances ss, b ∈ a.live := by
      intro b hb; unfold Act.instances at hb
      simpa using (List.mem_filter.1 hb).2
    obtain ⟨hMI', hext⟩ := MemInv.freeAll' (a.instances ss) hMI (by
      intro b hb blk hblk b' c _
      obtain ⟨s, d, blk', -, -, hblk', hal, -, -⟩ := ha.live b (hinst b hb)
      rw [hblk] at hblk'; cases hblk'
      have hd := (hMI.aliveIff b blk hblk).1 hal
      unfold Mem.lifetimesOverlap; rw [hd]; trivial)
    have hsame : ∀ b, b ∉ a.instances ss → (m.freeAll (a.instances ss)).blocks b = m.blocks b :=
      fun b hb => freeAll_blocks_of_not_mem _ m hb
    have halive : AliveSame m (m.freeAll (a.instances ss)) := by
      intro b blk' hb hal
      obtain ⟨_, _, _, _, _, _, _, h6⟩ := freeAll_back _ m hb
      rw [← hsame b (h6 hal).2]; exact hb
    have hmemL := eraseEach_mem (a.instances ss) ha.liveNodup
    have ha' : ActRel FL ta (m.freeAll (a.instances ss)) { a with live := eraseEach a.live (a.instances ss) } fa :=
      { unit := ha.unit, fn := ha.fn, frame := ha.frame, temps := ha.temps.ext hext, slots := ha.slots.ext hext,
        live := fun b hb => by
          obtain ⟨h1, h2⟩ := (hmemL b).1 hb
          rw [hsame b h2]; exact ha.live b h1
        liveNodup := eraseEach_nodup _ ha.liveNodup }
    have hs' : StackRel FL ta (m.freeAll (a.instances ss)) stk fstk :=
      hs.preserve hext fun b hb => hsame b fun hi => live_disjoint ha hs hf hn (hinst b hi) hb
    have hown' : StackOwn FL ta (m.freeAll (a.instances ss))
        ((eraseEach a.live (a.instances ss)) ++ stkLive stk) := by
      intro b blk' y hb hal hy
      change (m.freeAll (a.instances ss)).blocks b = some blk' at hb
      obtain ⟨_, _, _, _, _, _, _, h6⟩ := freeAll_back _ m hb
      have hni := (h6 hal).2
      rw [hsame b hni] at hb
      rcases hown b blk' y hb hal hy with h | h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inr (List.mem_append_left _ ((hmemL b).2 ⟨h, hni⟩))
        · exact .inr (List.mem_append_right _ h)
    refine ⟨SlotStep.reach_step hreach hstep,
      ⟨rfl, rfl, hMI', hsr.ext hext, ha', hs',
        ⟨reserved_run hwf.stackLo.2 hf hn hown' ha' hs', hfi.readOnly.alive halive, hfi.covered.alive halive⟩⟩,
      ⟨hf, hn⟩, hown', ?_, ?_, hmap⟩
    · intro b blk' uo x hb hkd
      change (m.freeAll (a.instances ss)).blocks b = some blk' at hb
      by_cases hi : b ∈ a.instances ss
      · exfalso
        obtain ⟨blk, hb0, -, hkd', -⟩ := freeAll_back _ m hb
        obtain ⟨-, -, blk₁, -, -, hb₁, -, ho, -⟩ := ha.live b (hinst b hi)
        rw [hb0] at hb₁; cases hb₁
        unfold Block.isObject at ho; rw [← hkd', hkd] at ho; cases ho
      · rw [hsame b hi] at hb; exact hfn b blk' uo x hb hkd
    · obtain ⟨⟨hu, l', blk, hl, hsuf, hterm⟩, hstk⟩ := hcode
      exact ⟨⟨hu, l', blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩, hstk⟩

end VerifiedCC.Bridge
