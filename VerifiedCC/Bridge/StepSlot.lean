/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.SlotLemmas
import VerifiedCC.Bridge.TermLemmas
import VerifiedCC.Bridge.FrameVol

/-!
# The memory bridge: instructions, `alloc` and `free`

The cases `OpSim` and `SlotSim` of the step obligation
(`Bridge/StepCases.lean`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

variable {gs : List Cfg.Unit} {E : EnvSpec} {FL : FlatLayout} {m₀ : Mem}

/-- A live current instance of a slot lies in the stack, writable in the
flat machine (`ActRel.slotLive`, `ActRel.live_bounds`): what an `init`
(`InstrStep.init`) needs. -/
theorem ActRel.slot_writable {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat}
    (ha : ActRel FL ta m a fa) (hf : Fits FL fa hi) (hhi : hi ≤ FL.top) (H : Heap) :
    ∀ s b blk x, (a.ctx gs).slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → (!writableB gs FL H (x + i)) = false := by
  intro s b blk x hs hb hal hta i hi
  obtain ⟨blk₀, hb₀, hl⟩ := ha.slotLive s b hs
  rw [hb] at hb₀; cases hb₀
  obtain ⟨-, d, o, blk', -, -, -, -, -, hy, h1, h2, hb', -, -, hsz⟩ := ha.slotAt (hl hal) (ha.slot_notVa hs)
  have hx : x = fa.base - o := by rw [hta] at hy; exact Option.some.inj hy
  rw [hb] at hb'; cases hb'
  have := hf.sp_lo; have := hf.caller; have := hf.hi; have := hf.sp_eq; have := hf.lo
  have : fa.base ≤ fa.callerSp := hf.caller
  have hxs : x + blk.size ≤ fa.base := by rw [hsz, hx]; omega
  simp only [writableB_stack (gs := gs) (H := H) (by omega : FL.stackLo ≤ x + i) (by omega : x + i < FL.top),
    Bool.not_true]

/-- No byte of an activation's slot is volatile in the layout
(`FlatLayout.WF.volB_stack`: a slot is in the stack). -/
theorem ActRel.slot_notVol {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} {hi : Nat} (hwf : FL.WF gs)
    (ha : ActRel FL ta m a fa) (hf : Fits FL fa hi) (hhi : hi ≤ FL.top) :
    ∀ s b blk x, (a.ctx gs).slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → FL.volB (x + i) = false := by
  intro s b blk x hs hb hal hta i hi
  obtain ⟨blk₀, hb₀, hl⟩ := ha.slotLive s b hs
  rw [hb] at hb₀; cases hb₀
  obtain ⟨-, d, o, blk', -, -, -, -, -, hy, h1, h2, hb', -, -, hsz⟩ := ha.slotAt (hl hal) (ha.slot_notVa hs)
  have hx : x = fa.base - o := by rw [hta] at hy; exact Option.some.inj hy
  rw [hb] at hb'; cases hb'
  have := hf.sp_lo; have := hf.caller; have := hf.hi; have := hf.sp_eq; have := hf.lo
  have : fa.base ≤ fa.callerSp := hf.caller
  have hxs : x + blk.size ≤ fa.base := by rw [hsz, hx]; omega
  exact hwf.volB_stack (by omega) (by omega)

/-- **Instructions other than calls.** -/
theorem opSim (hwf : FL.WF gs) (hok : ProgOk gs) : OpSim gs E FL m₀ := by
  intro ta fa i body term fstk f s log l t' hi hI hst
  obtain ⟨hreach, hrel, hgeo, hown, hfn, hcode, hmap, hheap, hcalls, hroom, hva⟩ := hI
  match s, hrel, hown, hfn, hcode, hreach, hheap with
  | .run body' term' a stk m, ⟨hb, ht, hMI, hsr, ha, hs, hfi⟩, hown, hfn, hcode, hreach, hheap =>
    subst hb; subst ht
    have hsym := ha.addrSym hsr
    have hslot : AddrRel ta m (a.ctx gs).slot fa.slotAddr := ha.slots
    have hρ : TempsRel ta m a.temps fa.temps := ha.temps
    -- An atomic access is judged by its hit (docs/design/ATOMICS.md,
    -- A5-1c-iii): the source's (`AtomVolInstrStep`) and the flat machine's
    -- (`FAct.atomHit`) agree (`instr_atomHit`, `atomVol_atomHit`).
    have bad : isVol i = false → (¬ ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m') →
        (¬ ∃ ev ρ' m', AtomVolEv i ev ∧ instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m') →
        SilentBad (Cfg.lts gs E) (.run (.op i :: body) term a stk m, log) :=
      fun hv hex hna => ⟨_, Star.single (l := none) (cstep (Step.opUB (R := instrSem) hi hv hex hna)), Or.inl trivial⟩
    -- The volatile bytes the flat machine judges the access by, the
    -- static ones and the live frames' (`Cfg.volAllB`), in both
    -- directions (`Bridge/FrameVol.lean`).
    have hVA : VolAt ta m (volAllB FL fa fstk) := run_volAt hok hown hfi.vol ha hs hgeo.1 hgeo.2 hroom hva hcode
    have hCV : VolCover ta m (volAllB FL fa fstk) := run_volCover hown hfi.cover ha hs
    have hit : ∀ {ev ρ' m'}, instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m' → fa.atomHit FL fstk i = true :=
      fun h => atomVol_atomHit hMI hsym hslot hρ hCV h
    -- A `va_arg` with no step at some placement (`vaArg_sim`).
    have placed : ∀ {M}, i.isVaArg = true → C.Mem.RevealMore m M →
        (¬ ∃ ρ' m', InstrStep (a.ctx gs) a.temps i M ρ' m') →
        SilentBad (Cfg.lts gs E) (.run (.op i :: body) term a stk m, log) :=
      fun hva hrm hno => ⟨_, Star.single (l := none) (cstep (Step.vaArgPlacedUB (R := instrSem) hva hrm hno)),
        Or.inl trivial⟩
    cases hst with
    | instr hf =>
      rename_i temps f'
      have hv := FAct.instr_isVol hf
      by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
      · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
        rcases instr_sim_rsv hMI hsym hslot hρ hfi.reserved hfi.vol hVA (show HeapInv gs FL ta m fa.heap from hheap).writable
            (ha.slot_writable hgeo.1 (stkSp_le_top hgeo.2) _)
            (ha.slot_notVol hwf hgeo.1 (stkSp_le_top hgeo.2)) ha.vaTgts hwf.prof.flt hs₁ with
          ⟨ρ', m', temps₂, f₂, heq, hs', hI', hext, hk, hρ'⟩ | ⟨hva, M, hrm, hno⟩
        rotate_left
        · exact .inl (placed hva hrm hno)
        rw [hf] at heq; cases heq
        have h0 := ha.keeps hext hk
        have hstep : Step instrSem gs E log (.run (.op i :: body) term a stk m) none
            (.run body term { a with temps := ρ' } stk m') := Step.op (R := instrSem) hi hv hs'
        refine .inr ⟨_, .inr (.inr ⟨ta, ?_⟩), plus1 hstep⟩
        refine ⟨reach_step hreach hstep,
          ⟨rfl, rfl, hI', hsr.ext hext, ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup, h0.slotLive, h0.va, h0.slotTy, h0.vaTy, h0.tmps⟩,
            hs.keeps hext hk, hfi.keeps hk⟩, ⟨⟨hgeo.1.1, hgeo.1.2, hgeo.1.3, hgeo.1.4, hgeo.1.5⟩, hgeo.2⟩, hown.keeps hk, hfn.keeps hk, ?_, ?_, hheap.keeps hk,
          by show activeCalls _ = _; simp only [Option.toList, List.append_nil]; exact hcalls, hroom,
          ⟨VaOutAt.ext hext hva.1, VaOutStk.ext hext hva.2⟩⟩
        · obtain ⟨⟨hu, l', blk, hl, hsuf, hterm⟩, hstk⟩ := hcode
          exact ⟨⟨hu, l', blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩, hstk⟩
        · exact hmap.instr hf
      · by_cases hav : ∃ ev ρ' m', AtomVolEv i ev ∧ instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m'
        · obtain ⟨_, _, _, -, h⟩ := hav
          have := FAct.instr_none_of_atomHit (stk := fstk) (W := fun x => !writableB gs FL fa.heap x) (m := f) (hit h)
          rw [hf] at this; cases this
        · exact .inl (bad hv hex hav)
    | instrWrong _ hv hh hf =>
      by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
      · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
        rcases instr_sim_rsv hMI hsym hslot hρ hfi.reserved hfi.vol hVA (show HeapInv gs FL ta m fa.heap from hheap).writable
            (ha.slot_writable hgeo.1 (stkSp_le_top hgeo.2) _)
            (ha.slot_notVol hwf hgeo.1 (stkSp_le_top hgeo.2)) ha.vaTgts hwf.prof.flt hs₁ with
          ⟨_, _, _, _, heq, _⟩ | ⟨hva, M, hrm, hno⟩
        · rw [hf] at heq; cases heq
        · exact .inl (placed hva hrm hno)
      · by_cases hav : ∃ ev ρ' m', AtomVolEv i ev ∧ instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m'
        · obtain ⟨_, _, _, -, h⟩ := hav
          rw [hit h] at hh; cases hh
        · exact .inl (bad hv hex hav)
    | atomVol hh hf =>
      rename_i ev temps f'
      have hv : isVol i = false := by
        cases i <;> simp [FAct.atomHit] at hh <;> rfl
      by_cases hav : ∃ ev ρ' m', AtomVolEv i ev ∧ instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m'
      · obtain ⟨ev₁, ρ₁, m₁, -, hs₁⟩ := hav
        obtain ⟨ev', ρ', m', temps₂, f₂, heq, hs', hI', hext, hk, hρ'⟩ :=
          avol_instr_sim hMI hsym hslot hρ hfi.reserved (show HeapInv gs FL ta m fa.heap from hheap).writable hs₁
        rw [hf] at heq; cases heq
        have h0 := ha.keeps hext hk
        have hstep : Step instrSem gs E log (.run (.op i :: body) term a stk m) (some ev)
            (.run body term { a with temps := ρ' } (recordEv stk ev) m') :=
          Step.atomVol (R := instrSem) hs'.isAtomic hs'.atomVolEv hs'
        refine .inr ⟨_, .inr (.inr ⟨ta, ?_⟩), plus1 hstep⟩
        refine ⟨reach_step hreach hstep,
          ⟨rfl, rfl, hI', hsr.ext hext, ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup, h0.slotLive, h0.va, h0.slotTy, h0.vaTy, h0.tmps⟩,
            TermStep.StackRel.recordEv (hs.keeps hext hk) _, hfi.keeps hk⟩, ⟨⟨hgeo.1.1, hgeo.1.2, hgeo.1.3, hgeo.1.4, hgeo.1.5⟩, hgeo.2⟩, (by have h := hown.keeps hk; simp only [liveOf, memOf, TermStep.stkLive_recordEv]; exact h), hfn.keeps hk, ?_, ?_,
          hheap.keeps hk, by show activeCalls _ = _; simp only [Option.toList]; rw [activeCalls_snoc, hs'.next_eq]; exact hcalls,
          hroom, ⟨VaOutAt.ext hext hva.1, VaOutStk.recordEv _ (VaOutStk.ext hext hva.2)⟩⟩
        · obtain ⟨⟨hu, l', blk, hl, hsuf, hterm⟩, hstk⟩ := hcode
          exact ⟨⟨hu, l', blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩, TermStep.StkCode.recordEv hstk _⟩
        · exact hmap.avinstr hf
      · by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
        · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
          rw [instr_atomHit hMI hsym hslot hρ hVA hs₁] at hh; cases hh
        · exact .inl (bad hv hex hav)
    | atomVolWrong hh hf =>
      have hv : isVol i = false := by
        cases i <;> simp [FAct.atomHit] at hh <;> rfl
      by_cases hav : ∃ ev ρ' m', AtomVolEv i ev ∧ instrSem.avexec (a.ctx gs) a.temps m i ev ρ' m'
      · obtain ⟨ev₁, ρ₁, m₁, -, hs₁⟩ := hav
        obtain ⟨_, _, _, _, _, heq, _⟩ :=
          avol_instr_sim hMI hsym hslot hρ hfi.reserved (show HeapInv gs FL ta m fa.heap from hheap).writable hs₁
        rw [hf] at heq; cases heq
      · by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
        · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
          rw [instr_atomHit hMI hsym hslot hρ hVA hs₁] at hh; cases hh
        · exact .inl (bad hv hex hav)
    | call => simp [isCall] at hi
    | callWrong => simp [isCall] at hi
    | dynFault h => simp [FAct.dynSize] at h
    | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h
    | vol hv hf =>
      rename_i ev temps f'
      by_cases hex : ∃ ev ρ' m', VolInstrStep (a.ctx gs) a.temps i m ev ρ' m'
      · obtain ⟨ev₁, ρ₁, m₁, hs₁⟩ := hex
        obtain ⟨ev', ρ', m', temps₂, f₂, heq, hs', hI', hext, hk, hρ'⟩ :=
          vol_instr_sim hMI hsym hslot hρ hfi.reserved (show HeapInv gs FL ta m fa.heap from hheap).writable hs₁
        rw [hf] at heq; cases heq
        have h0 := ha.keeps hext hk
        have hstep : Step instrSem gs E log (.run (.op i :: body) term a stk m) (some ev)
            (.run body term { a with temps := ρ' } (recordEv stk ev) m') := Step.vol (R := instrSem) hv hs'.volEv hs'
        refine .inr ⟨_, .inr (.inr ⟨ta, ?_⟩), plus1 hstep⟩
        refine ⟨reach_step hreach hstep,
          ⟨rfl, rfl, hI', hsr.ext hext, ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup, h0.slotLive, h0.va, h0.slotTy, h0.vaTy, h0.tmps⟩,
            TermStep.StackRel.recordEv (hs.keeps hext hk) _, hfi.keeps hk⟩, ⟨⟨hgeo.1.1, hgeo.1.2, hgeo.1.3, hgeo.1.4, hgeo.1.5⟩, hgeo.2⟩, (by have h := hown.keeps hk; simp only [liveOf, memOf, TermStep.stkLive_recordEv]; exact h), hfn.keeps hk, ?_, ?_,
          hheap.keeps hk, by show activeCalls _ = _; simp only [Option.toList]; rw [activeCalls_snoc, hs'.next_eq]; exact hcalls,
          hroom, ⟨VaOutAt.ext hext hva.1, VaOutStk.recordEv _ (VaOutStk.ext hext hva.2)⟩⟩
        · obtain ⟨⟨hu, l', blk, hl, hsuf, hterm⟩, hstk⟩ := hcode
          exact ⟨⟨hu, l', blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩, TermStep.StkCode.recordEv hstk _⟩
        · exact hmap.vinstr hf
      · exact .inl ⟨_, Star.single (l := none) (cstep (Step.volUB (R := instrSem) hv fun ⟨e, ρ₂, m₂, _, h⟩ => hex ⟨e, ρ₂, m₂, h⟩)), Or.inl trivial⟩
    | volWrong hv hf =>
      by_cases hex : ∃ ev ρ' m', VolInstrStep (a.ctx gs) a.temps i m ev ρ' m'
      · obtain ⟨ev₁, ρ₁, m₁, hs₁⟩ := hex
        obtain ⟨_, _, _, _, _, heq, _⟩ :=
          vol_instr_sim hMI hsym hslot hρ hfi.reserved (show HeapInv gs FL ta m fa.heap from hheap).writable hs₁
        rw [hf] at heq; cases heq
      · exact .inl ⟨_, Star.single (l := none) (cstep (Step.volUB (R := instrSem) hv fun ⟨e, ρ₂, m₂, _, h⟩ => hex ⟨e, ρ₂, m₂, h⟩)), Or.inl trivial⟩

/-! ### `free` -/

theorem SlotStep.freeSim {ta : TA} {fa : FAct} {ss : List SlotId} {body : List Inst} {term : Term}
    {fstk : List FFrame} {f : FMem} {s : Cfg.State} {log : List Event} {l : Option Event} {t' : FState}
    (hwf : FL.WF gs) (hI : Inv gs E FL m₀ ta (.run fa (.free ss :: body) term fstk f) s log)
    (hst : FStep gs FL (.run fa (.free ss :: body) term fstk f) l t') : StepGoal gs E FL m₀ s log l t' := by
  obtain ⟨hreach, hrel, hgeo, hown, hfn, hcode, hmap, hheap, hcalls, hroom, hva⟩ := hI
  cases hst
  case dynFault => exact absurd ‹FAct.dynSize FL _ _ = some (some _)› (by simp [FAct.dynSize])
  case dynWrong => exact absurd ‹FAct.dynSize FL _ _ = some none ∨ _› (by simp [FAct.dynSize])
  case freeDyn =>
    -- A static activation has no dynamic segment to pop.
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 (hgeo.1.dyn_nil ▸ ‹fa.dyn = _ ++ _›).symm
    simp at ‹List.getLast? _ = some _›
  match s, hrel, hown, hfn, hcode, hreach, hheap with
  | .run body' term' a stk m, ⟨hb, ht, hMI, hsr, ha, hs, hfi⟩, hown, hfn, hcode, hreach, hheap =>
    subst hb; subst ht
    obtain ⟨hf, hn⟩ := hgeo
    have hstep : Step instrSem gs E log (.run (.free ss :: body) term a stk m) none
        (.run body term { a with live := eraseEach a.live (a.instances ss) } stk (m.freeAll (a.instances ss))) :=
      Step.free
    refine .inr ⟨_, .inr (.inr ⟨ta, ?_⟩), plus1 hstep⟩
    have hinst : ∀ b ∈ a.instances ss, b ∈ a.live := by
      intro b hb; unfold Act.instances at hb
      simpa using (List.mem_filter.1 hb).2
    obtain ⟨hMI', hext⟩ := MemInv.freeAll' (a.instances ss) hMI (by
      intro b hb blk hblk b' c _
      obtain ⟨blk', hblk', hal, -⟩ := ha.live_obj (hinst b hb)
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
        liveNodup := eraseEach_nodup _ ha.liveNodup
        slotLive := fun s b hsb => by
          obtain ⟨blk, hb, hl⟩ := ha.slotLive s b hsb
          obtain ⟨blk', hb', r⟩ := NoRevive.freeAll m (a.instances ss) b blk hb
          refine ⟨blk', hb', fun hal => ?_⟩
          obtain ⟨_, _, _, _, _, _, _, h6⟩ := freeAll_back _ m hb'
          exact (hmemL b).2 ⟨hl (r hal), (h6 hal).2⟩
        va := fun vf hvf => by
          have hR : vf.reg ∉ a.instances ss := fun h => instances_notVa ha h ⟨vf, hvf, .inl rfl⟩
          have hO : vf.ovf ∉ a.instances ss := fun h => instances_notVa ha h ⟨vf, hvf, .inr rfl⟩
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRl, hOl, hsR, hsO⟩ := ha.va vf hvf
          exact VaAt.transfer (ha.va vf hvf) (hsame _ hR) (hsame _ hO) rfl rfl ((hmemL _).2 ⟨hRl, hR⟩)
            ((hmemL _).2 ⟨hOl, hO⟩) hsR hsO
        slotTy := fun b hb s d blk hsb hd hblk => by
          obtain ⟨h1, h2⟩ := (hmemL b).1 hb
          rw [hsame b h2] at hblk; exact ha.slotTy b h1 s d blk hsb hd hblk
        vaTy := fun vf hvf b hb hb' blk hblk => by
          obtain ⟨h1, h2⟩ := (hmemL b).1 hb
          rw [hsame b h2] at hblk; exact ha.vaTy vf hvf b h1 hb' blk hblk
        tmps := ha.tmps }
    have hs' : StackRel FL ta (m.freeAll (a.instances ss)) stk fstk :=
      hs.preserve hext (NoRevive.freeAll _ _) fun b hb => hsame b fun hi => live_disjoint ha hs hf hn hMI.pos (hinst b hi) (instances_notVa ha hi) hb
    have hown' : StackOwn FL ta (m.freeAll (a.instances ss))
        ((eraseEach a.live (a.instances ss)) ++ stkLive stk) (callsOf FL none fa.base fstk) := by
      intro b blk' y hb hal hy
      change (m.freeAll (a.instances ss)).blocks b = some blk' at hb
      obtain ⟨_, _, _, _, _, _, _, h6⟩ := freeAll_back _ m hb
      have hni := (h6 hal).2
      rw [hsame b hni] at hb
      rcases hown b blk' y hb hal hy with h | h | h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inr (.inl (List.mem_append_left _ ((hmemL b).2 ⟨h, hni⟩)))
        · exact .inr (.inl (List.mem_append_right _ h))
      · exact .inr (.inr h)
    have hC := accReserved_heap (show HeapInv gs FL ta m fa.heap from hheap) hf hn hroom
    refine ⟨reach_step hreach hstep,
      ⟨rfl, rfl, hMI', hsr.ext hext, ha', hs',
        ⟨reserved_run hwf.stackLo.2 hf hn hown' ha' hs' ⟨VaOutAt.ext hext hva.1, VaOutStk.ext hext hva.2⟩
          (fun b blk' y hb hal how hy => by
            change (m.freeAll (a.instances ss)).blocks b = some blk' at hb
            obtain ⟨_, _, _, _, _, _, _, h6⟩ := freeAll_back _ m hb
            rw [hsame b (h6 hal).2] at hb
            exact hC b blk' y hb hal how hy),
          hfi.readOnly.alive halive, hfi.covered.alive halive,
          VolAt.alive hfi.vol halive, VolCoverStk.alive hfi.cover halive⟩⟩,
      ⟨hf, hn⟩, hown', ?_, ?_, hmap,
      hheap.step fun b blk' hb hal => .inl ⟨blk', halive b blk' hb hal, hal, rfl, rfl, rfl, rfl, rfl, id⟩,
      by show activeCalls _ = _; simp only [Option.toList, List.append_nil]; exact hcalls, hroom,
      ⟨VaOutAt.ext hext hva.1, VaOutStk.ext hext hva.2⟩⟩
    · intro b blk' uo x hb hkd
      change (m.freeAll (a.instances ss)).blocks b = some blk' at hb
      by_cases hi : b ∈ a.instances ss
      · exfalso
        obtain ⟨blk, hb0, -, hkd', -⟩ := freeAll_back _ m hb
        obtain ⟨blk₁, hb₁, -, ho⟩ := ha.live_obj (hinst b hi)
        rw [hb0] at hb₁; cases hb₁
        unfold Block.isObject at ho; rw [← hkd', hkd] at ho; cases ho
      · rw [hsame b hi] at hb; exact hfn b blk' uo x hb hkd
    · obtain ⟨⟨hu, l', blk, hl, hsuf, hterm⟩, hstk⟩ := hcode
      exact ⟨⟨hu, l', blk, hl, (List.suffix_cons _ _).trans hsuf, hterm⟩, hstk⟩

/-! ### `alloc` -/

theorem SlotStep.allocSim {ta : TA} {fa : FAct} {ss : List SlotId} {body : List Inst} {term : Term}
    {fstk : List FFrame} {f : FMem} {s : Cfg.State} {log : List Event} {l : Option Event} {t' : FState}
    (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ Mem.addrBound) (hok : ProgOk gs) (hfresh : FreshAllocs' gs E m₀)
    (hI : Inv gs E FL m₀ ta (.run fa (.alloc ss :: body) term fstk f) s log)
    (hst : FStep gs FL (.run fa (.alloc ss :: body) term fstk f) l t') : StepGoal gs E FL m₀ s log l t' := by
  obtain ⟨hreach, hrel, hgeo, hown, hfn, hcode, hmap, hheap, hcalls, hroom, hva⟩ := hI
  cases hst
  case dynFault => exact absurd ‹FAct.dynSize FL _ _ = some (some _)› (by simp [FAct.dynSize])
  case dynWrong => exact absurd ‹FAct.dynSize FL _ _ = some none ∨ _› (by simp [FAct.dynSize])
  match s, hrel, hown, hfn, hcode, hreach, hheap with
  | .run body' term' a stk m, ⟨hb, ht, hMI, hsr, ha, hs, hfi⟩, hown, hfn, hcode, hreach, hheap =>
    subst hb; subst ht
    obtain ⟨hf, hn⟩ := hgeo
    obtain ⟨hcd, hstk⟩ := hcode
    have hdecl := hcd.slotDecl hok
    by_cases hex : ∃ σ m' bs, Cfg.AllocSlots a.fn a.unit a.slots m ss σ m' bs
    rotate_left
    · refine .inl ⟨_, Star.single (l := none) (cstep (Step.allocUB (fun sl hsl => ?_) hex)), Or.inl trivial⟩
      obtain ⟨d, hd⟩ := hdecl sl hsl; rw [hd]; rfl
    obtain ⟨σ', m', bs, hAS⟩ := hex
    have hstep : Step instrSem gs E log (.run (.alloc ss :: body) term a stk m) none
        (.run body term { a with slots := σ', live := bs ++ a.live } stk m') := Step.alloc hAS
    obtain ⟨hnd, hfr⟩ := hfresh _ ss body term a stk m log hreach.choose_spec
    have hWF := ha.frame.2
    have htop := hwf.top; have hlo := hwf.stackLo; have := hwf.stackLo16
    have htopC := Nat.le_trans hwf.top.2.2 hab
    have hsp := stkSp_le_top hn
    have h1 := hf.caller; have h2 := hf.hi; have h3 := hf.lo; have := hf.sp_eq; have h4 := hf.base16
    -- The bounds of a slot of the running function.
    have hbd : ∀ sl d o, a.fn.slotDecl sl = some d → fa.fl.slotOff sl = some o →
        d ∈ a.fn.slots ∧ d.id = sl ∧ d.size + FL.prof.retSlot ≤ o ∧ o ≤ fa.fl.size ∧ 0 < d.align ∧ 16 % d.align = 0 ∧
          o % d.align = 0 := by
      intro sl d o hd ho
      obtain ⟨hdm, hid⟩ := slotDecl_mem hd
      obtain ⟨o', ho', g1, g2, g3, g4, g5⟩ := hWF.slotRet d hdm
      rw [hid, ho] at ho'; cases ho'
      exact ⟨hdm, hid, g1, g2, g3, g4, g5⟩
    have hoff : ∀ sl d, a.fn.slotDecl sl = some d → ∃ o, fa.fl.slotOff sl = some o := by
      intro sl d hd
      obtain ⟨hdm, hid⟩ := slotDecl_mem hd
      obtain ⟨o, ho, -⟩ := hWF.slotRet d hdm
      exact ⟨o, hid ▸ ho⟩
    -- A live instance is not at another slot's place.
    have hpl : ∀ sl ∈ ss, ∃ d o, SlotPlace a.fn fa.fl fa.base f sl d o ∧
        Clear ta m (fa.base - o) (fa.base - o + d.size) := by
      intro sl hsl
      obtain ⟨d, hd⟩ := hdecl sl hsl
      obtain ⟨o, ho⟩ := hoff sl d hd
      obtain ⟨hdm, hid, g1, g2, g3, g4, g5⟩ := hbd sl d o hd ho
      have hpos := hok.slotPos _ _ hcd.1 d hdm
      refine ⟨d, o, ⟨hd, ho, hpos, ?_, by omega, by omega, fun i hi => hmap _ (by omega) (by omega)⟩, ?_⟩
      · have hb : d.align ∣ fa.base :=
          Nat.dvd_trans (Nat.dvd_of_mod_eq_zero g4) (Nat.dvd_of_mod_eq_zero h4)
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hb (Nat.dvd_of_mod_eq_zero g5))
      · intro b blk y hb hal hy
        rcases hown b blk y hb hal hy with hout | hl | ⟨-, -, hpos, hnh⟩
        · unfold OutStack at hout; omega
        rotate_left
        · refine Classical.byContradiction fun hc => ?_
          have hxy : y ≤ max (fa.base - o) y := Nat.le_max_right _ _
          obtain ⟨c, hcm, hh⟩ := run_frame_held hf hn (x := max (fa.base - o) y)
            (by omega) (by omega)
          exact hnh (max (fa.base - o) y - y) (by omega) c hcm (by rwa [Nat.add_sub_cancel' hxy])
        · rcases List.mem_append.1 hl with hl | hl
          · by_cases hnv : IsVaBlock a b
            · -- A variadic area: `R` is disjoint from every slot (`FrameLayout.WF.va`),
              -- `O` is at the frame base, above every slot.
              obtain ⟨vf, hvf, hR | hO⟩ := hnv
              · subst hR
                obtain ⟨r, blkR, -, hfv, hr, hR, -, -, hRs, hRt, -⟩ := ha.va vf hvf
                rw [hb] at hR; cases hR
                rw [hy] at hRt; cases hRt
                obtain ⟨r', hr', -, -, -, hdj⟩ := hWF.va (by rw [← ha.fn, hfv]; rfl)
                rw [hr] at hr'; cases hr'
                have := hdj d hdm o (hid ▸ ho)
                unfold Meets at this; rw [hRs]; omega
              · subst hO
                obtain ⟨-, -, blkO, -, -, -, -, -, -, -, hO, -, -, -, hOt, -⟩ := ha.va vf hvf
                rw [hy] at hOt; cases hOt
                omega
            obtain ⟨sl', d', o', blk', hsl', hd', hdm', hid', ho', hta, g1', g2', hb', -, -, hsz⟩ := ha.slotAt hl hnv
            rw [hy] at hta; cases hta
            rw [hb] at hb'; cases hb'
            by_cases e : sl' = sl
            · subst e
              have := hfr sl' hsl
              simp [Act.instances, hsl', hl] at this
            · have := hWF.disjoint d hdm d' hdm' (by rw [hid, hid']; exact Ne.symm e) o o' (hid ▸ ho) (hid' ▸ ho')
              unfold Meets at this; omega
          · obtain ⟨y', blk', hy', hb', g⟩ := stkLive_above hs hn b hl
            rw [hy] at hy'; cases hy'
            omega
    have hdisj : ∀ sl ∈ ss, ∀ sl' ∈ ss, sl ≠ sl' → ∀ d o d' o', a.fn.slotDecl sl = some d →
        fa.fl.slotOff sl = some o → a.fn.slotDecl sl' = some d' → fa.fl.slotOff sl' = some o' →
        ¬ Meets (fa.base - o) d.size (fa.base - o') d'.size := by
      intro sl _ sl' _ hne d o d' o' hd ho hd' ho'
      obtain ⟨hdm, hid, g1, g2, -⟩ := hbd sl d o hd ho
      obtain ⟨hdm', hid', g1', g2', -⟩ := hbd sl' d' o' hd' ho'
      have := hWF.disjoint d hdm d' hdm' (by rw [hid, hid']; exact hne) o o' (hid ▸ ho) (hid' ▸ ho')
      unfold Meets at this ⊢; omega
    obtain ⟨ta', hMI', hext, hold, hnew, hge, hndb, hσ, hbs, hss⟩ := allocSlots_sim hAS hMI hnd hpl hdisj
    -- Old blocks and new ones.
    have hlt : ∀ b blk, m.blocks b = some blk → b < m.next := fun b blk hb => (hMI.alloc b).1 (by rw [hb]; rfl)
    have hta : ∀ b blk, m.blocks b = some blk → ta' b = ta b := fun b blk hb => hext.ta_eq b (by rw [hb]; rfl)
    have hcases : ∀ b blk', m'.blocks b = some blk' → m.blocks b = some blk' ∨ b ∈ bs := by
      intro b blk' hb
      rcases Nat.lt_or_ge b m.next with h | h
      · rw [hold b h] at hb; exact .inl hb
      · exact .inr (hnew b h (by rw [hb]; rfl))
    have hbsi : ∀ b ∈ bs, ∃ sl d o blk, sl ∈ ss ∧ σ' sl = some b ∧ a.fn.slotDecl sl = some d ∧
        fa.fl.slotOff sl = some o ∧ ta' b = some (fa.base - o) ∧ m'.blocks b = some blk ∧ SlotBlock a.fn a.unit d blk ∧
        d.size + FL.prof.retSlot ≤ o ∧ o ≤ fa.fl.size := by
      intro b hb
      obtain ⟨sl, hsl, hσb⟩ := hbs b hb
      obtain ⟨b', d, o, blk, hσb', -, hd, ho, hy, hblk, hsb⟩ := hss sl hsl
      rw [hσb] at hσb'; cases hσb'
      obtain ⟨-, -, g1, g2, -⟩ := hbd sl d o hd ho
      exact ⟨sl, d, o, blk, hsl, hσb, hd, ho, hy, hblk, hsb, g1, g2⟩
    have hlive_old : ∀ b ∈ a.live, b < m.next := by
      intro b hb
      obtain ⟨blk, hblk, -⟩ := ha.live_obj hb
      exact hlt b blk hblk
    have ha' : ActRel FL ta' m' { a with slots := σ', live := bs ++ a.live } fa :=
      { unit := ha.unit, fn := ha.fn, frame := ha.frame, temps := ha.temps.ext hext
        slots := by
          intro sl b hsb
          by_cases hsl : sl ∈ ss
          · obtain ⟨b', d, o, blk, hσb', -, hd, ho, hy, hblk, -⟩ := hss sl hsl
            change σ' sl = some b at hsb
            rw [hsb] at hσb'; cases hσb'
            exact ⟨blk, _, hblk, hy, by rw [FAct.slotAddr_decl (ha.fn ▸ hd)]; simp [slotAddrAt, ho]⟩
          · change σ' sl = some b at hsb
            rw [hσ sl hsl] at hsb
            exact ha.slots.ext hext sl b hsb
        live := by
          intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨sl, d, o, blk, -, hσb, hd, -, -, hblk, ⟨hsz, hal, hkd, -, -⟩, -, -⟩ := hbsi b hb
            exact .inl ⟨sl, d, blk, hσb, hd, hblk, hal, by unfold Block.isObject; rw [hkd], hsz⟩
          · rcases ha.live b hb with ⟨sl, d, blk, hsl, hd, hblk, hal, ho, hsz⟩ | hv
            · have hnsl : sl ∉ ss := by
                intro h
                have := hfr sl h
                simp [Act.instances, hsl, hb] at this
              refine .inl ⟨sl, d, blk, ?_, hd, ?_, hal, ho, hsz⟩
              · show σ' sl = some b; rw [hσ sl hnsl]; exact hsl
              · rw [hold b (hlive_old b hb)]; exact hblk
            · exact .inr hv
        liveNodup := List.nodup_append.2 ⟨hndb, ha.liveNodup, fun b hb b' hb' e => by
          have g1 := hge b hb; have g2 := hlive_old b' hb'
          rw [e] at g1; exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt g1 g2)⟩
        slotLive := by
          intro sl b hsb
          change σ' sl = some b at hsb
          by_cases hsl : sl ∈ ss
          · obtain ⟨b', d, o, blk, hσb', hbs', -, -, -, hblk, -⟩ := hss sl hsl
            rw [hsb] at hσb'; cases hσb'
            exact ⟨blk, hblk, fun _ => List.mem_append_left _ hbs'⟩
          · rw [hσ sl hsl] at hsb
            obtain ⟨blk, hb, hl⟩ := ha.slotLive sl b hsb
            exact ⟨blk, by rw [hold b (hlt b blk hb)]; exact hb, fun hal => List.mem_append_right _ (hl hal)⟩
        va := by
          intro vf hvf
          obtain ⟨-, blkR, blkO, -, -, hR, -, -, -, -, hO, -, -, -, -, -, hRl, hOl, hsR, hsO⟩ := ha.va vf hvf
          have hRlt := hlt _ _ hR; have hOlt := hlt _ _ hO
          have hns : ∀ x, x < m.next → ∀ sl, σ' sl = some x → a.slots sl = some x := by
            intro x hx sl hsl
            by_cases hm : sl ∈ ss
            · obtain ⟨b', d, o, blk, hσb', hbs', -⟩ := hss sl hm
              rw [hsl] at hσb'; cases hσb'
              exact absurd (hge _ hbs') (Nat.not_le.2 hx)
            · rw [← hσ sl hm]; exact hsl
          exact VaAt.transfer (ha.va vf hvf) (hold _ hRlt) (hold _ hOlt) (hta _ _ hR) (hta _ _ hO)
            (List.mem_append_right _ hRl) (List.mem_append_right _ hOl)
            (fun sl h => hsR sl (hns _ hRlt sl h)) (fun sl h => hsO sl (hns _ hOlt sl h))
        slotTy := by
          intro b hb sl d blk hsb hd hblk
          change σ' sl = some b at hsb
          by_cases hsl : sl ∈ ss
          · obtain ⟨b', d', o, blk', hσb', -, hd', -, -, hblk', hsb'⟩ := hss sl hsl
            rw [hsb] at hσb'; cases hσb'
            rw [hd] at hd'; cases hd'
            rw [hblk] at hblk'; cases hblk'
            exact hsb'.2.2.2.2.2
          · rw [hσ sl hsl] at hsb
            obtain ⟨blk₀, hb₀, -⟩ := ha.slotLive sl b hsb
            have hbl := hlt b blk₀ hb₀
            rw [hold b hbl] at hblk
            have hbo : b ∈ a.live := by
              rcases List.mem_append.1 hb with h | h
              · exact absurd (hge b h) (Nat.not_le.2 hbl)
              · exact h
            exact ha.slotTy b hbo sl d blk hsb hd hblk
        vaTy := by
          intro vf hvf b _ hb' blk hblk
          obtain ⟨-, blkR, blkO, -, -, hR, -, -, -, -, hO, -, -, -, -, -, hRl, hOl, -, -⟩ := ha.va vf hvf
          rcases hb' with rfl | rfl
          · rw [hold _ (hlt _ _ hR)] at hblk; exact ha.vaTy vf hvf _ hRl (.inl rfl) blk hblk
          · rw [hold _ (hlt _ _ hO)] at hblk; exact ha.vaTy vf hvf _ hOl (.inr rfl) blk hblk
        tmps := ha.tmps }
    have hs' : StackRel FL ta' m' stk fstk := hs.preserve hext
        (fun b blk hb => ⟨blk, by rw [hold b (hlt b blk hb)]; exact hb, id⟩) fun b hb => by
      obtain ⟨-, blk, -, hblk, -⟩ := stkLive_above hs hn b hb
      exact hold b (hlt b blk hblk)
    have hown' : StackOwn FL ta' m' ((bs ++ a.live) ++ stkLive stk) (callsOf FL none fa.base fstk) := by
      intro b blk' y hb hal hy
      rcases hcases b blk' hb with hb0 | hb0
      · rw [hta b blk' hb0] at hy
        rcases hown b blk' y hb0 hal hy with h | h | h
        · exact .inl h
        · rcases List.mem_append.1 h with h | h
          · exact .inr (.inl (List.mem_append_left _ (List.mem_append_right _ h)))
          · exact .inr (.inl (List.mem_append_right _ h))
        · exact .inr (.inr h)
      · exact .inr (.inl (List.mem_append_left _ (List.mem_append_left _ hb0)))
    have hC := accReserved_heap (show HeapInv gs FL ta m fa.heap from hheap) hf hn hroom
    have hC' : ∀ b blk y, m'.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta' b = some y →
        ∀ i, i < blk.size → (∀ c ∈ callsOf FL none fa.base fstk, ¬ c.Holds (y + i)) →
          accReserved FL fa fstk (y + i) = false := by
      intro b blk y hb hal how hy
      rcases hcases b blk hb with hb0 | hb0
      · rw [hta b blk hb0] at hy
        exact hC b blk y hb0 hal how hy
      · obtain ⟨-, -, -, blk₀, -, -, -, -, -, hblk, ⟨-, -, -, hown₀, -⟩, -, -⟩ := hbsi b hb0
        rw [hb] at hblk; cases hblk
        rw [hown₀] at how; cases how
    refine .inr ⟨_, .inr (.inr ⟨ta', ?_⟩), plus1 hstep⟩
    refine ⟨reach_step hreach hstep,
      ⟨rfl, rfl, hMI', hsr.ext hext, ha', hs', ⟨reserved_run hlo.2 hf hn hown' ha' hs'
        ⟨VaOutAt.ext hext hva.1, VaOutStk.ext hext hva.2⟩ hC', ?_, ?_, ?_, ?_⟩⟩,
      ⟨hf, hn⟩, hown', ?_, ⟨hcd.tail, hstk⟩, hmap, ?_, by show activeCalls _ = _; simp only [Option.toList, List.append_nil]; exact hcalls, hroom,
      ⟨VaOutAt.ext hext hva.1, VaOutStk.ext hext hva.2⟩⟩
    · intro b blk' y i hb hal ho hw hy hi
      rcases hcases b blk' hb with hb0 | hb0
      · rw [hta b blk' hb0] at hy
        exact hfi.readOnly b blk' y i hb0 hal ho hw hy hi
      · obtain ⟨sl, d, o, blk, -, -, -, -, hy', hblk, ⟨hsz, -⟩, g1, g2⟩ := hbsi b hb0
        have e := Option.some.inj (hy.symm.trans hy'); subst e
        rw [hb] at hblk; cases hblk
        rw [hsz] at hi
        exact readOnlyB_stack hwf (by omega) (by omega)
    · intro b blk' y hb hal hadd hy i hi
      rcases hcases b blk' hb with hb0 | hb0
      · rw [hta b blk' hb0] at hy
        exact hfi.covered b blk' y hb0 hal hadd hy i hi
      · obtain ⟨sl, d, o, blk, -, -, -, -, hy', hblk, ⟨hsz, -⟩, g1, g2⟩ := hbsi b hb0
        have e := Option.some.inj (hy.symm.trans hy'); subst e
        rw [hb] at hblk; cases hblk
        rw [hsz] at hi
        exact .inr ⟨by omega, by omega⟩
    · intro b blk' y i hb hal ho hy hi hv
      rcases hcases b blk' hb with hb0 | hb0
      · rw [hta b blk' hb0] at hy
        exact hfi.vol b blk' y i hb0 hal ho hy hi hv
      · obtain ⟨sl, d, o, blk, -, -, -, -, hy', hblk, ⟨hsz, -⟩, g1, g2⟩ := hbsi b hb0
        have e := Option.some.inj (hy.symm.trans hy'); subst e
        rw [hb] at hblk; cases hblk
        rw [hsz] at hi
        rw [hwf.volB_stack (by omega) (by omega)] at hv; cases hv
    · -- A new slot instance is in the stack, no allocation of the environment.
      intro b blk' y j k hb hal ho hy hv
      rcases hcases b blk' hb with hb0 | hb0
      · rw [hta b blk' hb0] at hy
        exact hfi.cover b blk' y j k hb0 hal ho hy hv
      · obtain ⟨sl, d, o, blk, -, -, -, -, hy', hblk, ⟨hsz, -, -, hown₀, -⟩, g1, g2⟩ := hbsi b hb0
        have e := Option.some.inj (hy.symm.trans hy'); subst e
        rw [hb] at hblk; cases hblk
        have hj := volatileAt_lt_size hv
        rw [hsz] at hj
        exact .inr ⟨by rw [hown₀]; nofun, by omega, by omega⟩
    · intro b blk' uo x hb hkd
      change m'.blocks b = some blk' at hb
      rcases hcases b blk' hb with hb0 | hb0
      · obtain ⟨g1, g2, sy, g3, g4, g5⟩ := hfn b blk' uo x hb0 hkd
        exact ⟨g1, g2, sy, g3, by rw [hta b blk' hb0]; exact g4, g5⟩
      · obtain ⟨-, d₀, -, blk, -, -, -, -, -, hblk, ⟨-, -, hk, -⟩, -, -⟩ := hbsi b hb0
        rw [hb] at hblk; cases hblk
        rw [hk] at hkd; cases hkd
    · refine hheap.step fun b blk' hb hal => ?_
      change m'.blocks b = some blk' at hb
      rcases hcases b blk' hb with hb0 | hb0
      · exact .inl ⟨blk', hb0, hal, rfl, rfl, rfl, rfl, hta b blk' hb0, id⟩
      · obtain ⟨sl, d, o, blk, -, -, -, -, hy', hblk, ⟨hsz, -, -, hown, -⟩, g1, g2⟩ := hbsi b hb0
        rw [hb] at hblk; cases hblk
        refine .inr ⟨by rw [hown]; nofun, fun x hx => ?_⟩
        rw [hy'] at hx; cases hx
        rw [hsz]; omega

/-- **`alloc` and `free`.** -/
theorem dynSim (hok : ProgOk gs) : DynSim gs E FL m₀ := by
  intro ta a i body term fstk f s log l t' hi hI _
  have hr := hI.rel
  have hc := hI.code
  cases s <;> try exact hr.elim
  obtain ⟨rfl, rfl, -⟩ := hr
  have := (static_of_code hok.static hc.1).1 i List.mem_cons_self
  cases i <;> simp_all [Inst.isDyn, StaticInst]

theorem slotSim (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ Mem.addrBound) (hok : ProgOk gs) (hfresh : FreshAllocs' gs E m₀) : SlotSim gs E FL m₀ := by
  intro ta a i body term fstk f s log l t' hi hI hst
  obtain ⟨ss, rfl | rfl⟩ := hi
  · exact SlotStep.allocSim hwf hab hok hfresh hI hst
  · exact SlotStep.freeSim hwf hI hst

end VerifiedCC.Bridge
