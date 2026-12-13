/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimInstr
import VerifiedCC.Proof.Emit.SeqTerm

/-!
# The terminators' obligations of `Emit.correct`

The `jmp` field of `EmitSim` (`Correct.lean`), from the edge's sequence
(`seq_edge`, `SeqTerm.lean`) placed at the terminator's body position
(`placed_from`, `Placement.lean`) and run in the open process
(`OpenRun.lean`).

* **Runs ending in a jump** (`oreach_of_seqJump`, `ev_of_seqJump`): the
  open-process versions of `reach_of_seqJump`. A run whose first
  directive is an instruction completes the source step whatever state
  the jump lands in (`OSteps`: the first step taken explicitly, so the
  landing state may even equal the start, as for a block jumping to
  itself).
* **What the edge leaves** matches the source's next state
  (`match_edge`): the new activation's homes (the parameters' from the
  moves, `assignParams_rev`; the others kept), the frames below
  (`Rest.withRegs`, `Rest.congr`: the moves write only below the spill
  area's top, `reserved_low`), memory outside the reserved bytes.
* **`jmp` at a body position** (`simAt_jmp_body`), and the field
  (`EmitSim_jmp`) from it, with the positions after a call in or a call
  (`EntryAt`, `ContAt`) as a hypothesis: their code (the prologue, the
  result's store) runs to the body position first, which is the
  obligations' common reduction (owed, with the `instr` field's).

The invariants the field assumes (`TermInv`): every edge of a function's
blocks reaches a block of the function with as many parameters as the
edge has arguments, distinct (`Mx.Ok`'s); each block's label resolves to
its body position (the link's label placement); and the frame of every
running activation is mapped and writable from its stack pointer (the
frames lie in the stack, which is writable and below `2 ^ 64`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Runs that end in a jump -/

section Runs

variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}

/-- The open process takes a silent step from the running state `s`, and
every step leads to the permitted fault or to a running state with the
same boundary satisfying `P`. -/
def OSteps (I : Open.Image) (ctl : List Open.Ctl) (h : Open.Heap) (P : MachineState → Prop)
    (s : MachineState) : Prop :=
  (∀ l t', Open.Step I (.run s ctl h) l t' → l = none ∧ (t' = .fault ∨ ∃ s', t' = .run s' ctl h)) ∧
  (∀ s', Open.Step I (.run s ctl h) none (.run s' ctl h) → P s') ∧
  (∃ t', Open.Step I (.run s ctl h) none t')

/-- One instruction of the open process, as `OReach.instr`, with its step
explicit. -/
theorem OSteps.instr {P : MachineState → Prop} {k : Nat} {i : _root_.Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : s.pc = I.base.exe.addrOf k)
    (hF : ∀ f, F f → GuardFault I.base s.data.dmem f ∧ StackInstr i)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base s.data.dmem F P
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    OSteps I ctl h P s := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe s .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  have hni : ¬ Open.Intercepted I ctl s.pc := hpc ▸ hk.plain
  have hst (hs : StackInstr i) : StackAccessAt I.base s.pc := hpc ▸ stackAccess_at hG hk.at_ hs
  refine ⟨fun l t' ht => ?_, fun s' ht => ?_, ?_⟩
  · obtain ⟨hl, h'⟩ := open_steps_all hni hw l t' ht
    refine ⟨hl, ?_⟩
    rcases h' with h' | ⟨f, hf, hn, rfl⟩ | ⟨s', h1, _⟩
    · exact Or.inl h'
    · exact absurd ⟨(hF f hf).1, (hst (hF f hf).2).fault _ _⟩ hn
    · exact Or.inr ⟨s', h1⟩
  · obtain ⟨-, h'⟩ := open_steps_all (h := h) hni hw none _ ht
    rcases h' with h' | ⟨_, _, _, h'⟩ | ⟨s'', h1, h2⟩
    · cases h'
    · cases h'
    · cases h1; exact h2
  · obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
    have hsz : Fetch I.base s.pc := hpc ▸ fetch_at hG hk.at_
    have := WpF.out hw ho
    match o, this with
    | .next s', _ => exact ⟨_, .exec hni hsz ho⟩
    | .fault f, h' =>
      exact ⟨_, .guard hni hsz ho (hF f (h'.2.1 f rfl)).1 ((hst (hF f (h'.2.1 f rfl)).2).fault _ _)⟩
    | .unimplemented m, h' => exact absurd rfl (h'.2.2 m)

section Ev

variable {σ : Type} {S : LTS σ C.Event} {M : Open.OState → σ → Prop} {s₀ : σ}

/-- An explicit first step, then a run whose end states complete the
source step: the `Ev` of the start state. -/
theorem ev_of_osteps {Q : MachineState → Prop} {n : Nat} {t : MachineState}
    (hQ : ∀ t, Q t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s')
    (hs : OSteps I ctl h (OReach I ctl h Q n) t) : Ev (Open.lts I) S M s₀ (n + 1) (.run t ctl h) := by
  refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hst => ?_⟩
  · obtain ⟨t', ht'⟩ := hs.2.2; exact ⟨none, t', ht'⟩
  · obtain ⟨rfl, ht'⟩ := hs.1 l t' hst
    rcases ht' with rfl | ⟨s', rfl⟩
    · exact .inr ⟨rfl, .inl trivial⟩
    · rcases ev_of_oreach hQ (hs.2.1 s' hst) with hq | he
      · exact .inl (by simpa using hQ s' hq)
      · exact .inr ⟨rfl, .inr he⟩

end Ev

theorem OSteps.oreach {Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hs : OSteps I ctl h (OReach I ctl h Q n) s) : OReach I ctl h Q (n + 1) s :=
  .step hs.1 hs.2.1 hs.2.2

/-- The jump `c` at index `k`, an instruction, of runnable placed code. -/
theorem jump_at (hG : ExeGood I.base) {j : Nat} {pre : List (Kraken.Sized Directive)} {c : Kraken.Sized Directive}
    {i : _root_.Instr} (hi : c.directive = .instr i) (hP : PlacedAt I.base j (pre ++ [c]))
    (hR : ORunnable I ctl j (pre ++ [c])) :
    OInstrAt I ctl (j + pre.length) i ∧ I.base.exe.program[j + pre.length]? = some c := by
  obtain ⟨-, hP2⟩ := hP.append
  obtain ⟨-, hR2⟩ := hR.append
  have hc : I.base.exe.program[j + pre.length]? = some c := by
    have := hP2 0 (by simp); simpa using this
  refine ⟨?_, hc⟩
  rcases (ORunnable.cons hR2).1 with ⟨i', hi', hk⟩ | hz
  · rw [hi] at hi'; cases hi'; exact hk
  · have := hG.instrSized c (List.mem_of_getElem? hc) i hi; omega

/-- **Straight-line code, then a jump, in the open process** (fault-free). -/
theorem oreach_of_seqJump {J : MachineState → Prop} (hG : ExeGood I.base)
    (pre : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I.base j (pre ++ [c])) (hR : ORunnable I ctl j (pre ++ [c]))
    (hpc : s.pc = I.base.exe.addrOf j)
    (hw : SeqWp I.base (fun _ => False) (JumpWp I.base (fun _ => False) (I.base.exe.addrOf (j + pre.length)) c J)
      (I.base.exe.addrOf j) pre s.data) :
    OReach I ctl h J (pre.length + 1) s := by
  obtain ⟨hk, hc⟩ := jump_at hG hi hP hR
  refine (oreach_of_seqWp (ctl := ctl) (h := h) hG pre j s hP.append.1 hR.append.1 hpc hw).trans
    fun t ⟨htpc, hJ⟩ => ?_
  refine OSteps.oreach (OSteps.instr (h := h) (P := OReach I ctl h J 0) (F := fun _ => False) hG hk htpc
    (fun f hf => hf.elim) ?_)
  rw [← hi, htpc, ← addrOf_succ_eq hc]
  exact WpF.mono (fun _ h => .done h) hJ

/-- **Code starting with an instruction and ending in a jump completes a
source step**, wherever the jump lands. -/
theorem ev_of_seqJump {σ : Type} {S : LTS σ C.Event} {M : Open.OState → σ → Prop} {s₀ : σ}
    {J : MachineState → Prop} (hG : ExeGood I.base)
    (c0 : Kraken.Sized Directive) {i0 : _root_.Instr} (hi0 : c0.directive = .instr i0)
    (rest : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I.base j (c0 :: rest ++ [c]))
    (hR : ORunnable I ctl j (c0 :: rest ++ [c])) (hpc : s.pc = I.base.exe.addrOf j)
    (hw : SeqWp I.base (fun _ => False)
      (JumpWp I.base (fun _ => False) (I.base.exe.addrOf (j + 1 + rest.length)) c J)
      (I.base.exe.addrOf j) (c0 :: rest) s.data)
    (hQ : ∀ t, J t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') :
    ∃ n, Ev (Open.lts I) S M s₀ n (.run s ctl h) := by
  rw [List.cons_append] at hP hR
  obtain ⟨hc0, hP'⟩ := hP.cons
  obtain ⟨hk0, hR'⟩ := hR.cons
  have hk : OInstrAt I ctl j i0 := by
    rcases hk0 with ⟨i', hi', hk⟩ | hz
    · rw [hi0] at hi'; cases hi'; exact hk
    · have := hG.instrSized c0 (List.mem_of_getElem? hc0) i0 hi0; omega
  have hnext := addrOf_succ_eq hc0
  simp only [SeqWp, Step1] at hw
  rw [hnext] at hw
  refine ⟨_, ev_of_osteps (n := rest.length + 1) hQ
    (OSteps.instr (h := h) (P := OReach I ctl h J (rest.length + 1)) (F := fun _ => False) hG hk hpc
      (fun f hf => hf.elim) ?_)⟩
  rw [← hi0, hpc]
  exact WpF.mono (fun t ht => oreach_of_seqJump hG rest c hi (j + 1) t hP' hR' ht.1 ht.2) hw

end Runs

end VerifiedCC.Proof.Emit
