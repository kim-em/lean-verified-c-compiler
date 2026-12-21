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

* **Runs ending in a jump** (`oreach_of_seqJump`, `oreach_of_seqJumpA`,
  `ev_of_seqJumpA`): the open-process versions of `reach_of_seqJump`, the
  `A` forms with every access granted avoiding the volatile ranges
  (`SeqWpA`, `JumpWpA`; issue #998). A run whose first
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

variable {I : Open.Image} {R : List (Nat × Nat)} {ctl : List Open.Ctl} {h : Open.Heap}

/-- The open process takes a step from the running state `s`, and every
step is quiet in the ranges `R` and leads to the permitted fault or to a
running state with the same boundary satisfying `P`. -/
def OStepsIn (I : Open.Image) (R : List (Nat × Nat)) (ctl : List Open.Ctl) (h : Open.Heap)
    (P : MachineState → Prop) (s : MachineState) : Prop :=
  (∀ l t', Open.Step I (.run s ctl h) l t' → QuietIn R l ∧ (t' = .fault ∨ ∃ s', t' = .run s' ctl h)) ∧
  (∀ l s', Open.Step I (.run s ctl h) l (.run s' ctl h) → P s') ∧
  (∃ l t', Open.Step I (.run s ctl h) l t')

/-- The open process takes a quiet step from the running state `s`
(`OStepsIn` in no range). -/
abbrev OSteps (I : Open.Image) (ctl : List Open.Ctl) (h : Open.Heap) (P : MachineState → Prop)
    (s : MachineState) : Prop :=
  OStepsIn I [] ctl h P s

/-- One instruction of the open process, as `OReachIn.instrA`, with its
step explicit. -/
theorem OStepsIn.instrA {P : MachineState → Prop} {k : Nat} {i : _root_.Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : s.pc = I.base.exe.addrOf k)
    (hF : ∀ f, F f → GuardFault I.base s.data.dmem f ∧ StackInstr i)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpA I.base s.data.dmem (SpanAvoid R) F P
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    OStepsIn I R ctl h P s := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe s .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  have hours : Open.OurCode I s.pc := hpc ▸ hk.ours
  have hnr : ¬ Open.InnerRet ctl s.pc := hpc ▸ hk.notRet
  have hst (hs : StackInstr i) : StackAccessAt I.base s.pc := hpc ▸ stackAccess_at hG hk.at_ hs
  refine ⟨fun l t' ht => ?_, fun l s' ht => ?_, ?_⟩
  · obtain ⟨hl, h'⟩ := open_steps_allA hours hnr hw l t' ht
    refine ⟨hl, ?_⟩
    rcases h' with h' | ⟨f, hf, hn, rfl⟩ | ⟨s', h1, _⟩
    · exact Or.inl h'
    · exact absurd ⟨(hF f hf).1, (hst (hF f hf).2).fault _ _⟩ hn
    · exact Or.inr ⟨s', h1⟩
  · obtain ⟨-, h'⟩ := open_steps_allA (h := h) hours hnr hw l _ ht
    rcases h' with h' | ⟨_, _, _, h'⟩ | ⟨s'', h1, h2⟩
    · cases h'
    · cases h'
    · cases h1; exact h2
  · obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
    obtain ⟨accs, ho⟩ := ho.outA
    have hsz : Fetch I.base s.pc := hpc ▸ fetch_at hG hk.at_
    have := WpF.out hw.1 ho.out
    match o, this with
    | .next s', _ => exact ⟨_, _, .exec hours hnr hsz ho⟩
    | .fault f, h' =>
      exact ⟨_, _, .guard hours hnr hsz ho (hF f (h'.2.1 f rfl)).1 ((hst (hF f (h'.2.1 f rfl)).2).fault _ _)⟩
    | .unimplemented m, h' => exact absurd rfl (h'.2.2 m)

/-- One instruction of the open process, as `OReach.instr`, with its step
explicit. -/
theorem OSteps.instr {P : MachineState → Prop} {k : Nat} {i : _root_.Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : s.pc = I.base.exe.addrOf k)
    (hF : ∀ f, F f → GuardFault I.base s.data.dmem f ∧ StackInstr i)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base s.data.dmem F P
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    OSteps I ctl h P s :=
  OStepsIn.instrA hG hk hpc hF (WpA.of_wpF spanAvoid_nil hw)

section Ev

variable {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop}
  {s₀ : σ}

/-- An explicit first step, then a run whose end states complete the
source step: the `Ev` of the start state. -/
theorem ev_of_osteps (hq : ∀ {l}, QuietIn R l → LblBy EM l []) {Q : MachineState → Prop} {n : Nat}
    {t : MachineState}
    (hQ : ∀ t, Q t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s')
    (hs : OStepsIn I R ctl h (OReachIn I R ctl h Q n) t) : Ev EM (Open.lts I) S M s₀ (n + 1) (.run t ctl h) := by
  refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hst => ?_⟩
  · obtain ⟨l, t', ht'⟩ := hs.2.2; exact ⟨l, t', ht'⟩
  · obtain ⟨hl, ht'⟩ := hs.1 l t' hst
    rcases ht' with rfl | ⟨s', rfl⟩
    · exact .inr ⟨hq hl, .inl trivial⟩
    · rcases ev_of_oreach hq hQ (hs.2.1 l s' hst) with hq' | he
      · obtain ⟨s'', hp, hm⟩ := hQ s' hq'
        exact .inl ⟨[], s'', hq hl, hp, hm⟩
      · exact .inr ⟨hq hl, .inr he⟩

end Ev

theorem OStepsIn.oreach {Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hs : OStepsIn I R ctl h (OReachIn I R ctl h Q n) s) : OReachIn I R ctl h Q (n + 1) s :=
  .step hs.1 hs.2.1 hs.2.2

theorem OSteps.oreach {Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hs : OSteps I ctl h (OReach I ctl h Q n) s) : OReach I ctl h Q (n + 1) s :=
  OStepsIn.oreach hs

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

/-- **Straight-line code, then a jump, in the open process**, every
access granted avoiding the ranges `R` (`SeqWpA`, `JumpWpA`). -/
theorem oreach_of_seqJumpA {J : MachineState → Prop} (hG : ExeGood I.base)
    (pre : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I.base j (pre ++ [c])) (hR : ORunnable I ctl j (pre ++ [c]))
    (hpc : s.pc = I.base.exe.addrOf j)
    (hw : SeqWpA I.base (fun _ => False) (SpanAvoid R)
      (JumpWpA I.base (fun _ => False) (SpanAvoid R) (I.base.exe.addrOf (j + pre.length)) c J)
      (I.base.exe.addrOf j) pre s.data) :
    OReachIn I R ctl h J (pre.length + 1) s := by
  obtain ⟨hk, hc⟩ := jump_at hG hi hP hR
  refine (oreach_of_seqWpA (ctl := ctl) (h := h) hG pre j s hP.append.1 hR.append.1 hpc hw).trans
    fun t ⟨htpc, hJ⟩ => ?_
  refine OStepsIn.oreach (OStepsIn.instrA (h := h) (P := OReachIn I R ctl h J 0) (F := fun _ => False) hG hk htpc
    (fun f hf => hf.elim) ?_)
  rw [← hi, htpc, ← addrOf_succ_eq hc]
  exact WpA.mono (fun _ h => .done h) hJ

/-- **Code starting with an instruction and ending in a jump completes a
source step**, wherever the jump lands, every access granted avoiding the
ranges `R`. -/
theorem ev_of_seqJumpA {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event}
    {M : Open.OState → σ → Prop} {s₀ : σ} (hq : ∀ {l}, QuietIn R l → LblBy EM l [])
    {J : MachineState → Prop} (hG : ExeGood I.base)
    (c0 : Kraken.Sized Directive) {i0 : _root_.Instr} (hi0 : c0.directive = .instr i0)
    (rest : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I.base j (c0 :: rest ++ [c]))
    (hR : ORunnable I ctl j (c0 :: rest ++ [c])) (hpc : s.pc = I.base.exe.addrOf j)
    (hw : SeqWpA I.base (fun _ => False) (SpanAvoid R)
      (JumpWpA I.base (fun _ => False) (SpanAvoid R) (I.base.exe.addrOf (j + 1 + rest.length)) c J)
      (I.base.exe.addrOf j) (c0 :: rest) s.data)
    (hQ : ∀ t, J t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') :
    ∃ n, Ev EM (Open.lts I) S M s₀ n (.run s ctl h) := by
  rw [List.cons_append] at hP hR
  obtain ⟨hc0, hP'⟩ := hP.cons
  obtain ⟨hk0, hR'⟩ := hR.cons
  have hk : OInstrAt I ctl j i0 := by
    rcases hk0 with ⟨i', hi', hk⟩ | hz
    · rw [hi0] at hi'; cases hi'; exact hk
    · have := hG.instrSized c0 (List.mem_of_getElem? hc0) i0 hi0; omega
  have hnext := addrOf_succ_eq hc0
  simp only [SeqWpA, Step1A] at hw
  rw [hnext] at hw
  refine ⟨_, ev_of_osteps hq (n := rest.length + 1) hQ
    (OStepsIn.instrA (h := h) (P := OReachIn I R ctl h J (rest.length + 1)) (F := fun _ => False) hG hk hpc
      (fun f hf => hf.elim) ?_)⟩
  rw [← hi0, hpc]
  exact WpA.mono (fun t ht => oreach_of_seqJumpA hG rest c hi (j + 1) t hP' hR' ht.1 ht.2) hw

end Runs

/-! ## Facts about functions, frames and the frames below -/

/-- `Func.block` (`find?`) and the parameter lookup of emission
(`List.lookup`) agree. -/
theorem block_lookup : ∀ (bl : List (IR.Label × Mx.Block)) (l : IR.Label) (b : Mx.Block),
    (bl.find? (·.1 == l)).map (·.2) = some b → bl.lookup l = some b
  | [], _, _, h => by simp at h
  | (l', b') :: bl, l, b, h => by
    by_cases hl : l' = l
    · subst hl
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at h
      subst h; simp
    · have hl' : (l' == l) = false := by simp [hl]
      have hl'' : (l == l') = false := by simp [Ne.symm hl]
      simp only [List.find?_cons, hl'] at h
      simp only [List.lookup, hl'']
      exact block_lookup bl l b h

theorem block_mem : ∀ {bl : List (IR.Label × Mx.Block)} {l : IR.Label} {b : Mx.Block},
    (bl.find? (·.1 == l)).map (·.2) = some b → (l, b) ∈ bl
  | [], _, _, h => by simp at h
  | (l', b') :: bl, l, b, h => by
    by_cases hl : l' = l
    · subst hl
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at h
      subst h; simp
    · have hl' : (l' == l) = false := by simp [hl]
      simp only [List.find?_cons, hl'] at h
      exact List.mem_cons_of_mem _ (block_mem h)

theorem vreg_of_term {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : (l, b) ∈ f.blocks) {v : Mx.VReg}
    (hv : v ∈ b.term.vregs) : v ∈ f.vregs := by
  simp only [Mx.Func.vregs, List.mem_append, List.mem_flatMap]
  exact .inr ⟨(l, b), hb, by simp [Mx.Block.vregs, hv]⟩

theorem vreg_of_param {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : (l, b) ∈ f.blocks) {v : Mx.VReg}
    (hv : v ∈ b.params) : v ∈ f.vregs := by
  simp only [Mx.Func.vregs, List.mem_append, List.mem_flatMap]
  exact .inr ⟨(l, b), hb, by simp [Mx.Block.vregs, hv]⟩

/-- The function number of an activation of a function of its unit. -/
theorem fidx_at {E : ECtx} {a : Mx.Act} {un : Mx.Unit} (hu : E.P[a.unit]? = some un) (hf : a.fn ∈ un.funcs) :
    un.funcs[fidx E a]? = some a.fn := by
  have hlt := List.idxOf_lt_length_of_mem hf
  have : fidx E a = un.funcs.idxOf a.fn := by simp [fidx, hu]
  rw [this, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- The bytes of the frame below its spill area's top are reserved: they
are no slot's (the slots lie above, `spill_disjoint_slot`). -/
theorem reserved_low {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {x : Nat} (h1 : a.sp ≤ x)
    (h2 : x + (fctx E a).fr.spillBase < a.base) : a.reserved x = true := by
  unfold Mx.Act.reserved
  have hx : x < a.base := by omega
  simp only [decide_eq_true h1, decide_eq_true hx, Bool.true_and, Bool.not_eq_true']
  unfold Mx.Act.inSlot
  rw [List.any_eq_false]
  intro d _
  rw [hok.2.1]
  simp only [frameOf]
  split
  · next o ho =>
    have := spill_disjoint_slot (k := 0) ho
    simp only [fctx] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Bool.not_eq_true, decide_eq_false_iff_not]
    intro h3; omega
  · simp

/-- The innermost call in below a running activation returns to foreign
code. -/
theorem Rest.envForeign {E : ECtx} {M : DataMem} :
    ∀ {a : Mx.Act} {ρc : Reg64 → BitVec 64} {stk : List Mx.Frame} {ctl : List Open.Ctl},
      Rest E M a ρc stk ctl → EnvForeign E.I ctl
  | _, _, _, _, .internal _ _ _ _ _ _ hr => Rest.envForeign hr
  | _, _, _, _, .env _ _ _ _ _ _ hfr _ _ => fun _ _ _ he => by cases he; exact hfr

theorem allI_flatMap {α : Type} {l : List α} {f : α → Code} (h : ∀ x ∈ l, AllI (f x)) : AllI (l.flatMap f) := by
  unfold AllI; intro d hd
  obtain ⟨x, hx, hd⟩ := List.mem_flatMap.mp hd
  exact h x hx d hd

theorem allI_argExt (a : Mx.Arg) (R : Reg64) : AllI (argExt a R) := by
  unfold argExt; split <;> first | exact AllI.nil | exact AllI.one _ | exact allI_zext _ _

theorem allI_argMoves (c : FCtx) (args : List Mx.Arg) : AllI (argMoves c args) :=
  allI_flatMap fun _ _ => (allI_ldV _ _ _).append (allI_argExt _ _)

/-- The stack stores are instructions only (used by the simulation,
`SimCall`, and by placement, `PlacedLink`). -/
theorem allI_stackArgs (c : FCtx) (args : List Mx.Arg) : AllI (stackArgs c args) :=
  allI_flatMap fun _ _ => ((allI_ldV _ _ _).append (allI_argExt _ _)).append (allI_stRsp _ _)

/-- The SSE argument moves are instructions only. -/
theorem allI_sseMoves (c : FCtx) (args : List Mx.Arg) : AllI (sseMoves c args) :=
  allI_flatMap fun _ _ => (allI_ldV _ _ _).append (AllI.sse _)

theorem allI_alSet (n : Nat) : AllI [alSet n] := by
  unfold alSet; split
  · exact AllI.one _
  · exact AllI.one _

/-- A call's result code is instructions only. -/
theorem allI_callRet (c : FCtx) (fl : Bool) (r : Option (Bits × Mx.VReg)) : AllI (callRet c fl r) := by
  unfold callRet; split
  · exact ((AllI.ite fl _).append (allI_zext _ _)).append (allI_stV _ _ _)
  · exact AllI.nil

/-- A `ret`'s value code is instructions only. -/
theorem allI_retLd (c : FCtx) (fl : Bool) (v : Option (Bits × Mx.VReg)) : AllI (retLd c fl v) := by
  unfold retLd; split
  · exact (allI_ldV _ _ _).append (AllI.ite fl _)
  · exact AllI.nil

theorem allI_edgeMoves (c : SCtx) (e : Mx.Edge) : AllI (c.edgeMoves e) := by
  unfold SCtx.edgeMoves
  exact (allI_flatMap fun _ _ => (allI_ldV _ _ _).append (allI_stRsp _ _)).append
    (allI_flatMap fun _ _ => (allI_ldRsp _ _).append (allI_stV _ _ _))

theorem allI_edgePre (c : SCtx) (e : Mx.Edge) (l : Kraken.Label) :
    AllI (c.edgeMoves e ++ [leaLabel .r11 l]) :=
  (allI_edgeMoves c e).append (by unfold AllI; intro d hd; simp only [List.mem_singleton] at hd; subst hd
                                  exact ⟨_, rfl⟩)

/-- Placed runnable code of instructions spans executable memory. -/
theorem spans_of_allI {I : Open.Image} {ctl : List Open.Ctl} (hG : ExeGood I.base) {c : Code} (hc : AllI c)
    {j : Nat} (hP : PlacedAt I.base j (sized c)) (hR : ORunnable I ctl j (sized c)) :
    Spans I.base (I.base.exe.addrOf j) (sized c) := by
  refine spans_of_placed (sized c) j hP hR fun x hx => ?_
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hx
  have hml : m < (sized c).length := by
    rcases Nat.lt_or_ge m (sized c).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hm; cases hm
  have hpr : I.base.exe.program[j + m]? = some x := by rw [hP m hml, hm]
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ c, x = ⟨d, dirSize d⟩ := by
    simp only [sized, List.mem_map] at hx; obtain ⟨d, hd, e⟩ := hx; exact ⟨d, hd, e.symm⟩
  obtain ⟨i, hi⟩ := hc d hd
  exact hG.instrSized _ (List.mem_of_getElem? hpr) i hi

/-! ## The invariants the terminators' obligations assume -/

/-- What the `jmp` obligation assumes beyond `Placed`: the edges of every
block reach a block of the function with as many distinct parameters as
the edge has arguments (`Mx.Ok`'s); every block's label resolves to its
first body position (the link's label placement); and every running
matched activation's frame is mapped and writable from its stack pointer,
below its base (the frames lie in the stack). -/
structure TermInv (E : ECtx) : Prop where
  edges : ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func) (l : IR.Label) (b : Mx.Block) (e : Mx.Edge),
    E.P[u]? = some un → f ∈ un.funcs → f.block l = some b → e ∈ b.term.edges →
    ∃ b', f.block e.target = some b' ∧ b'.params.length = e.args.length ∧ b'.params.Nodup
  labels : ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func) (l : IR.Label) (b : Mx.Block),
    E.P[u]? = some un → un.funcs[fi]? = some f → f.block l = some b →
    E.I.base.exe.labels.label? (blockLabel (E.opts u) fi l) = some (E.addr (E.pl.body u fi l 0))
  frame : ∀ (s : MachineState) (ctl : List Open.Ctl) (h : Open.Heap) (a : Mx.Act) (code : List Mx.Instr)
    (term : Mx.Term) (stk : List Mx.Frame) (m : Mx.FMem),
    Match E (.run s ctl h) (.run a code term stk m) → MemShape E.I s.data.dmem → (s.data.regs.get64 .rsp).toNat = a.sp →
    FrameOk E.I.base s.data (fctx E a).fr ∧ a.frame.size ≤ a.base

/-! ## `jmp` -/

/-- With `rsp` at the activation's frame, every access between `rsp`
and the frame's end is in the stack, so avoids the volatile ranges. -/
theorem frameAv_at {E : ECtx} (hP : Placed E) {a : Mx.Act} (hok : FrameOK E a) {d : MachineData}
    (hsp : (d.regs.get64 .rsp).toNat = a.sp) : FrameAv (SpanAvoid E.X.volRanges) d (fctx E a).fr := by
  have hsz : a.frame.size = (fctx E a).fr.size := by rw [hok.2.1, frameOf_size]; rfl
  have hin := hok.2.2.2
  intro lo n h1 h2 acc e1 e2
  rw [hsp] at h1 h2
  exact hP.spanAvoid_stack (by have := hin.1; omega)
    (by have := hin.2.1; have := hin.2.2.1; unfold Mx.Act.sp at h1 h2; omega)

/-- **`jmp` at the terminator's body position**: the edge's moves and the
jump run to the target block's first body position, matching the
source's `jmp` step. -/
theorem simAt_jmp_body {E : ECtx} (hP : Placed E) (hI : TermInv E) {s : MachineState} {ctl : List Open.Ctl}
    {h : Open.Heap} {a : Mx.Act} {e : Mx.Edge} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label}
    {b : Mx.Block} (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hterm : b.term = .jmp e)
    (hbody : BodyAt E s a l b.body.length stk ctl) (hms : MemShape E.I s.data.dmem) :
    SimAt E (.run s ctl h) (.run a [] (.jmp e) stk m) := by
  have hmatch : Match E (.run s ctl h) (.run a [] (.jmp e) stk m) :=
    ⟨hhp, hdf, hMA, l, b, b.body.length, hb, by simp, hterm.symm, Nat.le_refl _, .inl hbody⟩
  obtain ⟨hpc, hsp, hhomes, hrest⟩ := hbody
  have hok := hrest.frameOK
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  obtain ⟨hFr, hbase⟩ := hI.frame s ctl h a [] (.jmp e) stk m hmatch hms hsp
  have he : e ∈ b.term.edges := by rw [hterm]; simp [Mx.Term.edges]
  obtain ⟨b', hb', hlen, hnd⟩ := hI.edges a.unit un a.fn l b e hu hfm hb he
  have hbm := block_mem hb
  have hbm' := block_mem hb'
  -- the code at the terminator's body position
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv b.body.length
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcfr : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hco : c.o = E.opts a.unit := by rw [← hcdef]; rfl
  have hcfi : c.fi = fidx E a := by rw [← hcdef]; rfl
  have hcpar : c.params e.target = b'.params := by
    rw [← hcdef]; simp only [ectxOf, sctxOf, SCtx.ofFunc, block_lookup _ _ _ hb']; rfl
  rw [List.drop_length, bodyFrom_nil, List.nil_append, hterm] at hpl hrun
  have hterm' : (c.term (2 * (blocksBefore l a.fn.blocks).length) (.jmp e)).1 =
      (c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)]) ++ [jmpR .r11] := by
    rw [← edge_eq]; rfl
  rw [hterm', sized_append, sized_append] at hpl hrun
  have hplj := hpl.append.1
  have hrunj := hrun.append.1
  generalize hXdef : c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)] = X at hplj hrunj
  have hXI : AllI X := hXdef ▸ allI_edgePre c e _
  generalize hj : E.pl.body a.unit (fidx E a) l b.body.length = j at hpc hplj hrunj
  have hS : Spans E.I.base (E.I.base.exe.addrOf j) (sized X) :=
    spans_of_allI hP.good hXI hplj.append.1 hrunj.append.1
  obtain ⟨c0, rest, hX⟩ : ∃ c0 rest, sized X = c0 :: rest := by
    cases hx : sized X with
    | nil => rw [← hXdef] at hx; simp [sized] at hx
    | cons c0 rest => exact ⟨c0, rest, rfl⟩
  have hi0 : ∃ i0, c0.directive = .instr i0 := by
    have : c0 ∈ sized X := by rw [hX]; exact List.mem_cons_self ..
    simp only [sized, List.mem_map] at this
    obtain ⟨d, hd, rfl⟩ := this
    obtain ⟨i0, hi0⟩ := hXI d hd
    exact ⟨i0, hi0⟩
  obtain ⟨i0, hi0⟩ := hi0
  have hjmp : (sized [jmpR .r11]) = [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := rfl
  rw [hjmp] at hplj hrunj
  obtain ⟨hkj, hcj⟩ := jump_at (i := _) hP.good rfl hplj hrunj
  rw [hX] at hplj hrunj hS hkj hcj
  have hlenX : j + (c0 :: rest).length = j + 1 + rest.length := by simp; omega
  rw [hlenX] at hkj hcj
  have hjex : E.I.base.canExec ⟨E.I.base.exe.addrOf (j + 1 + rest.length),
      E.I.base.exe.addrOf (j + 1 + rest.length) + .ofNat (dirSize (jmpR .r11))⟩ := by
    have := hkj.at_.exec
    rwa [← addrOf_succ_eq hcj] at this
  -- the source's step
  let xs := e.args.map a.regs
  let ρ := Mx.assignParams a.regs b'.params.reverse xs.reverse
  have htake : Mx.takeEdge a e = some (ρ, b') := by
    unfold Mx.takeEdge; rw [hb']; simp [hlen, ρ, xs]
  have hstep : Plus E.src (.run a [] (.jmp e) stk m) [] (.run { a with regs := ρ } b'.body b'.term stk m) := by
    have := Plus.step (L := E.src) (l := none) (show E.src.step _ none _ from Mx.Step.jmp (stk := stk) (m := m) htake) (Star.refl _)
    simpa using this
  -- the edge's sequence
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hrest.frameOK)
  have hlenz : ((c.params e.target).zip e.args).length = e.args.length := by
    rw [hcpar, List.length_zip, hlen, Nat.min_self]
  have hmemz : ∀ q ∈ (c.params e.target).zip e.args, q.1 ∈ b'.params ∧ q.2 ∈ e.args := by
    intro q hq; obtain ⟨q1, q2⟩ := q; rw [hcpar] at hq; exact List.of_mem_zip hq
  have hargv : ∀ v ∈ e.args, v ∈ a.fn.vregs := fun v hv =>
    vreg_of_term hbm (by rw [hterm]; exact hv)
  have hparv : ∀ v ∈ b'.params, v ∈ a.fn.vregs := fun v hv => vreg_of_param hbm' hv
  have hw := seq_edge (I := E.I.base) (F := fun _ => False) (Av := SpanAvoid E.X.volRanges) (c := c) (e := e) (xs := xs)
    (P0 := E.I.base.exe.addrOf (j + 1 + rest.length))
    (J := fun t => ∃ d, EdgePost c.toFCtx s.data d ((c.params e.target).zip e.args) xs ∧
      t = ⟨{ d with regs := d.regs.set64 .r11 (@Kraken.label! E.I.base.exe.labels (blockLabel c.o c.fi e.target)).toBitVec },
        @Kraken.label! E.I.base.exe.labels (blockLabel c.o c.fi e.target)⟩)
    (by rw [← hXdef] at hX; rw [hX]; exact hS) hjex
    (by simp [xs, hlenz])
    (fun i hi hi' => by
      rw [List.getElem_zip]
      simp only [xs, List.getElem_map]
      rw [hcfr, homeVal_iff, hsp]
      exact hhomes _ (hargv _ (List.getElem_mem _)))
    (fun q hq => ⟨homeAbove_of_safe (c := c.toFCtx) (f := a.fn) (by rw [hcfr]; rfl) (by rw [hcfr]; exact hsafe)
        (hparv _ (hmemz q hq).1),
      homeAbove_of_safe (c := c.toFCtx) (f := a.fn) (by rw [hcfr]; rfl) (by rw [hcfr]; exact hsafe)
        (hargv _ (hmemz q hq).2)⟩)
    (by
      have := locs_nodup (hP.valid.of hrest.frameOK) ((c.params e.target).zip e.args)
        (by rw [hcpar, List.map_fst_zip (by omega)]; exact hnd) (fun q hq => hparv _ (hmemz q hq).1)
      rw [hcfr]; exact this)
    (by rw [hcfr]; exact edge_fits (c := fctx E a) (f := a.fn) rfl hbm he (c.params e.target))
    (by rw [hcfr]; exact hFr) (by rw [hcfr]; exact frameAv_at hP hrest.frameOK hsp)
    (fun d hd => ⟨d, hd, rfl⟩)
  rw [← hXdef] at hX
  rw [hX] at hw
  refine Or.inr (ev_of_seqJumpA (fun h => ECtx.quiet h) hP.good c0 hi0 rest ⟨jmpR .r11, dirSize (jmpR .r11)⟩ rfl j s hplj hrunj
    (by rw [hpc]; rfl) hw ?_)
  rintro t ⟨d, hd, rfl⟩
  refine ⟨_, hstep, ?_⟩
  rw [hcfr] at hd
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hfrr : (fctx E a).fr = Frame.ofFunc a.fn (E.al a.fn) := rfl
  have L := ofFunc_layout a.fn (E.al a.fn)
  have hsz : a.frame.size = (fctx E a).fr.size := by rw [hfr, frameOf_size]; rfl
  have hspd : a.sp = a.base - a.frame.size := rfl
  have hfits := edge_fits (c := fctx E a) (f := a.fn) rfl hbm he (c.params e.target)
  rw [hlenz] at hfits
  have hsb8 := spill_below_ret (f := a.fn) (a := E.al a.fn) 0
  rw [hsp] at hd4
  have hkeep : ∀ x, ¬ (a.sp ≤ x ∧ x + (fctx E a).fr.spillBase < a.base) → byte d.dmem x = byte s.data.dmem x := by
    intro x hx
    apply hd4
    · rw [hlenz]; rw [hfrr] at hx hfits hsz ⊢; rw [L.edgeBase] at hfits ⊢; omega
    · intro q hq k hk
      have hq1 := hparv _ (hmemz q hq).1
      have hk' := spill_lt (a := E.al a.fn) hq1 hk
      have := spill_in hk'
      rw [hfrr] at hx hsz ⊢; rw [spillOff_eq]; omega
  have hMA' : MemAgree E h (Mx.accReserved E.FL ({ a with regs := ρ } : Mx.Act) stk)
      d.dmem m := by
    refine hMA.mono fun x hx => ?_
    have hr : a.reserved x = false := hhp.res_false hx
    rw [hkeep x (fun hh => by rw [reserved_low hrest.frameOK hh.1 hh.2] at hr; exact absurd hr (by simp))]
    exact hMA x hx
  have hpr := assignParams_rev a.regs b'.params xs hnd (by simp [xs, hlen])
  refine ⟨hhp.regs _, hd1.trans hdf, hMA', e.target, b', 0, hb', by simp, rfl, Nat.zero_le _, .inl ⟨?_, ?_, ?_, ?_⟩⟩
  · show @Kraken.label! E.I.base.exe.labels (blockLabel c.o c.fi e.target) = _
    rw [hco, hcfi]
    exact Kraken.Labels.label!_of_label? (hI.labels _ _ _ _ _ _ hu hf hb')
  · show ((d.regs.set64 .r11 _).get64 .rsp).toNat = a.sp
    rw [get64_set64_other _ (show Reg64.rsp ≠ Reg64.r11 by decide), hd2]; exact hsp
  · intro v hv
    refine homeIn_congr (ρ := d.regs.get64) (M := d.dmem) (fun S hS => ?_) (fun _ _ _ _ => rfl) ?_
    · have hns := hsafe v hv S hS
      exact get64_set64_other _ (fun e' => hns (by rw [e']; simp [scratch])) _
    show HomeIn (fctx E a) d.regs.get64 d.dmem a.sp v (ρ v)
    have key : HomeVal (fctx E a) d v (ρ v) := by
      by_cases hvp : v ∈ b'.params
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvp
        have hxi : i < xs.length := by simp [xs]; omega
        show HomeVal _ _ _ (Mx.assignParams a.regs b'.params.reverse xs.reverse _)
        rw [hpr.1 i hi hxi]
        have := hd6 i (by rw [hlenz]; omega) hxi
        simpa [List.getElem_zip, hcpar] using this
      · show HomeVal _ _ _ (Mx.assignParams a.regs b'.params.reverse xs.reverse _)
        rw [hpr.2 v hvp]
        refine hd5 v (a.regs v)
          (homeAbove_of_safe (c := fctx E a) (f := a.fn) rfl hsafe hv) (fun q hq heq => ?_)
          (by rw [homeVal_iff, hsp]; exact hhomes v hv)
        have hq1 := (hmemz q hq).1
        have := (hP.valid.of hrest.frameOK).inj v hv q.1 (hparv _ hq1) heq
        subst this
        exact hvp hq1
    rw [homeVal_iff, hd2, hsp] at key; exact key
  · apply Rest.withRegs ρ
    refine hrest.step hP.valid (fun y hy => hkeep y (by rw [hfrr]; omega)) (fun y hy => hkeep y ?_) (fun r hr hn => ?_)
    · obtain ⟨r, o, ho, h1, h2⟩ := hy
      have := save_at ho
      rw [hfrr] at ho ⊢; omega
    have hns := allocatable_not_scratch hr
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hns
    show (d.regs.set64 .r11 _).get64 r = _
    rw [get64_set64_other _ hns.2.2.2.2.1]
    exact hd3 r hns.1 hns.2.2.2.2.1 (fun q hq e' =>
      saved_of_home hP.valid hrest.frameOK (hparv _ (hmemz q hq).1) e' hn)

/-- **The terminator reached by the prologue or a call's continuation**:
a source state at a terminator `term` matched at an `EntryAt` or
`ContAt` position (a block with no body left, entered directly) simulates.
This is an explicit hypothesis of the terminator fields here: the code
at those positions (the prologue, the stores after a call) runs to the
terminator's body position, which is the reduction owed by the entry and
continuation simulation (not proved in this file). -/
def EntryContSim (E : ECtx) (term : Mx.Term) : Prop :=
  ∀ s ctl h a stk m l b k, a.fn.block l = some b → b.term = term → b.body.drop k = [] →
    k ≤ b.body.length → HeapOK E a stk h → s.data.df = false →
    MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m →
    OInv E.I (.run s ctl h) → (EntryAt E s a l k stk ctl ∨ ContAt E s a l k stk ctl) →
    SimAtI E (.run s ctl h) (.run a [] term stk m)

theorem drop_eq_nil_len {α} {xs : List α} {k : Nat} (h : xs.drop k = []) (hk : k ≤ xs.length) :
    k = xs.length := by
  have := congrArg List.length h; simp at this; omega

/-- **The `jmp` field of `EmitSim`**. -/
theorem emitSim_jmp {E : ECtx} (hP : Placed E) (hI : TermInv E)
    (hEC : ∀ e, EntryContSim E (.jmp e)) :
    ∀ s ctl h a e stk m,
      OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] (.jmp e) stk m) →
      SimAtI E (.run s ctl h) (.run a [] (.jmp e) stk m) := by
  intro s ctl h a e stk m hi hm
  obtain ⟨hhp, hdf, hMA, l, b, k, hb, hcode, hterm, hk, hpos⟩ := hm
  rcases hpos with hbody | hec
  · have hkl := drop_eq_nil_len hcode.symm hk
    subst hkl
    exact (simAt_jmp_body hP hI hhp hdf hMA hb hterm.symm hbody hi.1).toI
  · exact hEC e s ctl h a stk m l b k hb hterm.symm hcode.symm hk hhp hdf hMA hi hec

/-! ## `trap` -/

/-- **`trap` at the terminator's body position**: the `ud2` there raises
the invalid-opcode exception, the open process's trap, and the source
traps (`Mx.Step.trap`). -/
theorem simAt_trap_body {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl}
    {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label}
    {b : Mx.Block} (hb : a.fn.block l = some b) (hterm : b.term = .trap)
    (hbody : BodyAt E s a l b.body.length stk ctl) :
    SimAt E (.run s ctl h) (.run a [] .trap stk m) := by
  obtain ⟨hpc, -, -, hrest⟩ := hbody
  obtain ⟨⟨un, hu, hfm⟩, -, -⟩ := hrest.frameOK
  have hf := fidx_at hu hfm
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb hrest.envForeign b.body.length
  rw [List.drop_length, bodyFrom_nil, List.nil_append, hterm] at hpl hrun
  have hterm' : ((ectxOf E a.unit (fidx E a) a.fn).term (2 * (blocksBefore l a.fn.blocks).length) .trap).1 =
      [i64 (w := .W64) .ud2] := rfl
  have hud : sized [i64 (w := .W64) .ud2] = [⟨i64 (w := .W64) .ud2, dirSize (i64 (w := .W64) .ud2)⟩] := rfl
  rw [hterm', sized_append, hud] at hpl hrun
  obtain ⟨hk, -⟩ := jump_at (pre := []) (i := _) hP.good rfl hpl.append.1 hrun.append.1
  simp only [List.length_nil, Nat.add_zero] at hk
  generalize E.pl.body a.unit (fidx E a) l b.body.length = j at hpc hk
  have hpc' : s.pc = E.I.base.exe.addrOf j := hpc
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step E.I.base.exe s .done =
      .require_exec_access ⟨s.pc, E.I.base.exe.addrOf (j + 1)⟩ (fun _ => .invalid_opcode) := by
    rw [step_at hP.good hc hz s hpc', hi]; rfl
  have hours : Open.OurCode E.I s.pc := hpc' ▸ hk.ours
  have hnr : ¬ Open.InnerRet ctl s.pc := hpc' ▸ hk.notRet
  have hx : (E.I.base.perms s.data.dmem).exec ⟨s.pc, E.I.base.exe.addrOf (j + 1)⟩ := by
    rw [hpc']; exact hk.at_.exec
  have hout : ∀ o, Out (E.I.base.perms s.data.dmem) (Executable.step E.I.base.exe s .done) o →
      o = .fault .invalidOpcode := by
    intro o ho
    rw [hstep] at ho
    cases ho with
    | execOk _ h' => cases h'; rfl
    | execBad h' => exact absurd hx h'
  have hO : Out (E.I.base.perms s.data.dmem) (Executable.step E.I.base.exe s .done) (.fault .invalidOpcode) := by
    rw [hstep]; exact .execOk hx .invalidOpcode
  have hsz : Fetch E.I.base s.pc := hpc' ▸ fetch_at hP.good hk.at_
  have hsrc : Plus E.src (.run a [] .trap stk m) [] .trapped := by
    simpa using Plus.step (L := E.src) (l := none) (show E.src.step _ none _ from Mx.Step.trap) (Star.refl _)
  obtain ⟨accs, hOA⟩ := hO.outA
  refine .inr ⟨1, fun hf => by simp [ECtx.tgt, Open.lts] at hf,
    fun _ => .inl ⟨_, _, Open.Step.trap hours hnr hsz hOA⟩, fun l t' hst => ?_⟩
  change Open.Step E.I _ _ _ at hst
  cases hst with
  | exec _ _ _ ho => cases hout _ ho.out
  | guard _ _ _ ho hg => cases hout _ ho.out; simp [GuardFault] at hg
  | trap _ _ _ ho =>
    have hA : AccA (E.I.base.perms s.data.dmem) (SpanAvoid E.X.volRanges) (Executable.step E.I.base.exe s .done) := by
      rw [hstep]; simp only [AccA]; exact fun _ => trivial
    exact .inl ⟨[], _, ECtx.quiet (memLabel_quietIn _ _ _ (AccA.out hA ho)), hsrc, trivial⟩
  | hwFault _ _ _ ho _ hne => cases hout _ ho.out; exact absurd rfl hne
  | unimpl _ _ _ ho => cases hout _ ho.out
  | callOut h1 => exact absurd hours h1
  | retOut h1 => exact absurd ⟨_, _, _, rfl, h1⟩ hnr

/-! ## `br` -/

/-- A branch whose operand reads `wrong` goes wrong silently (`brWrong`). -/
theorem simAt_br_wrong {E : ECtx} {t : Open.OState} {a : Mx.Act} {w : Bits} {c : Mx.Cond} {x : Mx.VReg}
    {y : Mx.Opnd} {e₁ e₂ : Mx.Edge} {stk : List Mx.Frame} {m : Mx.FMem}
    (hw : Mx.readOp E.FL (Mx.ordReserved E.FL a stk) a m w y = .wrong) :
    SimAt E t (.run a [] (.br w c x y e₁ e₂) stk m) := by
  have hs : E.src.step (.run a [] (.br w c x y e₁ e₂) stk m) none .wrong := Mx.Step.brWrong hw
  have := Star.step hs (Star.refl (L := E.src) .wrong)
  exact .inl ⟨.wrong, by simpa using this, .inl trivial⟩

/-- **The `br` field of `EmitSim`**, from its case with the operand
readable (`hok`: the branch sequence, the selected edge's trampoline when
it has arguments, to the target block); the operand reading `wrong` is
`brWrong`. The operand never reads `stuck` (`hnst`). -/
theorem emitSim_br {E : ECtx} (hP : Placed E)
    (hnst : ∀ s ctl h a w c x y e₁ e₂ stk m,
      Match E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) →
      Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m w y ≠ .stuck)
    (hok : ∀ s ctl h a w c x y e₁ e₂ stk m v,
      Match E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) →
      Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m w y = .ok v →
      SimAt E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m)) :
    ∀ s ctl h a w c x y e₁ e₂ stk m,
      Match E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) →
      SimAt E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) := by
  intro s ctl h a w c x y e₁ e₂ stk m hm
  cases hr : Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m w y with
  | ok v => exact hok s ctl h a w c x y e₁ e₂ stk m v hm hr
  | wrong => exact simAt_br_wrong (readOp_ord_wrong hr)
  | stuck => exact absurd hr (hnst s ctl h a w c x y e₁ e₂ stk m hm)

end VerifiedCC.Proof.Emit
