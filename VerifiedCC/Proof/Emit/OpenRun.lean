/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Place
import VerifiedCC.Proof.Emit.Correct

/-!
# Emission proof toolkit: runs of the open process

`Reach` and `reach_of_seqWp` (Exec.lean, Place.lean) run over
`X64.Step`. The open process (`Open.lts`) steps a running state with
`Open.Step.exec`/`guard`/`hwFault`/`unimpl` exactly as `X64.Step` does,
when the program counter is in our code and not the innermost call in's
return address. Those steps are labelled by their data accesses
(`Open.memLabel`): none, or a memory event (`Quiet`), which the boundary
relation of the emission proof matches to no source event when it has no
volatile range (`quiet_lblBy`, `Placed.quietVol`). This file states the open-process runs
(`OReach`), lifts placed straight-line code to them (`oreach_of_seqWp`,
`oreach_jump`), and turns a run whose end states complete a source step
into the `Ev` of `Correct.lean` (`ev_of_oreach`).

An `OReach` run never reaches `failHw` or `unsupported` (those have no
step and are not final, so `Ev` cannot hold at them): every fault of its
instructions is a guard fault of a stack instruction, which the open
process makes its permitted `fault`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64

/-- A label of an instruction of our code: none, or its data accesses. -/
def Quiet : Option Abi.X64Event → Prop
  | none => True
  | some (.mem _ _) => True
  | some _ => False

theorem memLabel_quiet (I : Open.Image) (s : MachineState) (m' : Option DataMem) (accs : List DataAccess) :
    Quiet (Open.memLabel I s m' accs) := by
  cases accs <;> trivial

/-- An instruction's accesses perform no volatile event of a context with
no volatile range: each is skipped. -/
theorem accsMatch_nil {X : Abi.Ctx} (hX : X.volRanges = []) (x : Bool) :
    ∀ accs, Abi.AccsMatch X x accs []
  | [] => .nil
  | _ :: as => .skip (fun ⟨r, hr, _⟩ => by rw [hX] at hr; cases hr) (accsMatch_nil hX x as)

/-- **A quiet label matches the empty block**, in a context with no
volatile range. -/
theorem quiet_lblBy {X : Abi.Ctx} (hX : X.volRanges = []) : ∀ {l : Option Abi.X64Event}, Quiet l →
    LblBy (Abi.EvMatch X) l []
  | none, _ => rfl
  | some (.mem x accs), _ => .mem (accsMatch_nil hX x accs)

/-- The emission proof's relation matches every quiet label to the empty
block, when its context has no volatile range (`Placed.quietVol`, issue
#998). -/
theorem ECtx.quiet {E : ECtx} (hX : E.X.volRanges = []) {l : Option Abi.X64Event} (h : Quiet l) :
    LblBy E.EM l [] := quiet_lblBy hX h

/-- Runs of the open process from a running state with the boundary's
`ctl` and heap `h` fixed: every step is quiet, to the permitted fault or
to a running state with the same `ctl` and `h`, a step exists, and `Q`
holds within `n` steps. -/
inductive OReach (I : Open.Image) (ctl : List Open.Ctl) (h : Open.Heap) (Q : MachineState → Prop) :
    Nat → MachineState → Prop
  | done {n s} : Q s → OReach I ctl h Q n s
  | step {n s} : (∀ l t', Open.Step I (.run s ctl h) l t' → Quiet l ∧
      (t' = .fault ∨ ∃ s', t' = .run s' ctl h)) →
      (∀ l s', Open.Step I (.run s ctl h) l (.run s' ctl h) → OReach I ctl h Q n s') →
      (∃ l t', Open.Step I (.run s ctl h) l t') → OReach I ctl h Q (n + 1) s

variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}

theorem OReach.mono {Q Q' : MachineState → Prop} (hQ : ∀ s, Q s → Q' s) :
    ∀ {n m : Nat}, n ≤ m → ∀ {s : MachineState}, OReach I ctl h Q n s → OReach I ctl h Q' m s
  | _, _, _, _, .done hq => .done (hQ _ hq)
  | n + 1, m, hnm, s, .step h₁ h₂ h₃ => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .step h₁ (fun l s' hs => (h₂ l s' hs).mono hQ (by omega)) h₃

theorem OReach.trans {Q R : MachineState → Prop} :
    ∀ {n m : Nat} {s : MachineState}, OReach I ctl h Q n s → (∀ t, Q t → OReach I ctl h R m t) →
      OReach I ctl h R (n + m) s
  | n, m, _, .done hq, hk => (hk _ hq).mono (fun _ h => h) (by omega)
  | _, m, _, .step (n := n) h₁ h₂ h₃, hk => by
    rw [show n + 1 + m = n + m + 1 by omega]
    exact .step h₁ (fun l s' hs => (h₂ l s' hs).trans hk) h₃

/-- The open process's steps at an address of our code that is not the
innermost call in's return address are its machine steps (as
`steps_all`), with quiet labels. -/
theorem open_steps_all {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineState}
    (hours : Open.OurCode I s.pc) (hnr : ¬ Open.InnerRet ctl s.pc)
    (hw : WpF I.base s.data.dmem F Q (Executable.step I.base.exe s .done)) :
    ∀ l t', Open.Step I (.run s ctl h) l t' → Quiet l ∧ (t' = .fault ∨
      (∃ f, F f ∧ ¬ (GuardFault I.base s.data.dmem f ∧ StackFaultAt I.base s.pc s.data.regs f) ∧
        t' = .failHw s f) ∨
      ∃ s', t' = .run s' ctl h ∧ Q s') := by
  intro l t' hs
  cases hs with
  | exec _ _ _ ho => exact ⟨memLabel_quiet .., Or.inr (Or.inr ⟨_, rfl, (WpF.out hw ho.out).1 _ rfl⟩)⟩
  | guard => exact ⟨memLabel_quiet .., Or.inl rfl⟩
  | hwFault _ _ _ ho hn => exact ⟨memLabel_quiet .., Or.inr (Or.inl ⟨_, (WpF.out hw ho.out).2.1 _ rfl, hn, rfl⟩)⟩
  | unimpl _ _ _ ho => exact absurd rfl ((WpF.out hw ho.out).2.2 _)
  | trap _ _ _ ho => exact absurd rfl (WpF.ne_invalidOpcode hw ho.out)
  | callOut h1 => exact absurd hours h1
  | retOut h1 => exact absurd ⟨_, _, _, rfl, h1⟩ hnr

/-- The `k`-th directive is the instruction `i`, placed and runnable
(`InstrAt` of the base image), at an address of our code that is not the
innermost call in's return address under `ctl`. -/
structure OInstrAt (I : Open.Image) (ctl : List Open.Ctl) (k : Nat) (i : Instr) : Prop where
  at_ : InstrAt I.base k i
  ours : Open.OurCode I (I.base.exe.addrOf k)
  notRet : ¬ Open.InnerRet ctl (I.base.exe.addrOf k)

/-- **One instruction of the open process**, through its effect tree:
faults of the effect tree (`F`) must be guard faults of a stack
instruction. -/
theorem OReach.instr {Q : MachineState → Prop} {n k : Nat} {i : Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : s.pc = I.base.exe.addrOf k)
    (hF : ∀ f, F f → GuardFault I.base s.data.dmem f ∧ StackInstr i)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base s.data.dmem F (OReach I ctl h Q n)
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    OReach I ctl h Q (n + 1) s := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe s .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  have hours : Open.OurCode I s.pc := hpc ▸ hk.ours
  have hnr : ¬ Open.InnerRet ctl s.pc := hpc ▸ hk.notRet
  have hst (hs : StackInstr i) : StackAccessAt I.base s.pc := hpc ▸ stackAccess_at hG hk.at_ hs
  refine .step (fun l t' ht => ?_) (fun l s' ht => ?_) ?_
  · obtain ⟨hl, h'⟩ := open_steps_all hours hnr hw l t' ht
    refine ⟨hl, ?_⟩
    rcases h' with h' | ⟨f, hf, hn, rfl⟩ | ⟨s', h1, _⟩
    · exact Or.inl h'
    · exact absurd ⟨(hF f hf).1, (hst (hF f hf).2).fault _ _⟩ hn
    · exact Or.inr ⟨s', h1⟩
  · obtain ⟨-, h'⟩ := open_steps_all (h := h) hours hnr hw l _ ht
    rcases h' with h' | ⟨_, _, _, h'⟩ | ⟨s'', h1, h2⟩
    · cases h'
    · cases h'
    · cases h1; exact h2
  · obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
    obtain ⟨accs, ho⟩ := ho.outA
    have hsz : Fetch I.base s.pc := hpc ▸ fetch_at hG hk.at_
    have := WpF.out hw ho.out
    match o, this with
    | .next s', _ => exact ⟨_, _, .exec hours hnr hsz ho⟩
    | .fault f, h' =>
      exact ⟨_, _, .guard hours hnr hsz ho (hF f (h'.2.1 f rfl)).1 ((hst (hF f (h'.2.1 f rfl)).2).fault _ _)⟩
    | .unimplemented m, h' => exact absurd rfl (h'.2.2 m)

/-- Every directive of the placed code is an instruction meeting
`OInstrAt` under `ctl`, or has size zero. -/
def ORunnable (I : Open.Image) (ctl : List Open.Ctl) (j : Nat) (code : List (Kraken.Sized Directive)) : Prop :=
  ∀ m, ∀ c, m < code.length → code[m]? = some c →
    (∃ i, c.directive = .instr i ∧ OInstrAt I ctl (j + m) i) ∨ c.size = 0

theorem ORunnable.cons {j : Nat} {c : Kraken.Sized Directive} {cs : List (Kraken.Sized Directive)}
    (hr : ORunnable I ctl j (c :: cs)) :
    ((∃ i, c.directive = .instr i ∧ OInstrAt I ctl j i) ∨ c.size = 0) ∧ ORunnable I ctl (j + 1) cs :=
  ⟨by simpa using hr 0 c (by simp) rfl, fun m c' hm hc' => by
    have := hr (m + 1) c' (by simp; omega) (by simpa using hc')
    rwa [show j + (m + 1) = j + 1 + m by omega] at this⟩

theorem ORunnable.append {j : Nat} {a b : List (Kraken.Sized Directive)} (hr : ORunnable I ctl j (a ++ b)) :
    ORunnable I ctl j a ∧ ORunnable I ctl (j + a.length) b :=
  ⟨fun m c hm hc => hr m c (by simp; omega) (by rw [List.getElem?_append_left hm]; exact hc),
   fun m c hm hc => by
    have := hr (a.length + m) c (by simp; omega) (by rw [List.getElem?_append_right (by omega)]; simpa using hc)
    rwa [show j + (a.length + m) = j + a.length + m by omega] at this⟩

/-- **Placed straight-line code runs in the open process**, fault-free
(`F` empty), from `addrOf j` to `addrOf (j + code.length)`. -/
theorem oreach_of_seqWp {ctl : List Open.Ctl} {h : Open.Heap} {Q : MachineData → Prop} (hG : ExeGood I.base) :
    ∀ (code : List (Kraken.Sized Directive)) (j : Nat) (s : MachineState),
      PlacedAt I.base j code → ORunnable I ctl j code → s.pc = I.base.exe.addrOf j →
      SeqWp I.base (fun _ => False) Q (I.base.exe.addrOf j) code s.data →
      OReach I ctl h (fun t => t.pc = I.base.exe.addrOf (j + code.length) ∧ Q t.data) code.length s
  | [], j, s, _, _, hpc, hq => .done ⟨by simpa using hpc, hq⟩
  | c :: cs, j, s, hP, hR, hpc, hq => by
    obtain ⟨hc, hP'⟩ := hP.cons
    obtain ⟨hk, hR'⟩ := hR.cons
    have hnext := addrOf_succ_eq hc
    have ih := oreach_of_seqWp (ctl := ctl) (h := h) (Q := Q) hG cs (j + 1)
    rw [show j + (c :: cs).length = j + 1 + cs.length by simp; omega]
    simp only [SeqWp, Step1] at hq
    rw [hnext] at hq
    rcases hk with ⟨i, hi, hk⟩ | hz
    · rw [List.length_cons]
      refine OReach.instr (F := fun _ => False) hG hk hpc (fun f hf => hf.elim) ?_
      rw [← hi, hpc]
      exact WpF.mono (fun t ht => ih t hP' hR' ht.1 ht.2) hq
    · have hm : c ∈ I.base.exe.program := List.mem_of_getElem? hc
      have hinert := hG.inert c hm hz
      rw [hinert] at hq
      simp only [WpF] at hq
      have hpc' : s.pc = I.base.exe.addrOf (j + 1) := by rw [hpc, ← hnext, hz]; simp
      exact (ih s hP' hR' hpc' hq.2).mono (fun _ h => h) (by simp)

/-- Placed runnable code of sized directives spans executable memory
from its start. -/
theorem spans_of_placed {ctl : List Open.Ctl} :
    ∀ (code : List (Kraken.Sized Directive)) (j : Nat), PlacedAt I.base j code → ORunnable I ctl j code →
      (∀ c ∈ code, 0 < c.size) → Spans I.base (I.base.exe.addrOf j) code
  | [], _, _, _, _ => trivial
  | c :: cs, j, hP, hR, hpos => by
    obtain ⟨hc, hP'⟩ := hP.cons
    obtain ⟨hk, hR'⟩ := hR.cons
    refine ⟨?_, ?_⟩
    · rcases hk with ⟨i, -, hk⟩ | hz
      · rw [addrOf_succ_eq hc]; exact hk.at_.exec
      · exact absurd hz (Nat.pos_iff_ne_zero.mp (hpos c (List.mem_cons_self ..)))
    · rw [addrOf_succ_eq hc]
      exact spans_of_placed cs (j + 1) hP' hR' (fun c' hc' => hpos c' (List.mem_cons_of_mem _ hc'))

/-! ### Runs that complete a source step -/

section Ev

variable {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop}
  {s₀ : σ}

/-- A run of the open process whose end states (`Q`) complete the
source step from `s₀` (silently, to a state they match) is `Ev` of the
running state it starts from, unless it starts in `Q`, for a relation
`EM` that matches the quiet labels to the empty block. -/
theorem ev_of_oreach (hq : ∀ {l}, Quiet l → LblBy EM l []) {Q : MachineState → Prop}
    (hQ : ∀ t, Q t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') :
    ∀ {n : Nat} {t : MachineState}, OReach I ctl h Q n t → Q t ∨ Ev EM (Open.lts I) S M s₀ n (.run t ctl h)
  | _, _, .done hq => .inl hq
  | _, t, .step (n := n) h₁ h₂ h₃ => by
    refine .inr ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hs => ?_⟩
    · obtain ⟨l, t', ht'⟩ := h₃; exact ⟨l, t', ht'⟩
    · obtain ⟨hl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨hq hl, .inl trivial⟩
      · rcases ev_of_oreach hq hQ (h₂ l s' hs) with hq' | he
        · obtain ⟨s'', hp, hm⟩ := hQ s' hq'
          exact .inl ⟨[], s'', hq hl, hp, hm⟩
        · exact .inr ⟨hq hl, .inr he⟩

/-- A run of at least one step that completes the source step. -/
theorem ev_of_oreach_succ (hq' : ∀ {l}, Quiet l → LblBy EM l []) {Q : MachineState → Prop} {n : Nat}
    {t : MachineState}
    (hQ : ∀ t, Q t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') (hnq : ¬ Q t)
    (hr : OReach I ctl h Q n t) : ∃ n, Ev EM (Open.lts I) S M s₀ n (.run t ctl h) := by
  rcases ev_of_oreach hq' hQ hr with hq | he
  · exact absurd hq hnq
  · exact ⟨n, he⟩

/-- **Placed code that starts with an instruction completes a source
step**: the run of `oreach_of_seqWp` takes at least one step, so its
completion is the `Ev` of the start state. -/
theorem ev_of_seqWp (hq : ∀ {l}, Quiet l → LblBy EM l []) {Q : MachineData → Prop} (hG : ExeGood I.base)
    {code : List (Kraken.Sized Directive)}
    {j : Nat} {s : MachineState} (hP : PlacedAt I.base j code) (hR : ORunnable I ctl j code)
    (hne : ∃ c i, code[0]? = some c ∧ c.directive = .instr i)
    (hpc : s.pc = I.base.exe.addrOf j) (hw : SeqWp I.base (fun _ => False) Q (I.base.exe.addrOf j) code s.data)
    (hQ : ∀ t, t.pc = I.base.exe.addrOf (j + code.length) → Q t.data →
      ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') :
    ∃ n, Ev EM (Open.lts I) S M s₀ n (.run s ctl h) := by
  obtain ⟨c, i, hc0, hci⟩ := hne
  have hlen : 0 < code.length := by
    rcases code with _ | ⟨c', cs⟩
    · simp at hc0
    · simp
  have hcj : I.base.exe.program[j]? = some c := by
    have := hP 0 hlen; rw [Nat.add_zero] at this; rw [this, hc0]
  have hsz : 0 < c.size := hG.instrSized c (List.mem_of_getElem? hcj) i hci
  refine ev_of_oreach_succ hq (fun t ht => hQ t ht.1 ht.2) ?_ (oreach_of_seqWp hG code j s hP hR hpc hw)
  rintro ⟨hp, -⟩
  exact addrOf_lt_ne hG.ov (show j < j + code.length by omega) hcj hsz (hpc.symm.trans hp)

end Ev

end VerifiedCC.Proof.Emit
