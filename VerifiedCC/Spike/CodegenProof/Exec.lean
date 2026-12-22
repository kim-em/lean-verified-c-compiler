/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Layout
import VerifiedCC.Spike.CodegenProof.Instr

/-!
# Codegen proof: running straight-line code

`Reach I ctl stk Q n s`: every execution of the open process from `run s
ctl` takes silent steps through states `run · ctl`, faults in the guard
or reaches a state in `Q`, within `n` steps; while it has not reached `Q`
it can step, unless `stk` (the source is stuck) holds. Only when `stk`
holds may it fail (`XState.Failed`: a hardware fault that is not a
permitted stack exhaustion, or an unsupported instruction). The instruction
lemmas below build it backwards, one instruction at a time.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- The `k`-th directive lies inside one code range, its extent computed
on natural numbers (as `Fetch` requires). -/
def InCode (I : Image) (prog : Program) [l : WellFormedLayout prog] (k : Nat) : Prop :=
  ∃ r ∈ I.code, r.1 ≤ (prog.toExecutable.addrOf k).toBitVec.toNat ∧
    (prog.toExecutable.addrOf k).toBitVec.toNat + l.size k ≤ r.2

/-- At the address of an instruction inside the code, the image's
directives may be fetched. The directives before the instruction at its
address are laid out with size zero, so (by Kraken's layout sizes, the
size of a `byteArray` its length and of a `word` its width) they are
inert (`inert_of_size_zero`). -/
theorem fetch_at {I : Image} {prog : Program} [l : WellFormedLayout prog] (hexe : I.exe = prog.toExecutable)
    {k : Nat} {i : Instr} (hd : prog[k]? = some (.instr i)) (hz : 0 < l.size k) (hr : InCode I prog k) :
    Fetch I (prog.toExecutable.addrOf k) := by
  rw [Fetch, hexe]
  obtain ⟨pre, hpre, hzpre⟩ := Kraken.Program.directivesAtAddress_addrOf prog hd hz
  refine ⟨⟨_, by rw [hpre]; exact List.mem_append_right _ (List.mem_singleton_self _), ⟨i, rfl⟩, hz⟩,
    fun c hc _ hi => instrs_sized_at hd hz hc hi, fun c hc hni => ?_,
    fun c hc => ?_⟩
  rotate_left
  · obtain ⟨r, hrm, h1, h2⟩ := hr
    exact ⟨r, hrm, h1, Nat.le_trans (Nat.add_le_add_left (size_le_at hd hz hc) _) h2⟩
  rcases List.mem_append.mp (hpre ▸ hc) with hc' | hc'
  · obtain ⟨m, d, hm, rfl, hmz⟩ := Kraken.Program.mem_of_zeroSizePrefix hpre hzpre hc'
    exact fun s p next jmp => @inert_of_size_zero _ _ I.exe.labels I.exe.resolver _ _ hm hmz s p next jmp
  · rw [List.mem_singleton] at hc'; subst hc'; exact absurd rfl (hni i)

/-- The image is the laid-out program; every instruction lies inside the
code, may execute and is not intercepted by the boundary. -/
structure Good (I : Image) (prog : Program) [l : WellFormedLayout prog] : Prop where
  exe : I.exe = prog.toExecutable
  inCode : ∀ k, k < prog.length → InCode I prog k
  exec : ∀ k, k < prog.length →
    I.canExec ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf k + .ofNat (l.size k)⟩
  plain : ∀ k i, prog[k]? = some (.instr i) → ¬ Intercepted I (prog.toExecutable.addrOf k)
  /-- The spike's images have no read-only data (milestone 3's
  `Image.readOnly`). -/
  ro : I.readOnly = []

/-- `code` sits in `prog` from index `j`. -/
def At (prog : Program) (j : Nat) (code : List Directive) : Prop :=
  ∀ i (h : i < code.length), prog[j + i]? = some code[i]

theorem At.nil {prog : Program} {j : Nat} : At prog j [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem At.append {prog : Program} {j : Nat} {a b : List Directive} :
    At prog j (a ++ b) ↔ At prog j a ∧ At prog (j + a.length) b := by
  constructor
  · intro h
    refine ⟨fun i hi => by have := h i (by simp; omega); rwa [List.getElem_append_left hi] at this,
      fun i hi => ?_⟩
    have := h (a.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa [Nat.add_assoc] using this
  · intro ⟨ha, hb⟩ i hi
    by_cases hia : i < a.length
    · rw [List.getElem_append_left hia]; exact ha i hia
    · rw [List.getElem_append_right (by omega)]
      have := hb (i - a.length) (by simp at hi; omega)
      rwa [show j + a.length + (i - a.length) = j + i by omega] at this

theorem At.cons {prog : Program} {j : Nat} {d : Directive} {cs : List Directive} :
    At prog j (d :: cs) ↔ prog[j]? = some d ∧ At prog (j + 1) cs := by
  have := @At.append prog j [d] cs
  simp only [List.cons_append, List.nil_append, List.length_singleton] at this
  rw [this]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), h2⟩
  · intro ⟨h1, h2⟩; exact ⟨fun i hi => by simp at hi; subst hi; simpa using h1, h2⟩

theorem At.lt {prog : Program} {j : Nat} {code : List Directive} (h : At prog j code) (hne : code ≠ []) :
    j + code.length ≤ prog.length := by
  have := h (code.length - 1) (by cases code <;> simp_all)
  have : j + (code.length - 1) < prog.length := Classical.byContradiction fun hc => by
    rw [List.getElem?_eq_none (by omega)] at this; cases this
  have : code.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
  omega

inductive Reach (I : Image) (ctl : List Ctl) (stk : Prop) (Q : MachineState → Prop) : Nat → MachineState → Prop
  | done {n s} : Q s → Reach I ctl stk Q n s
  | step {n s} : (∀ l t', X64.Step I (.run s ctl) l t' → l = none ∧
      (t' = .fault ∨ (t'.Failed ∧ stk) ∨ ∃ s', t' = XState.run s' ctl)) →
      (∀ s', X64.Step I (.run s ctl) none (.run s' ctl) → Reach I ctl stk Q n s') →
      ((∃ t', X64.Step I (.run s ctl) none t') ∨ stk) → Reach I ctl stk Q (n + 1) s

variable {I : Image} {ctl : List Ctl} {stk : Prop}

theorem Reach.mono {Q Q' : MachineState → Prop} (hQ : ∀ s, Q s → Q' s) {n m : Nat} (hnm : n ≤ m) {s : MachineState}
    (h : Reach I ctl stk Q n s) : Reach I ctl stk Q' m s := by
  induction h generalizing m with
  | done hq => exact .done (hQ _ hq)
  | @step n s h₁ h₂ h₃ ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .step h₁ (fun s' ht => ih s' ht (by omega)) h₃

theorem Reach.trans {Q R : MachineState → Prop} {n m : Nat} {s : MachineState}
    (h : Reach I ctl stk Q n s) (hR : ∀ s', Q s' → Reach I ctl stk R m s') : Reach I ctl stk R (n + m) s := by
  induction h with
  | done hq => exact (hR _ hq).mono (fun _ h => h) (by omega)
  | @step n s h₁ h₂ h₃ ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact .step h₁ (fun s' ht => ih s' ht) h₃

/-- A run that takes at least one step: the `step` case of `Reach`. -/
def Reach1 (I : Image) (ctl : List Ctl) (stk : Prop) (Q : MachineState → Prop) (n : Nat) (s : MachineState) : Prop :=
  (∀ l t', X64.Step I (.run s ctl) l t' → l = none ∧
      (t' = .fault ∨ (t'.Failed ∧ stk) ∨ ∃ s', t' = XState.run s' ctl)) ∧
  (∀ s', X64.Step I (.run s ctl) none (.run s' ctl) → Reach I ctl stk Q n s') ∧
  ((∃ t', X64.Step I (.run s ctl) none t') ∨ stk)

theorem Reach1.reach {Q : MachineState → Prop} {n : Nat} {s : MachineState} (h : Reach1 I ctl stk Q n s) :
    Reach I ctl stk Q (n + 1) s := .step h.1 h.2.1 h.2.2

theorem Reach1.mono {Q Q' : MachineState → Prop} (hQ : ∀ s, Q s → Q' s) {n m : Nat} (hnm : n ≤ m)
    {s : MachineState} (h : Reach1 I ctl stk Q n s) : Reach1 I ctl stk Q' m s :=
  ⟨h.1, fun s' ht => (h.2.1 s' ht).mono hQ hnm, h.2.2⟩

theorem Reach1.trans {Q R : MachineState → Prop} {n m : Nat} {s : MachineState}
    (h : Reach1 I ctl stk Q n s) (hR : ∀ s', Q s' → Reach I ctl stk R m s') : Reach1 I ctl stk R (n + m) s :=
  ⟨h.1, fun s' ht => (h.2.1 s' ht).trans hR, h.2.2⟩

/-- A run followed by a strict run is strict. -/
theorem Reach.then1 {Q R : MachineState → Prop} {n m : Nat} {s : MachineState}
    (h : Reach I ctl stk Q n s) (hR : ∀ s', Q s' → Reach1 I ctl stk R m s') : Reach1 I ctl stk R (n + m) s := by
  cases h with
  | done hq => exact (hR _ hq).mono (fun _ h => h) (by omega)
  | @step n _ h₁ h₂ h₃ =>
    have := (Reach1.trans (R := R) (m := m + 1) ⟨h₁, h₂, h₃⟩ fun s' hq => (hR s' hq).reach)
    exact this.mono (fun _ h => h) (by omega)

variable {prog : Program} [l : WellFormedLayout prog]

theorem next_pc {k : Nat} {d : Directive} (hk : prog[k]? = some d) :
    prog.toExecutable.addrOf k + .ofNat (l.size k) = prog.toExecutable.addrOf (k + 1) := by
  have hc : prog.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hk]
  rw [prog.toExecutable.addrOf_succ hc]

theorem label_pc {k : Nat} {lb : String} (hk : prog[k]? = some (.label lb)) :
    prog.toExecutable.addrOf (k + 1) = prog.toExecutable.addrOf k := by
  rw [← next_pc hk]
  have : l.size k = 0 := by simp [Kraken.Layout.size, hk]
  rw [this]; simp

theorem size_pos {k : Nat} {i : Instr} (hk : prog[k]? = some (.instr i)) : 0 < l.size k := by
  simp only [Kraken.Layout.size, hk]; exact l.instrSize_pos k

omit l in
theorem lt_length {k : Nat} {d : Directive} (hk : prog[k]? = some d) : k < prog.length :=
  Classical.byContradiction fun h => by rw [List.getElem?_eq_none (by omega)] at hk; cases hk

/-- One instruction, through its effect tree (a strict run). -/
theorem Reach.instr1 {Q : MachineState → Prop} {n k : Nat} {i : Instr} {s : MachineState} {F : Fault → Prop}
    (hG : Good I prog) (hk : prog[k]? = some (.instr i)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hF : (∀ f, F f → GuardFault I s.data.dmem f ∧ StackInstr i) ∨ stk)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem F (Reach I ctl stk Q n)
        (Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    Reach1 I ctl stk Q n s := by
  have hstep : Executable.step I.exe s .done = (letI := prog.toExecutable.labels
      Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
        (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [hG.exe, step_at hk (size_pos hk) s hpc, hpc, next_pc hk]
  rw [← hstep] at hw
  have hni : ¬ Intercepted I s.pc := hpc ▸ hG.plain k i hk
  refine ⟨fun l t' ht => ?_, fun s' ht => ?_, ?_⟩
  · obtain ⟨hl, h⟩ := steps_all hni hw l t' ht
    refine ⟨hl, ?_⟩
    rcases h with h | ⟨f, hf, hn, rfl⟩ | ⟨s', h1, _⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨trivial, ?_⟩)
      rcases hF with hF | hF
      · refine absurd ⟨(hF f hf).1, ?_⟩ hn
        refine StackAccessAt.fault (fun c hc i' hi => ?_) _ _
        rw [hG.exe, hpc] at hc; rw [instrs_at hk (size_pos hk) hc hi]; exact (hF f hf).2
      · exact hF
    · exact Or.inr (Or.inr ⟨s', h1⟩)
  · obtain ⟨-, h⟩ := steps_all hni hw none _ ht
    rcases h with h | ⟨_, _, _, h⟩ | ⟨s'', h1, h2⟩
    · cases h
    · cases h
    · cases h1; exact h2
  rcases hF with hF | hF
  · refine Or.inl ?_
    obtain ⟨o, ho⟩ := Out.exists (I.perms s.data.dmem) (Executable.step I.exe s .done)
    have hsz : Fetch I s.pc := hpc ▸ fetch_at hG.exe hk (size_pos hk) (hG.inCode k (lt_length hk))
    have := WpF.out hw ho
    match o, this with
    | .next s', _ => exact ⟨_, .exec hni hsz ho⟩
    | .fault f, h =>
      have hst : StackAccessAt I s.pc := fun c hc i' hi => by
        rw [hG.exe, hpc] at hc; rw [instrs_at hk (size_pos hk) hc hi]; exact (hF f (h.2.1 f rfl)).2
      exact ⟨_, .guard hni hsz ho (hF f (h.2.1 f rfl)).1 (hst.fault _ _)⟩
    | .unimplemented m, h => exact absurd rfl (h.2.2 m)
  · exact Or.inr hF

/-- One instruction, through its effect tree. -/
theorem Reach.instr {Q : MachineState → Prop} {n k : Nat} {i : Instr} {s : MachineState} {F : Fault → Prop}
    (hG : Good I prog) (hk : prog[k]? = some (.instr i)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hF : (∀ f, F f → GuardFault I s.data.dmem f ∧ StackInstr i) ∨ stk)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem F (Reach I ctl stk Q n)
        (Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    Reach I ctl stk Q (n + 1) s :=
  (Reach.instr1 hG hk hpc hF hw).reach

/-- A run from the start of an instruction whose end states all lie at
later code indices takes at least one step. -/
theorem Reach.strict {Q : MachineState → Prop} {n j : Nat} {i : Instr} {s : MachineState}
    (hk : prog[j]? = some (.instr i)) (hpc : s.pc = prog.toExecutable.addrOf j)
    (hQ : ∀ m, Q m → ∃ j', j < j' ∧ m.pc = prog.toExecutable.addrOf j') (h : Reach I ctl stk Q n s) :
    Reach1 I ctl stk Q (n - 1) s := by
  cases h with
  | done hq =>
    obtain ⟨j', hj', hp⟩ := hQ _ hq
    exact absurd (hpc.symm.trans hp) (addrOf_lt_ne hj' (size_pos hk) (lt_length hk))
  | step h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩

theorem Reach.strict_at {Q : MachineState → Prop} {n j j' : Nat} {i : Instr} {s : MachineState}
    (hk : prog[j]? = some (.instr i)) (hpc : s.pc = prog.toExecutable.addrOf j) (hj : j < j')
    (h : Reach I ctl stk (fun m => m.pc = prog.toExecutable.addrOf j' ∧ Q m) n s) :
    Reach1 I ctl stk Q (n - 1) s :=
  (Reach.strict hk hpc (fun _ h => ⟨j', hj, h.1⟩) h).mono (fun _ h => h.2) (Nat.le_refl _)

theorem Reach.strict_ex {Q : MachineState → Prop} {n j : Nat} {i : Instr} {s : MachineState}
    (hk : prog[j]? = some (.instr i)) (hpc : s.pc = prog.toExecutable.addrOf j)
    (h : Reach I ctl stk (fun m => (∃ j', j < j' ∧ m.pc = prog.toExecutable.addrOf j') ∧ Q m) n s) :
    Reach1 I ctl stk Q (n - 1) s :=
  (Reach.strict hk hpc (fun _ h => h.1) h).mono (fun _ h => h.2) (Nat.le_refl _)

/-- The execute permission for the `k`-th instruction. -/
theorem Good.perm (hG : Good I prog) {k : Nat} {d : Directive} (hk : prog[k]? = some d) :
    I.canExec ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩ := by
  rw [← next_pc hk]; exact hG.exec k (lt_length hk)

end VerifiedCC.Spike.CodegenProof
