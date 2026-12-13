/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Wp

/-!
# Emission proof toolkit: running code of the image's executable

Generalised from the spike's `CodegenProof/Layout.lean` and
`CodegenProof/Exec.lean` (copies; the spike's files are unchanged) from a
Kraken `Program` with a `WellFormedLayout` to the image's own executable
`I.exe : Executable`, a list of sized directives from `startAddr`, as a
linked program's `Link.Linked.exe` is.

* *Where directives sit.* At the address of a sized directive `c` (index
  `k`), Kraken's `directivesAtAddress` is some zero-size directives of the
  executable followed by `c` (`dirsAt_addrOf`), provided the executable's
  total size is below `2 ^ 64` (so addresses of distinct sized positions
  differ). With every zero-size directive inert (`ExeGood`), one step at
  `addrOf k` is `c`'s interpretation (`step_at`), and an instruction there
  may be fetched (`fetch_at`).
* *Labels.* The first label `l` of the executable resolves to its index's
  address (`label_at_first`); with unique labels, every one does
  (`label_at`).
* *Runs.* `Reach I ctl stk Q n s`, as in the spike: every execution from
  `run s ctl` takes silent steps, faults in the guard or reaches `Q`,
  within `n` steps; it can step while it has not reached `Q`, and may fail
  only when `stk` holds. `Reach.instr1` takes one instruction through its
  effect tree.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64

/-! ### Where directives sit in an executable -/

section Layout

variable (e : Executable)

/-- The total size of the executable. -/
def exeTotal : Nat := (e.program.map (·.size)).sum

private theorem dropWhile_eq_drop_of' {α : Type _} {p : α → Bool} {l : List α} {j : Nat}
    (hprior : ∀ k, k < j → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[j]? = some c → p c = false) :
    l.dropWhile p = l.drop j := by
  rw [List.dropWhile_eq_drop_findIdx_not]
  by_cases hj : j < l.length
  · rw [(List.findIdx_eq hj).mpr ⟨by simp [hhead _ (List.getElem?_eq_getElem hj)],
      fun k hk => by simp [hprior k hk _ (List.getElem?_eq_getElem (by omega))]⟩]
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hj), List.drop_eq_nil_iff]
    refine Nat.le_of_eq (List.findIdx_eq_length.mpr fun x hx => ?_).symm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [hprior i (by omega) _ (List.getElem?_eq_getElem hi)]

private theorem takeWhile_eq_take_of' {α : Type _} {p : α → Bool} {l : List α} {n : Nat}
    (hprior : ∀ k, k < n → ∀ c, l[k]? = some c → p c = true)
    (hhead : ∀ c, l[n]? = some c → p c = false) :
    l.takeWhile p = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp [hhead a rfl]
    | succ n =>
      simp [hprior 0 (Nat.zero_lt_succ n) a rfl,
        ih (fun k hk => hprior (k + 1) (Nat.succ_lt_succ hk)) hhead]

private theorem exists_least_le' {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k, k < j → ¬P k := by
  induction n using Nat.strongRecOn
  grind

theorem sizeBefore_lt_total {e : Executable} (hov : exeTotal e < 2 ^ 64) (n : Nat) : e.sizeBefore n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (e.sizeBefore_le n) hov

theorem sizeBefore_eq_of_addrOf_eq {e : Executable} (hov : exeTotal e < 2 ^ 64) {j k : Nat}
    (h : e.addrOf j = e.addrOf k) : e.sizeBefore j = e.sizeBefore k := by
  have hj := sizeBefore_lt_total hov j
  have hk := sizeBefore_lt_total hov k
  grind [Kraken.Executable.addrOf]

/-- At the address of the `k`-th directive `c`, which is sized, Kraken
finds some zero-size directives of the executable and then `c`. -/
theorem dirsAt_addrOf {e : Executable} (hov : exeTotal e < 2 ^ 64) {k : Nat} {c : Kraken.Sized Directive}
    (hc : e.program[k]? = some c) (hz : 0 < c.size) :
    ∃ pre, e.directivesAtAddress (e.addrOf k) = pre ++ [c] ∧ ∀ c' ∈ pre, c' ∈ e.program ∧ c'.size = 0 := by
  obtain ⟨j, hjk, hj, hmin⟩ := exists_least_le' (P := fun i => e.addrOf i = e.addrOf k) rfl
  have hpre (c') (hc' : c' ∈ (e.program.drop j).take (k - j)) : c'.size = 0 := by
    have := e.sizeBefore_add j (k - j)
    rw [Nat.add_sub_cancel' hjk] at this
    have hsize : e.sizeBefore j = e.sizeBefore k := sizeBefore_eq_of_addrOf_eq hov hj
    have hsum : (((e.program.drop j).take (k - j)).map (·.size)).sum = 0 := by omega
    exact List.sum_eq_zero_iff_forall_eq_nat.mp hsum _ (List.mem_map_of_mem hc')
  have haddr (m : Nat) (hjm : j ≤ m) (hmk : m ≤ k) : e.addrOf m = e.addrOf k := by
    have h1 := e.sizeBefore_mono hjm
    have h2 := e.sizeBefore_mono hmk
    have hsize : e.sizeBefore j = e.sizeBefore k := sizeBefore_eq_of_addrOf_eq hov hj
    unfold Kraken.Executable.addrOf; rw [show e.sizeBefore m = e.sizeBefore k by omega]
  have hnext : e.addrOf (k + 1) ≠ e.addrOf k := fun h => by
    have : e.sizeBefore (k + 1) = e.sizeBefore k := sizeBefore_eq_of_addrOf_eq hov h
    have := e.sizeBefore_succ hc
    omega
  refine ⟨(e.program.drop j).take (k - j), ?_, fun c' hc' => ⟨?_, hpre c' hc'⟩⟩
  · rw [Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses_dropWhile_addrOf _ j k hj hmin]
    dsimp only
    rw [takeWhile_eq_take_of' (n := k - j + 1)]
    · have hws := Kraken.Executable.withAddresses_map_snd e.program e.startAddr e.resolve?
      rw [List.map_take, List.map_drop]
      rw [show e.withAddresses.map (·.toSized) = e.program from hws]
      rw [List.take_add_one, List.getElem?_drop, Nat.add_sub_cancel' hjk, hc, Option.toList]
    · intro m hm c' hc'
      rw [List.getElem?_drop, Kraken.Executable.getElem?_withAddresses_eq] at hc'
      obtain ⟨dz, -, rfl⟩ := Option.map_eq_some_iff.mp hc'
      simp [haddr (j + m) (by omega) (by omega)]
    · intro c' hc'
      rw [List.getElem?_drop, Kraken.Executable.getElem?_withAddresses_eq] at hc'
      obtain ⟨dz, -, rfl⟩ := Option.map_eq_some_iff.mp hc'
      simp only [decide_eq_false_iff_not]
      rw [show j + (k - j + 1) = k + 1 by omega]; exact hnext
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hc')

theorem addrOf_succ_eq {e : Executable} {k : Nat} {c : Kraken.Sized Directive} (hc : e.program[k]? = some c) :
    e.addrOf k + .ofNat c.size = e.addrOf (k + 1) := (e.addrOf_succ hc).symm

theorem addrOf_lt_ne {e : Executable} (hov : exeTotal e < 2 ^ 64) {j k : Nat} {c : Kraken.Sized Directive}
    (hjk : j < k) (hc : e.program[j]? = some c) (hz : 0 < c.size) : e.addrOf j ≠ e.addrOf k := fun h => by
  have h1 := sizeBefore_eq_of_addrOf_eq hov h
  have h2 := e.sizeBefore_succ hc
  have h3 := e.sizeBefore_mono (show j + 1 ≤ k by omega)
  omega

/-- The first label `l` of the executable resolves to its address. -/
theorem label_at_first {e : Executable} {j : Nat} {l : Kraken.Label}
    (hj : e.program.findIdx? (·.directive.isLabel l) = some j) :
    e.labels.label? l = some (e.addrOf j) :=
  Kraken.Executable.withAddresses_findSome?_label_mk e.program e.startAddr e.resolve? l j hj

/-- The labels of an executable. -/
def exeLabels (e : Executable) : List Kraken.Label :=
  e.program.filterMap fun c => match c.directive with | .label l => some l | _ => none

/-- With unique labels, a label at index `j` resolves to its address. -/
theorem label_at {e : Executable} (hnd : (exeLabels e).Nodup) {j : Nat} {c : Kraken.Sized Directive}
    {l : Kraken.Label} (hj : e.program[j]? = some c) (hl : c.directive = .label l) :
    e.labels.label? l = some (e.addrOf j) := by
  apply label_at_first
  rw [List.findIdx?_eq_some_iff_getElem]
  have hjl : j < e.program.length := by
    rcases Nat.lt_or_ge j e.program.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have hcj : e.program[j] = c := by rw [List.getElem?_eq_getElem hjl] at hj; exact Option.some.inj hj
  refine ⟨hjl, by simp [hcj, hl], fun i hi hc => ?_⟩
  have hi' : e.program[i].directive = .label l := by simpa using hc
  -- two occurrences of `l` in the label list
  have hsplit := List.take_append_drop j e.program
  unfold exeLabels at hnd
  rw [← hsplit, List.filterMap_append] at hnd
  have hm1 : l ∈ (e.program.take j).filterMap
      (fun c => match c.directive with | .label l => some l | _ => none) :=
    List.mem_filterMap.mpr ⟨e.program[i], List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩,
      by simp [hi']⟩
  have hm2 : l ∈ (e.program.drop j).filterMap
      (fun c => match c.directive with | .label l => some l | _ => none) :=
    List.mem_filterMap.mpr ⟨c, List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp [hcj]⟩, by simp [hl]⟩
  exact (List.nodup_append.mp hnd).2.2 l hm1 l hm2 rfl

end Layout

/-! ### The image's guarantees -/

/-- What the image's executable guarantees everywhere: its total size is
below `2 ^ 64`, and every zero-size directive is inert and not an
instruction (so the directives sharing an address with a sized
instruction are skipped by Kraken's step). -/
structure ExeGood (I : Image) : Prop where
  ov : exeTotal I.exe < 2 ^ 64
  inert : ∀ c ∈ I.exe.program, c.size = 0 → Inert I c.directive
  instrSized : ∀ c ∈ I.exe.program, ∀ i, c.directive = .instr i → 0 < c.size

/-- The `k`-th directive of the executable is the instruction `i`, sized,
inside the code (its extent computed on natural numbers), executable, and
its address is not intercepted by the boundary. -/
structure InstrAt (I : Image) (k : Nat) (i : Instr) : Prop where
  at_ : ∃ c, I.exe.program[k]? = some c ∧ c.directive = .instr i ∧ 0 < c.size ∧
    I.codeLo ≤ (I.exe.addrOf k).toBitVec.toNat ∧ (I.exe.addrOf k).toBitVec.toNat + c.size ≤ I.codeHi
  exec : I.canExec ⟨I.exe.addrOf k, I.exe.addrOf (k + 1)⟩
  plain : ¬ Intercepted I (I.exe.addrOf k)

variable {I : Image}

theorem interp_inert_prefix (hG : ExeGood I) :
    ∀ (pre : List (Kraken.Sized Directive)), (∀ c' ∈ pre, c' ∈ I.exe.program ∧ c'.size = 0) →
    ∀ (rest : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects),
      (letI := I.exe.labels; letI := I.exe.resolver; Directives.interp (pre ++ rest) s pc ret) =
        (letI := I.exe.labels; letI := I.exe.resolver; Directives.interp rest s pc ret)
  | [], _, _, _, _, _ => rfl
  | c :: pre, h, rest, s, pc, ret => by
    obtain ⟨hm, hz⟩ := h c (List.mem_cons_self ..)
    have ih := interp_inert_prefix hG pre (fun c hc => h c (List.mem_cons_of_mem _ hc)) rest s pc ret
    obtain ⟨d, sz⟩ := c
    simp only at hz; subst hz
    simp only [List.cons_append, Directives.interp]
    rw [hG.inert _ hm rfl]
    simpa using ih

/-- One step at the address of the `k`-th directive, which is sized, is
its interpretation. -/
theorem step_at (hG : ExeGood I) {k : Nat} {c : Kraken.Sized Directive} (hc : I.exe.program[k]? = some c)
    (hz : 0 < c.size) (s : MachineState) (hpc : s.pc = I.exe.addrOf k) (ret : MachineState → Effects) :
    Executable.step I.exe s ret =
      (letI := I.exe.labels; letI := I.exe.resolver
       c.directive.interp s.data ⟨s.pc, I.exe.addrOf (k + 1)⟩ (fun d' => ret ⟨d', I.exe.addrOf (k + 1)⟩)
         (fun pc d' => ret ⟨d', pc⟩)) := by
  obtain ⟨pre, hpre, hz'⟩ := dirsAt_addrOf hG.ov hc hz
  unfold Executable.step
  rw [hpc, hpre]
  simp only []
  rw [interp_inert_prefix hG pre hz']
  simp [Directives.interp, ← addrOf_succ_eq hc]

/-- At the address of an instruction, every instruction there is it. -/
theorem instrs_at (hG : ExeGood I) {k : Nat} {c : Kraken.Sized Directive} {i : Instr}
    (hc : I.exe.program[k]? = some c) (hi : c.directive = .instr i) (hz : 0 < c.size)
    {c' : Kraken.Sized Directive} (hc' : c' ∈ I.exe.directivesAtAddress (I.exe.addrOf k))
    {i' : Instr} (hi' : c'.directive = .instr i') : i' = i := by
  obtain ⟨pre, hpre, hz'⟩ := dirsAt_addrOf hG.ov hc hz
  rw [hpre] at hc'
  rcases List.mem_append.mp hc' with h | h
  · obtain ⟨hm, h0⟩ := hz' c' h
    have := hG.instrSized c' hm i' hi'; omega
  · rw [List.mem_singleton] at h; subst h; rw [hi] at hi'; cases hi'; rfl

/-- At the address of an instruction inside the code, the image's
directives may be fetched. -/
theorem fetch_at (hG : ExeGood I) {k : Nat} {i : Instr} (h : InstrAt I k i) : Fetch I (I.exe.addrOf k) := by
  obtain ⟨c, hc, hi, hz, hlo, hhi⟩ := h.at_
  obtain ⟨pre, hpre, hz'⟩ := dirsAt_addrOf hG.ov hc hz
  refine ⟨⟨c, by rw [hpre]; exact List.mem_append_right _ (List.mem_singleton_self _), ⟨i, hi⟩, hz⟩,
    fun d hd i' hi' => ?_, fun d hd hni => ?_, fun d hd => ?_⟩
  · rw [hpre] at hd
    rcases List.mem_append.mp hd with h | h
    · exact hG.instrSized d (hz' d h).1 i' hi'
    · rw [List.mem_singleton] at h; subst h; exact hz
  · rw [hpre] at hd
    rcases List.mem_append.mp hd with h | h
    · exact hG.inert d (hz' d h).1 (hz' d h).2
    · rw [List.mem_singleton] at h; subst h; exact absurd hi (hni i)
  · rw [hpre] at hd
    rcases List.mem_append.mp hd with h | h
    · exact ⟨hlo, by rw [(hz' d h).2]; omega⟩
    · rw [List.mem_singleton] at h; subst h; exact ⟨hlo, hhi⟩

/-- An instruction that is a stack instruction makes its address a stack
access. -/
theorem stackAccess_at (hG : ExeGood I) {k : Nat} {i : Instr} (h : InstrAt I k i) (hs : StackInstr i) :
    StackAccessAt I (I.exe.addrOf k) := fun c' hc' i' hi' => by
  obtain ⟨c, hc, hi, hz, -⟩ := h.at_
  rw [instrs_at hG hc hi hz hc' hi']; exact hs

/-! ### Runs -/

inductive Reach (I : Image) (ctl : List Ctl) (stk : Prop) (Q : MachineState → Prop) : Nat → MachineState → Prop
  | done {n s} : Q s → Reach I ctl stk Q n s
  | step {n s} : (∀ l t', X64.Step I (.run s ctl) l t' → l = none ∧
      (t' = .fault ∨ (t'.Failed ∧ stk) ∨ ∃ s', t' = XState.run s' ctl)) →
      (∀ s', X64.Step I (.run s ctl) none (.run s' ctl) → Reach I ctl stk Q n s') →
      ((∃ t', X64.Step I (.run s ctl) none t') ∨ stk) → Reach I ctl stk Q (n + 1) s

variable {ctl : List Ctl} {stk : Prop}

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

/-- One instruction, through its effect tree (a strict run). Faults the
effect tree may produce (`F`) must be guard faults of a stack instruction,
unless the stuck flag holds. -/
theorem Reach.instr1 {Q : MachineState → Prop} {n k : Nat} {i : Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I) (hk : InstrAt I k i) (hpc : s.pc = I.exe.addrOf k)
    (hF : (∀ f, F f → GuardFault I s.data.dmem f ∧ StackInstr i) ∨ stk)
    (hw : letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.data.dmem F (Reach I ctl stk Q n)
        (Directive.interp (.instr i) s.data ⟨s.pc, I.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    Reach1 I ctl stk Q n s := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_
  have hstep : Executable.step I.exe s .done = (letI := I.exe.labels; letI := I.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  have hni : ¬ Intercepted I s.pc := hpc ▸ hk.plain
  have hst (hs : StackInstr i) : StackAccessAt I s.pc := hpc ▸ stackAccess_at hG hk hs
  refine ⟨fun l t' ht => ?_, fun s' ht => ?_, ?_⟩
  · obtain ⟨hl, h⟩ := steps_all hni hw l t' ht
    refine ⟨hl, ?_⟩
    rcases h with h | ⟨f, hf, hn, rfl⟩ | ⟨s', h1, _⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨trivial, ?_⟩)
      rcases hF with hF | hF
      · exact absurd ⟨(hF f hf).1, (hst (hF f hf).2).fault _ _⟩ hn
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
    have hsz : Fetch I s.pc := hpc ▸ fetch_at hG hk
    have := WpF.out hw ho
    match o, this with
    | .next s', _ => exact ⟨_, .exec hni hsz ho⟩
    | .fault f, h =>
      exact ⟨_, .guard hni hsz ho (hF f (h.2.1 f rfl)).1 ((hst (hF f (h.2.1 f rfl)).2).fault _ _)⟩
    | .unimplemented m, h => exact absurd rfl (h.2.2 m)
  · exact Or.inr hF

theorem Reach.instr {Q : MachineState → Prop} {n k : Nat} {i : Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I) (hk : InstrAt I k i) (hpc : s.pc = I.exe.addrOf k)
    (hF : (∀ f, F f → GuardFault I s.data.dmem f ∧ StackInstr i) ∨ stk)
    (hw : letI := I.exe.labels; letI := I.exe.resolver
      WpF I s.data.dmem F (Reach I ctl stk Q n)
        (Directive.interp (.instr i) s.data ⟨s.pc, I.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    Reach I ctl stk Q (n + 1) s :=
  (Reach.instr1 hG hk hpc hF hw).reach

/-- A run from the start of an instruction whose end states all lie at
later code indices takes at least one step. -/
theorem Reach.strict {Q : MachineState → Prop} {n j : Nat} {i : Instr} {s : MachineState}
    (hG : ExeGood I) (hk : InstrAt I j i) (hpc : s.pc = I.exe.addrOf j)
    (hQ : ∀ m, Q m → ∃ j', j < j' ∧ m.pc = I.exe.addrOf j') (h : Reach I ctl stk Q n s) :
    Reach1 I ctl stk Q (n - 1) s := by
  cases h with
  | done hq =>
    obtain ⟨j', hj', hp⟩ := hQ _ hq
    obtain ⟨c, hc, -, hz, -⟩ := hk.at_
    exact absurd (hpc.symm.trans hp) (addrOf_lt_ne hG.ov hj' hc hz)
  | step h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩

end VerifiedCC.Proof.Emit
