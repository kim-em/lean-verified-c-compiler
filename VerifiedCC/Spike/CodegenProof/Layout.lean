/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Wp

/-!
# Codegen proof: where code sits in a laid-out program

For a program `prog` with a well-formed layout: one step at the address of
a sized directive interprets that directive (`step_at`); a label that occurs
in `prog` resolves to its index's address (`label_at`); and addresses of
distinct positions separated by a sized directive differ (`addrOf_lt_ne`).
-/

namespace VerifiedCC.Spike.CodegenProof

open Kraken (Layout WellFormedLayout)

variable {prog : Program} [l : WellFormedLayout prog]

theorem interp_zero_prefix [Kraken.Labels] [SymbolResolver] :
    ∀ (pre : List (Kraken.Sized Directive)), (∀ c ∈ pre, ∃ m d, prog[m]? = some d ∧ c = {directive := d, size := 0} ∧ l.size m = 0) →
    ∀ (rest : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects),
      Directives.interp (pre ++ rest) s pc ret = Directives.interp rest s pc ret
  | [], _, _, _, _, _ => rfl
  | c :: pre, h, rest, s, pc, ret => by
    obtain ⟨m, d, hd, rfl, hz⟩ := h c (List.mem_cons_self ..)
    have ih := interp_zero_prefix pre (fun c hc => h c (List.mem_cons_of_mem _ hc)) rest s
    simp only [List.cons_append, Directives.interp]
    rw [inert_of_size_zero (layout := l.toLayout) hd hz]
    simp [ih]

/-- One step at the address of the `k`-th directive, which is sized. -/
theorem step_at {k : Nat} {d : Directive} (hd : prog[k]? = some d) (hz : 0 < l.size k)
    (s : MachineState) (hpc : s.pc = prog.toExecutable.addrOf k) (ret : MachineState → Effects) :
    Executable.step prog.toExecutable s ret =
      (letI := prog.toExecutable.labels
       d.interp s.data ⟨s.pc, s.pc + .ofNat (l.size k)⟩ (fun d' => ret ⟨d', s.pc + .ofNat (l.size k)⟩)
         (fun pc d' => ret ⟨d', pc⟩)) := by
  obtain ⟨pre, hpre, hz'⟩ := Kraken.Program.directivesAtAddress_addrOf prog hd hz
  unfold Executable.step
  rw [hpc, hpre]
  simp only []
  rw [@interp_zero_prefix prog l prog.toExecutable.labels prog.toExecutable.resolver pre
    (fun c hc => Kraken.Program.mem_of_zeroSizePrefix hpre hz' hc)]
  simp [Directives.interp]
  rfl

theorem sized_at {k : Nat} {d : Directive} (hd : prog[k]? = some d) (hz : 0 < l.size k) :
    ∃ c ∈ prog.toExecutable.directivesAtAddress (prog.toExecutable.addrOf k), 0 < c.size := by
  obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf prog hd hz
  exact ⟨_, by rw [hpre]; exact List.mem_append_right _ (List.mem_singleton_self _), hz⟩

/-- At the address of the `k`-th directive, an instruction `i`, every
instruction is `i`: the directives before it there are zero-size, so none is
an instruction. -/
theorem instrs_at {k : Nat} {i : Instr} (hd : prog[k]? = some (.instr i)) (hz : 0 < l.size k)
    {c : Kraken.Sized Directive} (hc : c ∈ prog.toExecutable.directivesAtAddress (prog.toExecutable.addrOf k))
    {i' : Instr} (hi : c.directive = .instr i') : i' = i := by
  obtain ⟨pre, hpre, hz'⟩ := Kraken.Program.directivesAtAddress_addrOf prog hd hz
  rw [hpre] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨m, d, hm, rfl, hsz⟩ := Kraken.Program.mem_of_zeroSizePrefix hpre hz' hc
    cases hi
    have := l.instrSize_pos m
    simp only [Kraken.Layout.size, hm] at hsz
    omega
  · rw [List.mem_singleton] at hc; subst hc; cases hi; rfl

/-- At the address of the `k`-th directive, which is sized, every
instruction is sized: the directives before it there are zero-size, so none
is an instruction. -/
theorem instrs_sized_at {k : Nat} {d : Directive} (hd : prog[k]? = some d) (hz : 0 < l.size k)
    {c : Kraken.Sized Directive} (hc : c ∈ prog.toExecutable.directivesAtAddress (prog.toExecutable.addrOf k))
    {i : Instr} (hi : c.directive = .instr i) : 0 < c.size := by
  obtain ⟨pre, hpre, hz'⟩ := Kraken.Program.directivesAtAddress_addrOf prog hd hz
  rw [hpre] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨m, d, hm, rfl, hsz⟩ := Kraken.Program.mem_of_zeroSizePrefix hpre hz' hc
    cases hi
    have := l.instrSize_pos m
    simp only [Kraken.Layout.size, hm] at hsz
    omega
  · rw [List.mem_singleton] at hc; subst hc; exact hz

/-- At the address of the `k`-th directive, which is sized, no directive is
longer than it: the directives before it there are zero-size. -/
theorem size_le_at {k : Nat} {d : Directive} (hd : prog[k]? = some d) (hz : 0 < l.size k)
    {c : Kraken.Sized Directive} (hc : c ∈ prog.toExecutable.directivesAtAddress (prog.toExecutable.addrOf k)) :
    c.size ≤ l.size k := by
  obtain ⟨pre, hpre, hz'⟩ := Kraken.Program.directivesAtAddress_addrOf prog hd hz
  rw [hpre] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨m, d, hm, rfl, hsz⟩ := Kraken.Program.mem_of_zeroSizePrefix hpre hz' hc
    exact Nat.zero_le _
  · rw [List.mem_singleton] at hc; subst hc; exact Nat.le_refl _

theorem sizeBefore_lt_of_lt {j k : Nat} (hjk : j < k) (hz : 0 < l.size j) (hj : j < prog.length) :
    prog.toExecutable.sizeBefore j < prog.toExecutable.sizeBefore k := by
  have hc : prog.toExecutable.program[j]? = some {directive := prog[j], size := l.size j} := by
    simp [Layout.apply_getElem?, hj]
  have := prog.toExecutable.sizeBefore_succ hc
  have := prog.toExecutable.sizeBefore_mono (show j + 1 ≤ k by omega)
  simp only at *
  omega

theorem addrOf_lt_ne {j k : Nat} (hjk : j < k) (hz : 0 < l.size j) (hj : j < prog.length) :
    prog.toExecutable.addrOf j ≠ prog.toExecutable.addrOf k := fun h => by
  have h1 := Kraken.Program.sizeBefore_eq_of_addrOf_eq prog h
  have h2 := sizeBefore_lt_of_lt hjk hz hj
  exact Nat.ne_of_lt h2 h1

/-- A label that occurs at index `j` resolves to that index's address. -/
theorem label_at {j : Nat} {lb : String} (hj : prog[j]? = some (.label lb)) :
    prog.toExecutable.labels.label? lb = some (prog.toExecutable.addrOf j) := by
  apply Kraken.label?_eq_some_addrOf
  rw [List.findIdx?_eq_some_iff_getElem]
  have hjl : j < prog.length := Classical.byContradiction fun h => by
    rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  refine ⟨hjl, by simp [List.getElem?_eq_getElem hjl] at hj; simp [hj], fun i hi => ?_⟩
  intro hc
  have hnd := l.unique_labels
  have hi' : prog[i] = .label lb := by simpa using hc
  have hj' : prog[j] = .label lb := by simpa [List.getElem?_eq_getElem hjl] using hj
  rw [← List.take_append_drop j prog] at hnd
  have happ : Kraken.Program.labels (prog.take j ++ prog.drop j) =
      Kraken.Program.labels (prog.take j) ++ Kraken.Program.labels (prog.drop j) := by
    unfold Kraken.Program.labels; rw [List.filterMap_append]
  rw [happ] at hnd
  have h1 : lb ∈ Kraken.Program.labels (prog.take j) := by
    unfold Kraken.Program.labels
    refine List.mem_filterMap.mpr ⟨.label lb, ?_, rfl⟩
    rw [← hi']; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  have h2 : lb ∈ Kraken.Program.labels (prog.drop j) := by
    unfold Kraken.Program.labels
    refine List.mem_filterMap.mpr ⟨.label lb, ?_, rfl⟩
    rw [← hj']; exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩
  exact (List.nodup_append.mp hnd).2.2 lb h1 lb h2 rfl

end VerifiedCC.Spike.CodegenProof
