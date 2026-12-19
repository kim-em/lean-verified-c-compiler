/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackSteps
import VerifiedCCSpec.Hardening

/-!
# `StackProbed` code keeps the stack frontier (milestone 11, S1b2)

`frontier_of_probed`: code placed and runnable in an open image
(`Open.CodeAt`) whose directives are `StackProbed` satisfies
`Open.StackFrontier` at every state at one of its instructions with
`%rsp` in `[stackLo, top]`, the guard unmapped and at least
`Open.guardMin` bytes wide, and the memory canonical. With S1a's
`compileObj_stackProbed` this proves `Main.StackFrontierStatement` of
the compiler (`compileObj_stackFrontier`).

The step at an instruction of the code (`step_fetch`: under `Fetch`, the
directives at its address are some inert non-instructions and then it)
is, by `StackProbed`:

* an instruction whose classifier omits `%rsp`: `%rsp` is unchanged
  (S1b1's `step_keeps`);
* `add rsp, k` with `k ≥ 0`, or `ret`: `%rsp` rises, without wrapping,
  as `%rsp ≤ top ≤ 2 ^ 47` (`add_rsp_moves`, `ret_rsp_moves`);
* a direct or register `call`: `%rsp` falls by 8, and when that would
  leave the stack the push's first byte is in the guard, so the step has
  no running successor (`call_push`, `out_write_unmapped`);
* `sub rsp, k` with `0 ≤ k ≤ guardMin`: `%rsp` falls by `k`, the memory
  and the rest of the step's data as `sub_rsp_eq` states; when it lands
  in the guard, the next directive of the code is the probe (adjacency in
  the section's model, placed by `CodeAt.placed`), the next instruction
  run, and its only data access, the load at `%rsp` (`probe_access`),
  is refused at its first byte, in the guard: the permitted fault
  (`probe_faults`), which is then the only step and exists.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit.StackFrontier

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.RegWrites
open VerifiedCC.Target.X64 (StackProbed RspSafe GrowStep Probe rspTop Instr.regWrites)

/-! ## The frontier -/

section frontier
variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}

/-- **`StackProbed` code keeps the stack frontier.** At a state at an
instruction of code placed and runnable in the open image (`CodeAt`)
whose directives are `StackProbed`, with the guard at least `guardMin`
bytes wide and unmapped, the memory canonical and `%rsp` in
`[stackLo, top]`. -/
theorem frontier_of_probed {j : Nat} {ds : List (Kraken.Sized Directive)} (hc : Open.CodeAt I ctl j ds)
    (hp : StackProbed (ds.map (·.directive))) (hg : I.base.guardLo + Open.guardMin ≤ I.base.stackLo)
    {s : MachineState} {n : Nat} {c : Kraken.Sized Directive} {i : Instr}
    (hn : ds[n]? = some c) (hi : c.directive = .instr i) (hpc : s.pc = I.base.exe.addrOf (j + n))
    (hcan : Canonical I.base s.data.dmem)
    (hgu : ∀ a, I.base.guardLo ≤ a → a < I.base.stackLo → byte s.data.dmem a = none)
    (hlo : I.base.stackLo ≤ s.data.regs.rsp.toNat) (htop : s.data.regs.rsp.toNat ≤ I.base.top) :
    Open.StackFrontier I s ctl h := by
  intro l s' ctl' h' hs
  obtain ⟨rfl, rfl, ho⟩ := step_run_inv hs
  have hov := ov_of_extent hc.extent
  have hnl : n < ds.length := by
    rcases Nat.lt_or_ge n ds.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hn; cases hn
  have hcj : I.base.exe.program[j + n]? = some c := by rw [hc.placed n hnl, hn]
  obtain ⟨hz, hf, hours, hnr⟩ := hc.instr n c i hn hi
  obtain ⟨pre, hpre, hpre'⟩ := dirs_fetch hov hcj hz hf
  have hmap : (ds.map (·.directive))[n]? = some (.instr i) := by simp [hn, hi]
  have hR : (s.data.regs.get64 .rsp).toNat = s.data.regs.rsp.toNat := rfl
  have hR' : (s'.data.regs.get64 .rsp).toNat = s'.data.regs.rsp.toNat := rfl
  have htop47 := hcan.2.1
  have hg' : I.base.guardLo + 4096 ≤ I.base.stackLo := hg
  have hR47 : (s.data.regs.get64 .rsp).toNat ≤ 2 ^ 47 := by rw [hR]; omega
  have hRlo : I.base.stackLo ≤ (s.data.regs.get64 .rsp).toNat := by rw [hR]; omega
  by_cases hw' : Reg64.rsp ∉ Instr.regWrites i
  · -- an instruction the classifier says keeps `%rsp`
    left
    have := step_keeps I.base.exe _ s s' (r := .rsp) (by
      rw [hpc, hpre]; intro d hd i' hi'
      rcases List.mem_append.mp hd with hd | hd
      · exact absurd hi' ((hpre' d hd).2.1 i')
      · rw [List.mem_singleton] at hd; subst hd; rw [hi] at hi'; cases hi'; exact hw') ho
    rw [← hR', this, hR]; exact hlo
  have hw : Reg64.rsp ∈ Instr.regWrites i := Classical.not_not.mp hw'
  rw [step_fetch hov hcj hz hf s hpc, hi] at ho
  letI := I.base.exe.labels; letI := I.base.exe.resolver
  have hQ : ∀ {e : Effects}, Good (fun t : MachineState => I.base.stackLo ≤ t.data.regs.rsp.toNat) e →
      Out (I.base.perms s.data.dmem) e (.next s') → I.base.stackLo ≤ s'.data.regs.rsp.toNat :=
    fun hg ho => hg.out ho s' rfl
  rcases hp n i hmap hw with hsafe | ⟨hgrow, q, hq, hprobe⟩
  · left
    rcases rspSafe_cases hsafe with ⟨k, hk, rfl⟩ | ⟨t, ht, rfl⟩ | rfl
    · -- `add rsp, k`, `k ≥ 0`
      refine hQ (add_rsp_moves k s.data _ _ _ fun d hd => ?_) ho
      show I.base.stackLo ≤ (d.regs.get64 .rsp).toNat
      have := toNat_lt_of_nonneg hk
      rw [hd, BitVec.toNat_add, Nat.mod_eq_of_lt] <;> simp only [Width.bits] at * <;> omega
    · -- a direct or register `call`
      by_cases hb : I.base.stackLo + 8 ≤ s.data.regs.rsp.toNat
      · refine hQ (call_rsp_moves t ht s.data _ _ _ fun x d hd => ?_) ho
        show I.base.stackLo ≤ (d.regs.get64 .rsp).toNat
        rw [hd, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp; omega
      · -- the push's first byte is in the guard: no running successor
        exfalso
        obtain ⟨a, -, -, he⟩ := call_push t ht s.data ⟨s.pc, I.base.exe.addrOf (j + n + 1)⟩
          (fun d' => .done ⟨d', I.base.exe.addrOf (j + n + 1)⟩) (fun pc d' => .done ⟨d', pc⟩)
        simp only [Directive.interp] at ho
        rw [he] at ho
        cases ho with
        | execOk _ ho =>
          unfold MachineData.store at ho
          have h8 : (s.data.regs.get64 .rsp - 8).toNat = s.data.regs.rsp.toNat - 8 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; rfl
          obtain ⟨_, _, _, hcontra⟩ := out_write_unmapped
            (hgu _ (by rw [h8]; omega) (by rw [h8]; omega)) (by decide) ho
          cases hcontra
    · -- `ret`
      refine hQ (ret_rsp_moves s.data _ _ _ fun x d hd => ?_) ho
      show I.base.stackLo ≤ (d.regs.get64 .rsp).toNat
      rw [hd, BitVec.toNat_add, Nat.mod_eq_of_lt] <;> simp <;> omega
  · -- `sub rsp, k`, `0 ≤ k ≤ guardMin`, then the probe
    obtain ⟨k, hk0, hk1, rfl⟩ := growStep_cases hgrow
    have hkl := toNat_eq_of_nonneg hk0
    have hk : k.toBitVec.toNat ≤ 4096 := by simp [Open.guardMin] at hk1; omega
    obtain ⟨d, hdm, hdr, he⟩ := sub_rsp_eq k s.data ⟨s.pc, I.base.exe.addrOf (j + n + 1)⟩
      (fun d' => .done ⟨d', I.base.exe.addrOf (j + n + 1)⟩) (fun pc d' => .done ⟨d', pc⟩)
    simp only [Directive.interp] at ho
    rw [he] at ho
    have ho' : Out (I.base.perms s.data.dmem) (Kraken.Effects.done ⟨d, I.base.exe.addrOf (j + n + 1)⟩)
        (.next s') := by cases ho with | execOk _ ho => exact ho
    cases ho'
    have hd : (d.regs.get64 .rsp).toNat = s.data.regs.rsp.toNat - k.toBitVec.toNat := by
      rw [hdr, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; rfl
    by_cases hin : I.base.stackLo ≤ s.data.regs.rsp.toNat - k.toBitVec.toNat
    · left; show I.base.stackLo ≤ (d.regs.get64 .rsp).toNat; rw [hd]; exact hin
    · right
      -- the probe, the next directive of the code
      rw [List.getElem?_map] at hq
      obtain ⟨c', hn', hc'⟩ : ∃ c', ds[n + 1]? = some c' ∧ c'.directive = .instr q := by
        cases h1 : ds[n + 1]? with
        | none => rw [h1] at hq; cases hq
        | some c' => rw [h1] at hq; exact ⟨c', rfl, by simpa using hq⟩
      have hnl' : n + 1 < ds.length := by
        rcases Nat.lt_or_ge (n + 1) ds.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hn'; cases hn'
      obtain ⟨hz', hf', hours', hnr'⟩ := hc.instr (n + 1) c' q hn' hc'
      have hcj' : I.base.exe.program[j + (n + 1)]? = some c' := by rw [hc.placed _ hnl', hn']
      obtain ⟨w, imm, rfl⟩ := probe_cases hprobe
      have hpc' : I.base.exe.addrOf (j + n + 1) = I.base.exe.addrOf (j + (n + 1)) := by
        rw [Nat.add_assoc]
      have hgl : I.base.guardLo ≤ (d.regs.get64 .rsp).toNat := by rw [hd]; omega
      have hgs : (d.regs.get64 .rsp).toNat < I.base.stackLo := by rw [hd]; omega
      refine ⟨hgl, hgs, by simp only []; rw [hpc']; exact hours', ?_⟩
      exact probe_faults (s := ⟨d, _⟩) hov hcj' hz' hf' hours' hnr' hcan.1 hc' (by simp only []; exact hpc')
        (by simp only []; rw [hdm]; exact hgu _ hgl hgs) hgl hgs

end frontier

/-! ## The compiler -/

/-- **S1b2**: the compiler keeps the stack frontier
(`Main.StackFrontierStatement`), from S1a's `compileObj_stackProbed`. -/
theorem compileObj_stackFrontier : Main.StackFrontierStatement Compile.compileObj := by
  intro o p obj hobj sec hsec hk I ctl h j hcode hg s n c i hn hi hpc hcan hgu hlo htop
  exact frontier_of_probed hcode (StackClash.compileObj_stackProbed hobj sec hsec hk) hg hn hi hpc hcan hgu
    hlo htop

end VerifiedCC.Proof.Emit.StackFrontier
