/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackClash
import VerifiedCC.Proof.Emit.RegWrites
import VerifiedCCSpec.Target.X64.Open

/-!
# Steps at the stack instructions (milestone 11, S1b2)

The step lemmas that `frontier_of_probed` (`StackFrontier.lean`) is
built from and that the tests use: fetching under `Fetch` (`step_fetch`), refused
accesses (`out_write_unmapped`, `out_read_unmapped`), the exact effect
of `sub rsp, k` and `add rsp, k`, the probe's fault (`probe_faults`)
and the running step (`step_run_inv`). None mentions `Open.CodeAt` or
`Open.StackFrontier`, so the tests of those definitions do not depend on
their proof.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit.StackFrontier

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.RegWrites
open VerifiedCC.Target.X64 (StackProbed RspSafe GrowStep Probe rspTop Instr.regWrites)

/-! ## Fetching under `Fetch` -/

section fetch
variable {I : X64.Image}

theorem ov_of_extent {e : Executable}
    (h : e.startAddr.toBitVec.toNat + (e.program.map (·.size)).sum ≤ 2 ^ 47) : exeTotal e < 2 ^ 64 := by
  unfold exeTotal; omega

/-- At the address of a sized directive `c` whose directives may be
fetched, the directives are some inert non-instructions of size zero,
then `c`. -/
theorem dirs_fetch (hov : exeTotal I.exe < 2 ^ 64) {k : Nat} {c : Kraken.Sized Directive}
    (hc : I.exe.program[k]? = some c) (hz : 0 < c.size) (hf : Fetch I (I.exe.addrOf k)) :
    ∃ pre, I.exe.directivesAtAddress (I.exe.addrOf k) = pre ++ [c] ∧
      ∀ c' ∈ pre, c'.size = 0 ∧ (∀ i, c'.directive ≠ .instr i) ∧ Inert I c'.directive := by
  obtain ⟨pre, hpre, hz'⟩ := dirsAt_addrOf hov hc hz
  refine ⟨pre, hpre, fun c' hc' => ?_⟩
  have hmem : c' ∈ I.exe.directivesAtAddress (I.exe.addrOf k) := by
    rw [hpre]; exact List.mem_append_left _ hc'
  have h0 := (hz' c' hc').2
  have hni : ∀ i, c'.directive ≠ .instr i := fun i hi => by
    have := hf.2.1 c' hmem i hi; omega
  exact ⟨h0, hni, hf.2.2.1 c' hmem hni⟩

theorem interp_inert_prefix' :
    ∀ (pre : List (Kraken.Sized Directive)), (∀ c' ∈ pre, c'.size = 0 ∧ Inert I c'.directive) →
    ∀ (rest : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects),
      (letI := I.exe.labels; letI := I.exe.resolver; Directives.interp (pre ++ rest) s pc ret) =
        (letI := I.exe.labels; letI := I.exe.resolver; Directives.interp rest s pc ret)
  | [], _, _, _, _, _ => rfl
  | c :: pre, h, rest, s, pc, ret => by
    obtain ⟨hz, hin⟩ := h c (List.mem_cons_self ..)
    have ih := interp_inert_prefix' pre (fun c hc => h c (List.mem_cons_of_mem _ hc)) rest s pc ret
    obtain ⟨d, sz⟩ := c
    simp only at hz; subst hz
    simp only [List.cons_append, Directives.interp]
    rw [hin]
    simpa using ih

/-- **One step at a fetchable sized directive** is its interpretation. -/
theorem step_fetch (hov : exeTotal I.exe < 2 ^ 64) {k : Nat} {c : Kraken.Sized Directive}
    (hc : I.exe.program[k]? = some c) (hz : 0 < c.size) (hf : Fetch I (I.exe.addrOf k))
    (s : MachineState) (hpc : s.pc = I.exe.addrOf k) (ret : MachineState → Effects) :
    Executable.step I.exe s ret =
      (letI := I.exe.labels; letI := I.exe.resolver
       c.directive.interp s.data ⟨s.pc, I.exe.addrOf (k + 1)⟩ (fun d' => ret ⟨d', I.exe.addrOf (k + 1)⟩)
         (fun pc d' => ret ⟨d', pc⟩)) := by
  obtain ⟨pre, hpre, hpre'⟩ := dirs_fetch hov hc hz hf
  unfold Executable.step
  rw [hpc, hpre]
  simp only []
  rw [interp_inert_prefix' pre (fun c' h => ⟨(hpre' c' h).1, (hpre' c' h).2.2⟩)]
  simp [Directives.interp, ← addrOf_succ_eq hc]

end fetch

/-! ## Refused accesses -/

section access
variable {I : X64.Image} {m : DataMem}

/-- A write whose first byte is unmapped is refused at a span starting
there: its only outcome is that fault. -/
theorem out_write_unmapped {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} {o : Outcome MachineData}
    (hu : byte m addr.toNat = none) (hb : 0 < bytes.toNat)
    (ho : Out (I.perms m) (Kraken.require_access Kraken.Effects.require_write_access addr bytes ok) o) :
    ∃ span : Std.Rco Kraken.AddressBound, span.lower.val = addr.toNat ∧ addr.toNat < span.upper.val ∧
      o = .fault (.noWrite span) := by
  have hlt := addr.isLt
  unfold Kraken.require_access at ho
  dsimp only at ho
  split at ho
  · rename_i hst
    cases ho with
    | writeOk hp _ =>
      have := hp.1 addr.toNat (by simp) (by simp; omega)
      rw [hu] at this; cases this
    | writeBad _ => exact ⟨_, by simp, by simp; omega, rfl⟩
  · cases ho with
    | writeOk hp _ =>
      have := hp.1 addr.toNat (by simp) (by simp [Fin.last]; omega)
      rw [hu] at this; cases this
    | writeBad _ => exact ⟨_, by simp, by simp [Fin.last]; omega, rfl⟩

/-- A read whose first byte is unmapped is refused at a span starting
there: its only outcome is that fault. -/
theorem out_read_unmapped {addr : BitVec 64} {bytes : UInt64} {ok : Unit → Effects} {o : Outcome MachineData}
    (hu : byte m addr.toNat = none) (hb : 0 < bytes.toNat)
    (ho : Out (I.perms m) (Kraken.require_access Kraken.Effects.require_read_access addr bytes ok) o) :
    ∃ span : Std.Rco Kraken.AddressBound, span.lower.val = addr.toNat ∧ addr.toNat < span.upper.val ∧
      o = .fault (.noRead span) := by
  have hlt := addr.isLt
  unfold Kraken.require_access at ho
  dsimp only at ho
  split at ho
  · cases ho with
    | readOk hp _ =>
      have := hp addr.toNat (by simp) (by simp; omega)
      rw [hu] at this; cases this
    | readBad _ => exact ⟨_, by simp, by simp; omega, rfl⟩
  · cases ho with
    | readOk hp _ =>
      have := hp addr.toNat (by simp) (by simp [Fin.last]; omega)
      rw [hu] at this; cases this
    | readBad _ => exact ⟨_, by simp, by simp [Fin.last]; omega, rfl⟩

end access

/-! ## `sub rsp, k`: its exact effect -/

/-- `sub rsp, k` requests its fetch and then continues with `%rsp` less
`k` and the memory unchanged. -/
theorem sub_rsp_eq [Kraken.Labels] [SymbolResolver] (k : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    ∃ d : MachineData, d.dmem = s.dmem ∧ d.regs.get64 .rsp = s.regs.get64 .rsp - k.toBitVec ∧
      (Instr.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k))) false).interp s p next jmp =
        Kraken.Effects.require_exec_access p (fun _ => next d) := by
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  refine ⟨_, ?_, ?_, rfl⟩
  · rfl
  · simp only [MachineData.setReg, set_low64, get_low64, get64_set64_same, ConstExpr.interp!]
    simp [Width.bits]

/-! ## The forms -/

theorem rspSafe_cases {i : Instr} (h : RspSafe i) :
    (∃ k : Int64, 0 ≤ k.toInt ∧ i = .regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 k))) false) ∨
    (∃ t : RelRegOrMem, (∀ a, t ≠ .mem a) ∧ i = .regular .W64 .W64 (.call t false) false) ∨
    i = .regular .W64 .W64 .ret false := by
  unfold RspSafe at h; split at h
  · exact .inl ⟨_, h, rfl⟩
  · exact .inr (.inl ⟨_, (fun _ h => by cases h), rfl⟩)
  · exact .inr (.inl ⟨_, (fun _ h => by cases h), rfl⟩)
  · exact .inr (.inr rfl)
  · exact h.elim

theorem growStep_cases {i : Instr} (h : GrowStep i) :
    ∃ k : Int64, 0 ≤ k.toInt ∧ k.toInt ≤ Open.guardMin ∧
      i = .regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k))) false := by
  unfold GrowStep at h; split at h
  · exact ⟨_, h.1, h.2, rfl⟩
  · exact h.elim

theorem probe_cases {i : Instr} (h : Probe i) :
    ∃ (w : Width) (imm : ConstExpr), i = .regular .W64 w (.cmp (.mem rspTop) (.imm imm)) false := by
  unfold Probe at h; split at h
  · subst h; exact ⟨_, _, rfl⟩
  · exact h.elim

theorem stackInstr_probe {w : Width} {imm : ConstExpr} :
    StackInstr (.regular .W64 w (.cmp (.mem rspTop) (.imm imm)) false) := by
  simp [StackInstr, StackOp, Operation.memOperands, OnStack, rspTop, Operand.addrs, RegOrMem.addrs,
    Operation.offsetReg]

theorem toNat_lt_of_nonneg {k : Int64} (h : 0 ≤ k.toInt) : k.toBitVec.toNat < 2 ^ 63 := by
  have := BitVec.toInt_eq_toNat_cond k.toBitVec
  have h' : 0 ≤ k.toBitVec.toInt := h
  split at this <;> omega

theorem toNat_eq_of_nonneg {k : Int64} (h : 0 ≤ k.toInt) : (k.toBitVec.toNat : Int) = k.toInt := by
  have := BitVec.toInt_eq_toNat_cond k.toBitVec
  have h' : 0 ≤ k.toBitVec.toInt := h
  show (k.toBitVec.toNat : Int) = k.toBitVec.toInt
  split at this <;> omega

/-! ## The probe's step faults -/

section probe
variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}

/-- From a state at a probe whose `%rsp` is unmapped, with its fetch
granted, every outcome of the probe is the refused read at `%rsp`. -/
theorem probe_out [Kraken.Labels] [SymbolResolver] {J : X64.Image} {w : Width} {imm : ConstExpr}
    {s : MachineData} {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hx : J.canExec p) (hu : byte s.dmem (s.regs.get64 .rsp).toNat = none) {o : Outcome MachineData}
    (ho : Out (J.perms s.dmem) ((Instr.regular .W64 w (.cmp (.mem rspTop) (.imm imm)) false).interp s p next jmp) o) :
    ∃ span : Std.Rco Kraken.AddressBound, span.lower.val = (s.regs.get64 .rsp).toNat ∧
      (s.regs.get64 .rsp).toNat < span.upper.val ∧ o = .fault (.noRead span) := by
  obtain ⟨f, he, -⟩ := probe_access imm s p next jmp
  rw [he] at ho
  cases ho with
  | execOk _ ho =>
    unfold MachineData.load at ho
    exact out_read_unmapped hu (by cases w <;> decide) ho
  | execBad hb => exact absurd hx hb

/-- Execute permission covers a fetchable sized directive's span. -/
theorem canExec_of_fetch {J : X64.Image} {k : Nat} {c : Kraken.Sized Directive}
    (hcj : J.exe.program[k]? = some c) (hmem : c ∈ J.exe.directivesAtAddress (J.exe.addrOf k))
    (hf : Fetch J (J.exe.addrOf k)) (hcode : ∀ r ∈ J.code, r.2 ≤ 2 ^ 47) :
    J.canExec ⟨J.exe.addrOf k, J.exe.addrOf (k + 1)⟩ := by
  obtain ⟨r, hr, hlo, hhi⟩ := hf.2.2.2 c hmem
  have := hcode r hr
  rw [← addrOf_succ_eq hcj]
  have hlt := (J.exe.addrOf k).toBitVec.isLt
  have : (J.exe.addrOf k + Int64.ofNat c.size).toBitVec.toNat = (J.exe.addrOf k).toBitVec.toNat + c.size := by
    rw [Int64.toBitVec_add, BitVec.toNat_add]
    simp; omega
  refine ⟨r, hr, hlo, ?_, ?_⟩ <;> simp only [this] <;> omega

/-- **A step whose every outcome is a permitted guard fault**: at a
fetchable address of our code that is not the return address of
`ctl`'s head call-in frame (`InnerRet`), if every outcome of the step is a fault in the guard by a stack
access, the open process has a step, and every step is to the permitted
fault. -/
theorem only_fault {s : MachineState} (hO : Open.OurCode I s.pc) (hN : ¬ Open.InnerRet ctl s.pc)
    (hF : Fetch I.base s.pc)
    (hall : ∀ o, Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o →
      ∃ f, o = .fault f ∧ GuardFault I.base s.data.dmem f ∧ StackFaultAt I.base s.pc s.data.regs f) :
    (∃ l, Open.Step I (.run s ctl h) l .fault) ∧ ∀ l t, Open.Step I (.run s ctl h) l t → t = .fault := by
  refine ⟨?_, fun l t ht => ?_⟩
  · obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
    obtain ⟨f, rfl, hg, hs⟩ := hall o ho
    obtain ⟨accs, hoa⟩ := ho.outA
    exact ⟨_, .guard hO hN hF hoa hg hs⟩
  · cases ht with
    | exec _ _ _ hoa => obtain ⟨_, he, _⟩ := hall _ hoa.out; cases he
    | guard => rfl
    | trap _ _ _ hoa =>
      obtain ⟨_, he, hg, _⟩ := hall _ hoa.out; cases he; exact hg.elim
    | hwFault _ _ _ hoa hn _ =>
      obtain ⟨_, he, hg, hs⟩ := hall _ hoa.out
      cases he; exact absurd ⟨hg, hs⟩ hn
    | unimpl _ _ _ hoa => obtain ⟨_, he, _⟩ := hall _ hoa.out; cases he
    | callOut hno => exact absurd hO hno
    | retOut hra => exact absurd ⟨_, _, _, rfl, hra⟩ hN

/-- **The probe faults in the guard**: at a fetchable probe of our code,
not the return address of `ctl`'s head call-in frame (`InnerRet`),
with `%rsp` unmapped and in the guard, the open process has a step, and every step is to the
permitted fault. -/
theorem probe_faults {s : MachineState} {k : Nat} {c : Kraken.Sized Directive} {w : Width} {imm : ConstExpr}
    (hov : exeTotal I.base.exe < 2 ^ 64) (hcj : I.base.exe.program[k]? = some c) (hz : 0 < c.size)
    (hf : Fetch I.base (I.base.exe.addrOf k)) (hours : Open.OurCode I (I.base.exe.addrOf k))
    (hnr : ¬ Open.InnerRet ctl (I.base.exe.addrOf k)) (hcode : ∀ r ∈ I.base.code, r.2 ≤ 2 ^ 47)
    (hi : c.directive = .instr (.regular .W64 w (.cmp (.mem rspTop) (.imm imm)) false))
    (hpc : s.pc = I.base.exe.addrOf k) (hu : byte s.data.dmem (s.data.regs.get64 .rsp).toNat = none)
    (hgl : I.base.guardLo ≤ (s.data.regs.get64 .rsp).toNat) (hgs : (s.data.regs.get64 .rsp).toNat < I.base.stackLo) :
    (∃ l, Open.Step I (.run s ctl h) l .fault) ∧ ∀ l t, Open.Step I (.run s ctl h) l t → t = .fault := by
  obtain ⟨pre, hpre, hpre'⟩ := dirs_fetch hov hcj hz hf
  have hmem : c ∈ I.base.exe.directivesAtAddress (I.base.exe.addrOf k) := by
    rw [hpre]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hx := canExec_of_fetch hcj hmem hf hcode
  have hstep := step_fetch hov hcj hz hf s hpc .done
  rw [hi] at hstep
  -- every outcome of the step is the refused read at `%rsp`
  have hall : ∀ o, Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, span.lower.val = (s.data.regs.get64 .rsp).toNat ∧
        (s.data.regs.get64 .rsp).toNat < span.upper.val ∧ o = .fault (.noRead span) := by
    intro o ho
    rw [hstep] at ho
    letI := I.base.exe.labels; letI := I.base.exe.resolver
    exact probe_out (by rw [hpc]; exact hx) hu ho
  have hgf : ∀ span : Std.Rco Kraken.AddressBound, span.lower.val = (s.data.regs.get64 .rsp).toNat →
      (s.data.regs.get64 .rsp).toNat < span.upper.val →
      GuardFault I.base s.data.dmem (.noRead span) ∧ StackFaultAt I.base s.pc s.data.regs (.noRead span) := by
    intro span hl hu'
    refine ⟨⟨_, Nat.le_of_eq hl, hu', hu, fun b h1 h2 => absurd h2 (by omega), hgl, hgs⟩, ?_⟩
    intro d hd i' hi'
    rw [hpc, hpre] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact absurd hi' ((hpre' d hd).2.1 i')
    · rw [List.mem_singleton] at hd; subst hd; rw [hi] at hi'; cases hi'
      exact .inl (stackInstr_probe.at _ _)
  refine only_fault (hpc ▸ hours) (hpc ▸ hnr) (hpc ▸ hf) fun o ho => ?_
  obtain ⟨span, hl, hu', rfl⟩ := hall o ho
  exact ⟨_, rfl, hgf span hl hu'⟩

end probe

/-! ## The running step -/

section run
variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}

/-- A step of the open process from a running state to a running state
is an instruction's (`Step.exec`): it keeps `ctl` and the heap. -/
theorem step_run_inv {s s' : MachineState} {ctl' : List Open.Ctl} {h' : Open.Heap} {l : Option Abi.X64Event}
    (hs : Open.Step I (.run s ctl h) l (.run s' ctl' h')) :
    ctl' = ctl ∧ h' = h ∧ Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') := by
  cases hs with
  | exec _ _ _ ho => exact ⟨rfl, rfl, ho.out⟩

end run

/-! ## Helpers for concrete images -/

/-- At a `pc` holding exactly one directive, an instruction of positive
size inside the code range, the directives may be fetched. -/
theorem fetch_of_single {I : X64.Image} {pc : Int64} {c : Kraken.Sized Directive} {i : Instr}
    (hd : I.exe.directivesAtAddress pc = [c]) (hi : c.directive = .instr i) (hz : 0 < c.size)
    {r : Nat × Nat} (hr : r ∈ I.code) (hlo : r.1 ≤ pc.toBitVec.toNat) (hhi : pc.toBitVec.toNat + c.size ≤ r.2) :
    Fetch I pc := by
  refine ⟨⟨c, by rw [hd]; exact List.mem_singleton_self _, ⟨i, hi⟩, hz⟩, fun d hm i' _ => ?_,
    fun d hm hn => ?_, fun d hm => ?_⟩ <;> rw [hd, List.mem_singleton] at hm <;> subst hm
  · exact hz
  · exact absurd hi (hn i)
  · exact ⟨r, hr, hlo, hhi⟩

/-- `add rsp, k` requests its fetch and then continues with `%rsp` plus
`k` and the memory unchanged. -/
theorem add_rsp_eq [Kraken.Labels] [SymbolResolver] (k : Int64) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    ∃ d : MachineData, d.dmem = s.dmem ∧ d.regs.get64 .rsp = k.toBitVec + s.regs.get64 .rsp ∧
      (Instr.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 k))) false).interp s p next jmp =
        Kraken.Effects.require_exec_access p (fun _ => next d) := by
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  refine ⟨_, ?_, ?_, rfl⟩
  · rfl
  · simp only [MachineData.setReg, set_low64, get_low64, get64_set64_same, ConstExpr.interp!]
    simp [Width.bits]

end VerifiedCC.Proof.Emit.StackFrontier
