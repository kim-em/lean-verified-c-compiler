/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Exec

/-!
# Codegen proof: one `Reach` step per emitted instruction

Each lemma runs the instruction at index `k` of the laid-out program and
continues with `Reach` from the resulting state at index `k + 1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem get64_set64 (r : Reg64s) (R S : Reg64) (v : BitVec 64) :
    (r.set64 R v).get64 S = if S = R then v else r.get64 S := by
  cases R <;> cases S <;> simp [Reg64s.set64, Reg64s.get64]

theorem setReg64 (d : MachineData) (R : Reg64) (v : BitVec 64) :
    d.setReg (.low R .W64) v = { d with regs := d.regs.set64 R v } := by
  simp [MachineData.setReg, Reg64s.set]

theorem set64_rsp (r : Reg64s) (v : BitVec 64) : r.set64 .rsp v = { r with rsp := UInt64.ofBitVec v } := rfl

/-- The registers other than `rax` and `rcx` are unchanged. -/
def Scratch (r r' : Reg64s) : Prop := ∀ R, R ≠ .rax → R ≠ .rcx → r'.get64 R = r.get64 R

theorem Scratch.refl (r : Reg64s) : Scratch r r := fun _ _ _ => rfl

theorem Scratch.trans {r r' r'' : Reg64s} (h : Scratch r r') (h' : Scratch r' r'') : Scratch r r'' :=
  fun R h1 h2 => (h' R h1 h2).trans (h R h1 h2)

theorem Scratch.set_rax (r : Reg64s) (v : BitVec 64) : Scratch r (r.set64 .rax v) := by
  intro R h1 h2; rw [get64_set64, ite_f h1]

theorem Scratch.set_rcx (r : Reg64s) (v : BitVec 64) : Scratch r (r.set64 .rcx v) := by
  intro R h1 h2; rw [get64_set64, ite_f h2]

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]
  {Q : MachineState → Prop} {n k : Nat} {s : MachineState}


theorem wpf_done {m : DataMem} {F : Fault → Prop} {R : MachineState → Prop} {t : MachineState} (h : R t) :
    WpF I m F R (.done t) := by simp only [WpF]; exact h

theorem reach_movImm {R : Reg64} {v : BitVec 64} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.mov (.reg (.low R .W64)) (.imm (.int64 (Int64.ofBitVec v))))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 R v }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_movImm (hG.perm hk) (wpf_done (by rw [setReg64]; exact h))

theorem reach_movReg {R S : Reg64} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.mov (.reg (.low R .W64)) (.reg (.low S .W64)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 R (s.data.regs.get64 S) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_movReg (hG.perm hk) (wpf_done (by rw [setReg64]; exact h))

theorem reach_load8 {R B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 8 = some bs)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 R (Mem.ofBytes bs) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_load8 (hG.perm hk) hr (wpf_done (by rw [setReg64]; exact h))

theorem reach_store8 {R B : Reg64} {off : Nat} {old : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 8 = some old)
    (h : Reach I ctl stk Q n ⟨{ s.data with dmem := Mem.storeInt s.data.dmem (BitVec.ofNat 64 ((s.data.regs.get64 B).toNat + off)) 8 (s.data.regs.get64 R).toInt }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_store8 (hG.perm hk) hr (wpf_done h)

theorem reach_load1 {R B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 1 = some bs)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 R ((bs.headD 0).zeroExtend 64) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_load1 (hG.perm hk) hr (wpf_done (by rw [setReg64]; exact h))

theorem reach_store1 {R B : Reg64} {off : Nat} {old : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 1 = some old)
    (h : Reach I ctl stk Q n ⟨{ s.data with dmem := Mem.storeInt s.data.dmem (BitVec.ofNat 64 ((s.data.regs.get64 B).toNat + off)) 1 ((s.data.regs.get64 R).truncate 8).toInt }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_store1 (hG.perm hk) hr (wpf_done h)

/-- A load from unmapped memory: the source is stuck there (`stk`), or the
address is in the guard. -/
theorem reach_load8_none {R B : Reg64} {off : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none) (hA : (s.data.regs.get64 B).toNat + off < 2 ^ 64)
    (hstk : stk) : Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => True) hG hk hpc (Or.inr hstk) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_load8_none (hG.perm hk) hr htop hA trivial

theorem reach_store8_none {R B : Reg64} {off : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none) (hA : (s.data.regs.get64 B).toNat + off < 2 ^ 64)
    (hstk : stk) : Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => True) hG hk hpc (Or.inr hstk) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_store8_none (hG.perm hk) hr htop hA trivial

theorem reach_load1_none {R B : Reg64} {off : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 1 = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none) (hA : (s.data.regs.get64 B).toNat + off < 2 ^ 64)
    (hstk : stk) : Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => True) hG hk hpc (Or.inr hstk) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_load1_none (hG.perm hk) hr htop hA trivial

theorem reach_store1_none {R B : Reg64} {off : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 B).toNat + off) 1 = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none) (hA : (s.data.regs.get64 B).toNat + off < 2 ^ 64)
    (hstk : stk) : Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => True) hG hk hpc (Or.inr hstk) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_store1_none (hG.perm hk) hr htop hA trivial

/-- A binary operation other than `eq`/`ltu` (one instruction). -/
theorem reach_binop1 {op : BinOp} {c : Directive} (hop : op ≠ .eq ∧ op ≠ .ltu) (hc : binop op = [c])
    (hG : Good I prog) (hk : prog[k]? = some c) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : ∀ d, RegRes s.data (s.data.regs.set64 .rax (op.eval (s.data.regs.get64 .rax) (s.data.regs.get64 .rcx))) d →
      Reach I ctl stk Q n ⟨d, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  have : ∃ i, c = .instr i := by
    cases op <;> simp [binop] at hc hop <;> exact ⟨_, hc.symm⟩
  obtain ⟨i, rfl⟩ := this
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact binop_code op hop (hG.perm hk) (fun d hd => wpf_done (h d hd)) _ hc

theorem reach_cmp (hG : Good I prog) (hk : prog[k]? = some (i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : ∀ st : StatusFlags, (st.zf = true ↔ s.data.regs.get64 .rax = s.data.regs.get64 .rcx) →
      (st.cf = true ↔ (s.data.regs.get64 .rax).toNat < (s.data.regs.get64 .rcx).toNat) →
      Reach I ctl stk Q n ⟨{ s.data with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_cmp (hG.perm hk) (fun st h1 h2 => wpf_done (h st h1 h2))

theorem reach_setcc {cc : CondCode} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W8) (.setcc cc (.reg (.low .rax .W8))))) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨s.data.setReg (.low .rax .W8) (BitVec.ofNat 8 (cc.interp s.data.status).toNat), prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_setcc (hG.perm hk) (wpf_done h)

theorem reach_movzxReg {R S : Reg64} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.reg (.low S .W8))))) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n
      ⟨{ s.data with regs := s.data.regs.set64 R (((s.data.regs.get64 S).extractLsb' 0 8).zeroExtend 64) }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_movzxReg (hG.perm hk) (wpf_done (by rw [setReg64]; exact h))

theorem reach_subRsp {m : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat m)))))) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : ∀ d, RegRes s.data (s.data.regs.set64 .rsp (s.data.regs.get64 .rsp - BitVec.ofNat 64 m)) d →
      Reach I ctl stk Q n ⟨d, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_subRsp (hG.perm hk) (fun d hd => wpf_done (h d hd))

theorem reach_addRsp {m : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat m)))))) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : ∀ d, RegRes s.data (s.data.regs.set64 .rsp (s.data.regs.get64 .rsp + BitVec.ofNat 64 m)) d →
      Reach I ctl stk Q n ⟨d, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_addRsp (hG.perm hk) (fun d hd => wpf_done (h d hd))

theorem reach_probe (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0))))) (hpc : s.pc = prog.toExecutable.addrOf k)
    {bs : List (BitVec 8)} (hr : Flat.readBytes (byte s.data.dmem) (s.data.regs.get64 .rsp).toNat 1 = some bs)
    (h : ∀ st, Reach I ctl stk Q n ⟨{ s.data with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_probe (hG.perm hk) hr (fun st => wpf_done (h st))

/-- The probe is a stack access. -/
theorem stackInstr_probe : StackInstr (.regular .W64 .W8 (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RelRegOrMem.addrs, OnStack,
      RegOrMem.addrs, Operand.addrs, atRsp]

/-- An access whose base byte is unmapped and in the guard is a guard
fault: its first unmapped byte is the base. -/
theorem firstUnmapped_base {m : DataMem} {a : BitVec 64} {n : Nat} (hn : 0 < n) (hb : byte m a.toNat = none)
    (hg : I.guardLo ≤ a.toNat ∧ a.toNat < I.stackLo) : FirstUnmappedInGuard I m (accSpan a n) := by
  have := a.isLt
  exact ⟨a.toNat, by rw [accSpan_lower]; exact Nat.le_refl _, by rw [accSpan_upper]; omega, hb,
    fun b h1 h2 => by simp only [accSpan_lower] at h1 h2; omega, hg.1, hg.2⟩

/-- The probe of an unmapped byte in the guard faults. -/
theorem reach_probe_guard (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0))))) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : byte s.data.dmem (s.data.regs.get64 .rsp).toNat = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none)
    (hg : I.guardLo ≤ (s.data.regs.get64 .rsp).toNat ∧ (s.data.regs.get64 .rsp).toNat < I.stackLo) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := GuardFault I s.data.dmem) hG hk hpc (Or.inl fun _ h => ⟨h, stackInstr_probe⟩) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  refine wp_probe_none (hG.perm hk) (mapM_none_of (k := 0) (by decide) (by simpa using hr)) htop ?_
  simp only [GuardFault]
  exact firstUnmapped_base (by decide) hr hg

theorem reach_test (hG : Good I prog)
    (hk : prog[k]? = some (i64 (.test (.reg Reg.rax) (.reg Reg.rax)))) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : ∀ st : StatusFlags, (st.zf = true ↔ s.data.regs.get64 .rax = 0) →
      Reach I ctl stk Q n ⟨{ s.data with status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := fun _ => False) hG hk hpc (Or.inl fun _ h => h.elim) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_test (hG.perm hk) (fun st h1 => wpf_done (h st h1))

end VerifiedCC.Spike.CodegenProof
