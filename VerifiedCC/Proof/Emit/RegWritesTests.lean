/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.RegWrites

/-!
# Tests of the classifier against Kraken (milestone 11, S1b1)

Hand-built instruction witnesses for `VerifiedCC/Proof/Emit/RegWrites.lean`:

* `sub_4096`, `add_8`, `call_rel_8`, `call_reg_8`, `ret_8`: from a state
  with `%rsp = 0x10000`, every successor of `sub rsp, 4096`, `add rsp, 8`,
  a direct and a register `call`, and `ret` has `%rsp` at `0xF000`,
  `0x10008`, `0xFFF8` (both calls) and `0x10008`;
* `add_moves_rsp`, `mov_rsp_moves`, `pop_moves_rsp`: the omission premise
  of `Instr.keeps` is needed: `add rsp, 8` and `mov rsp, rax` (with `%rax`
  different from `%rsp`) do not keep `%rsp`, and the classifier lists it
  for them and for `pop`;
* `mov_load_keeps`, `probe_keeps`, `xchg_keeps_rsp`: `mov rax, [rsp]`
  keeps `%rsp`, the probe `cmp qword [rsp], 0` keeps every register, and
  `xchg [rsp], rbx` keeps `%rsp` (it writes `%rbx` and memory);
* `probe_access_W8`, `probe_access_W64`: the probe's only access is the
  load at `%rsp`, at a byte and a quadword width.
-/

namespace VerifiedCC.Proof.Emit.RegWritesTests
open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.RegWrites

variable [Kraken.Labels] [SymbolResolver]

/-- The successor's `%rsp` is `x`. -/
abbrev RspIs (x : BitVec 64) : MachineState → Prop := fun t => t.data.regs.get64 .rsp = x

/-- Ending at the successor with its state as it is. -/
abbrev fin : MachineData → Effects := fun d => .done ⟨d, 0⟩
abbrev finJ : Int64 → MachineData → Effects := fun t d => .done ⟨d, t⟩

theorem sub_4096 (s : MachineData) (hs : s.regs.get64 .rsp = 0x10000) (p : Std.Rco Int64) :
    Good (RspIs 0xF000)
      ((Instr.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 4096))) false).interp
        s p fin finJ) :=
  sub_rsp_moves 4096 s p fin finJ fun d hd => by
    show d.regs.get64 .rsp = 0xF000
    rw [hd, hs]; decide

theorem add_8 (s : MachineData) (hs : s.regs.get64 .rsp = 0x10000) (p : Std.Rco Int64) :
    Good (RspIs 0x10008)
      ((Instr.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))) false).interp
        s p fin finJ) :=
  add_rsp_moves 8 s p fin finJ fun d hd => by
    show d.regs.get64 .rsp = 0x10008
    rw [hd, hs]; decide

theorem call_rel_8 (s : MachineData) (hs : s.regs.get64 .rsp = 0x10000) (p : Std.Rco Int64)
    (l : Kraken.Label) :
    Good (RspIs 0xFFF8) ((Instr.regular .W64 .W64 (.call (.rel (.label l)) false) false).interp
      s p fin finJ) :=
  call_rsp_moves _ (fun _ h => by cases h) s p fin finJ fun _ d hd => by
    show d.regs.get64 .rsp = 0xFFF8
    rw [hd, hs]; decide

theorem call_reg_8 (s : MachineData) (hs : s.regs.get64 .rsp = 0x10000) (p : Std.Rco Int64) :
    Good (RspIs 0xFFF8) ((Instr.regular .W64 .W64 (.call (.reg .r10) false) false).interp
      s p fin finJ) :=
  call_rsp_moves _ (fun _ h => by cases h) s p fin finJ fun _ d hd => by
    show d.regs.get64 .rsp = 0xFFF8
    rw [hd, hs]; decide

theorem ret_8 (s : MachineData) (hs : s.regs.get64 .rsp = 0x10000) (p : Std.Rco Int64) :
    Good (RspIs 0x10008) ((Instr.regular .W64 .W64 .ret false).interp s p fin finJ) :=
  ret_rsp_moves s p fin finJ fun _ d hd => by
    show d.regs.get64 .rsp = 0x10008
    rw [hd, hs]; decide

/-- `add rsp, 8` does not keep `%rsp`, and the classifier lists it. -/
theorem add_moves_rsp (s : MachineData) (p : Std.Rco Int64) :
    Reg64.rsp ∈ Instr.regWrites (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))) false) ∧
    ¬ Good (RspIs (s.regs.get64 .rsp))
      ((Instr.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))) false).interp
        s p fin finJ) := by
  refine ⟨by decide, ?_⟩
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, Good,
    RspIs, MachineData.setReg, set_low64, get_low64, get64_set64_same, ConstExpr.interp!]
  intro h
  simp [Width.bits] at h

/-- `mov rsp, rax` with `%rax ≠ %rsp` does not keep `%rsp`, and the
classifier lists it. -/
theorem mov_rsp_moves (s : MachineData) (p : Std.Rco Int64)
    (hne : s.regs.get64 .rax ≠ s.regs.get64 .rsp) :
    Reg64.rsp ∈ Instr.regWrites (.regular .W64 .W64 (.mov (.reg (.low .rsp .W64)) (.reg (.low .rax .W64))) false) ∧
    ¬ Good (RspIs (s.regs.get64 .rsp))
      ((Instr.regular .W64 .W64 (.mov (.reg (.low .rsp .W64)) (.reg (.low .rax .W64))) false).interp
        s p fin finJ) := by
  refine ⟨by decide, ?_⟩
  simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, Good,
    RspIs, MachineData.setReg, set_low64, get_low64, get64_set64_same]
  exact hne

omit [Kraken.Labels] [SymbolResolver] in
/-- `pop rbx` writes `%rsp`, so the classifier lists it. -/
theorem pop_moves_rsp :
    Reg64.rsp ∈ Instr.regWrites (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))) false) := by
  decide

/-- `mov rax, [rsp]` keeps `%rsp`. -/
theorem mov_load_keeps (s : MachineData) (p : Std.Rco Int64) :
    Good (RspIs (s.regs.get64 .rsp))
      ((Instr.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem rspTop))) false).interp
        s p fin finJ) :=
  Instr.keeps (v := s.regs.get64 .rsp) _ (by decide) s rfl p fin finJ (fun _ hd => hd) (fun _ _ hd => hd)

/-- The probe keeps every general-purpose register. -/
theorem probe_keeps (r : Reg64) (s : MachineData) (p : Std.Rco Int64) :
    Good (fun t => t.data.regs.get64 r = s.regs.get64 r)
      ((Instr.regular .W64 .W64 (.cmp (.mem rspTop) (.imm (.int64 0))) false).interp s p fin finJ) :=
  Instr.keeps (v := s.regs.get64 r) _ (by simp [Instr.regWrites, Operation.regWrites]) s rfl p
    fin finJ (fun _ hd => hd) (fun _ _ hd => hd)

/-- `xchg [rsp], rbx` keeps `%rsp`: it writes `%rbx` and memory. -/
theorem xchg_keeps_rsp (s : MachineData) (p : Std.Rco Int64) :
    Good (RspIs (s.regs.get64 .rsp))
      ((Instr.regular .W64 .W64 (.xchg (.mem rspTop) (.low .rbx .W64)) false).interp s p fin finJ) :=
  Instr.keeps (v := s.regs.get64 .rsp) _ (by decide) s rfl p fin finJ (fun _ hd => hd) (fun _ _ hd => hd)

theorem probe_access_W8 (s : MachineData) (p : Std.Rco Int64) :
    ∃ f : Width.W8.type → MachineData → Effects,
      (Instr.regular .W64 .W8 (.cmp (.mem rspTop) (.imm (.int64 0))) false).interp s p fin finJ =
        Kraken.Effects.require_exec_access p (fun _ => s.load (s.regs.get64 .rsp) .W8 f) ∧
      ∀ x d, ∃ st, f x d = fin { d with status := st } :=
  probe_access _ s p fin finJ

theorem probe_access_W64 (s : MachineData) (p : Std.Rco Int64) :
    ∃ f : Width.W64.type → MachineData → Effects,
      (Instr.regular .W64 .W64 (.cmp (.mem rspTop) (.imm (.int64 0))) false).interp s p fin finJ =
        Kraken.Effects.require_exec_access p (fun _ => s.load (s.regs.get64 .rsp) .W64 f) ∧
      ∀ x d, ∃ st, f x d = fin { d with status := st } :=
  probe_access _ s p fin finJ

end VerifiedCC.Proof.Emit.RegWritesTests
