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
  keeps `%rsp`, the probe `cmp qword [rsp], 0` keeps every general-purpose register, and
  `xchg [rsp], rbx` keeps `%rsp` (it writes `%rbx` and memory);
* `call_push_r10`: `call r10` stores the end of the instruction at the
  old `%rsp` less 8 and jumps to `%r10`'s old value;
* `probe_access_W8`, `probe_access_W64`: the probe's one data access is
  the load at `%rsp`, at a byte and a quadword width.

The `Good` witnesses constrain every successor, so they hold vacuously of
a tree with none. `RegWritesTests.Run` runs most of the same instructions (all but the
register-to-register `mov rsp, rax`, whose `¬ Good` is already
non-vacuous), and the byte probe with exactly one mapped byte at `%rsp`, from a
concrete state with mapped stack (`Effects.run`, which grants every
access check) and checks that each reaches a successor with the stated
registers, memory and program counter, and adds the register-write paths
the full-width witnesses miss: a zero-extending `%esp` write, a high-byte
write, an AVX move out to a general-purpose register and the 32-bit
zero-count `rep` case. `exe_keeps` applies `step_keeps` to a small
executable whose program counter holds a label and a taken jump.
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
    Good (RspIs 0xFFF8) ((Instr.regular .W64 .W64
      (.call (.rel (.sub (.label l) .after_current_instruction)) false) false).interp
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

/-- `call r10`'s push: the return address `p.upper` at `%rsp - 8`, then
the jump to `%r10` as it was before the call. -/
theorem call_push_r10 (s : MachineData) (p : Std.Rco Int64) :
    (Instr.regular .W64 .W64 (.call (.reg (.low .r10 .W64)) false) false).interp s p fin finJ =
      Kraken.Effects.require_exec_access p (fun _ =>
        ({ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8) } : MachineData).store
          (s.regs.get64 .rsp - 8) (w := .W64) p.upper.toBitVec
          (finJ (.ofBitVec (s.regs.get64 .r10)))) := by
  obtain ⟨a, -, ha, he⟩ := call_push (.reg (.low .r10 .W64)) (fun _ h => by cases h) s p fin finJ
  rw [he, ha _ rfl, get_low64]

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

/-! ## Runs from a concrete state -/

namespace VerifiedCC.Proof.Emit.RegWritesTests.Run
open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.RegWrites

private instance labels : Kraken.Labels := ⟨fun l => if l == "f" then some 0x400100 else none⟩

/-- 32 mapped bytes at `0xFFF0`, the quadword at `0x10000` holding `0x400777`. -/
private def stack : DataMem := Mem.storeInt ((List.replicate 32 0).At 0xFFF0) 0x10000 8 0x400777

private def regs0 : Reg64s :=
  ((({} : Reg64s).set64 .rsp 0x10000).set64 .rbx 0x1111).set64 .r10 0x400200

private def s0 : MachineData := { regs := regs0, dmem := stack }

/-- The instruction occupies `[0x400000, 0x400005)`. -/
private def p0 : Std.Rco Int64 := ⟨0x400000, 0x400005⟩

/-- Run `i` from `s` (choosing `h` for nondeterminism) and test the successor. -/
private def runs (i : Instr) (g : MachineState → Bool) (s : MachineData := s0) (h : UInt64 := 0) : Bool :=
  match (i.interp s p0 (fun d => .done ⟨d, 0⟩) (fun t d => .done ⟨d, t⟩)).run h with
  | .ok st => g st
  | .error _ => false

#guard runs (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 4096))) false)
  fun st => st.data.regs.get64 .rsp == 0xF000
#guard runs (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))) false)
  fun st => st.data.regs.get64 .rsp == 0x10008
-- A direct call: the return slot holds the end of the instruction, and the
-- jump goes to the label.
#guard runs (.regular .W64 .W64 (.call (.rel (.sub (.label "f") .after_current_instruction)) false) false)
  fun st => st.data.regs.get64 .rsp == 0xFFF8 && st.pc == 0x400100 &&
    Mem.loadInt st.data.dmem 0xFFF8 8 == some 0x400005
#guard runs (.regular .W64 .W64 (.call (.reg (.low .r10 .W64)) false) false)
  fun st => st.data.regs.get64 .rsp == 0xFFF8 && st.pc == 0x400200 &&
    Mem.loadInt st.data.dmem 0xFFF8 8 == some 0x400005
-- `call rsp` jumps to `%rsp` as it was before the decrement.
#guard runs (.regular .W64 .W64 (.call (.reg (.low .rsp .W64)) false) false)
  fun st => st.data.regs.get64 .rsp == 0xFFF8 && st.pc == 0x10000
#guard runs (.regular .W64 .W64 .ret false)
  fun st => st.data.regs.get64 .rsp == 0x10008 && st.pc == 0x400777
#guard runs (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))) false)
  fun st => st.data.regs.get64 .rsp == 0x10008 && st.data.regs.get64 .rbx == 0x400777
#guard runs (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem rspTop))) false)
  fun st => st.data.regs.get64 .rsp == 0x10000 && st.data.regs.get64 .rax == 0x400777
#guard runs (.regular .W64 .W64 (.cmp (.mem rspTop) (.imm (.int64 0))) false)
  fun st => st.data.regs == s0.regs
#guard runs (.regular .W64 .W64 (.xchg (.mem rspTop) (.low .rbx .W64)) false)
  fun st => st.data.regs.get64 .rsp == 0x10000 && st.data.regs.get64 .rbx == 0x400777 &&
    Mem.loadInt st.data.dmem 0x10000 8 == some 0x1111
-- `mov esp, eax` clears the upper half of `%rsp`.
#guard runs (.regular .W64 .W32 (.mov (.reg (.low .rsp .W32)) (.regOrMem (.reg (.low .rax .W32)))) false)
  (s := { s0 with regs := (s0.regs.set64 .rsp 0xFFFF000000010000).set64 .rax 0xCCCC000000000123 })
  (fun st => st.data.regs.get64 .rsp == 0x123)
-- `mov bh, 0x22` keeps the rest of `%rbx`.
#guard runs (.regular .W64 .W8 (.mov (.reg .bh) (.imm (.int64 0x22))) false)
  (s := { s0 with regs := s0.regs.set64 .rbx 0xDEADBEEF12341111 })
  (fun st => st.data.regs.get64 .rbx == 0xDEADBEEF12342211)
-- `movq rax, xmm0` writes the low half of `%xmm0` to `%rax`.
#guard runs (.avx .W64 .W128 (.movOut .W64 (.reg (.low .rax .W64)) (.xmm .mm0)))
  (s := { s0 with regs := s0.regs.set64 .rax 0x99,
                  zmms := s0.zmms.set (.xmm .mm0) 0x1122334455667788_99AABBCCDDEEFF00 })
  (fun st => st.data.regs.get64 .rax == 0x99AABBCCDDEEFF00)
-- A 32-bit `rep movsb` with `%ecx = 0`: one choice keeps the registers, the
-- other clears the upper halves of `%rsi`, `%rdi` and `%rcx`.
private def repRegs : Reg64s :=
  ((s0.regs.set64 .rsi 0xAAAA00000000FFF0).set64 .rdi 0xDDDD000000001000).set64 .rcx 0xBBBB000000000000

#guard runs (.regular .W32 .W8 (.movs true) false) (s := { s0 with regs := repRegs })
  (h := 0) (fun st => st.data.regs == repRegs)
#guard runs (.regular .W32 .W8 (.movs true) false) (s := { s0 with regs := repRegs })
  (h := 1) (fun st => st.data.regs.get64 .rsi == 0xFFF0 && st.data.regs.get64 .rdi == 0x1000 &&
    st.data.regs.get64 .rcx == 0 && st.data.regs.get64 .rsp == 0x10000)
-- The byte probe with exactly one mapped byte at `%rsp` succeeds (a wider
-- read would reach unmapped memory).
#guard runs (.regular .W64 .W8 (.cmp (.mem rspTop) (.imm (.int64 0))) false)
  (s := { s0 with dmem := (List.replicate 1 0).At 0x10000 }) (fun st => st.data.regs == s0.regs)
#guard !runs (.regular .W64 .W16 (.cmp (.mem rspTop) (.imm (.int64 0))) false)
  (s := { s0 with dmem := (List.replicate 1 0).At 0x10000 }) (fun _ => true)

/-- A label and a taken `jmp` at the start address; the `add rsp, 8` after
the jump does not run. -/
private def exe : Executable :=
  { startAddr := 0x400000,
    program := [⟨.label "a", 0⟩,
      ⟨.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label "t") .after_current_instruction)) false) false), 5⟩,
      ⟨.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))) false), 4⟩,
      ⟨.label "t", 0⟩,
      ⟨.instr (.regular .W64 .W64 .ret false), 1⟩] }

private def st0 : MachineState := ⟨s0, 0x400000⟩

#guard match (exe.step st0 .done).run 0 with
  | .ok st => st.pc == 0x400009 && st.data.regs.get64 .rsp == 0x10000
  | .error _ => false

/-- `step_keeps` on `exe`: every successor of the step keeps `%rsp`. -/
theorem exe_keeps (P : Perms) (st' : MachineState) (ho : Out P (exe.step st0 .done) (.next st')) :
    st'.data.regs.get64 .rsp = 0x10000 := by
  have hd : exe.directivesAtAddress st0.pc =
      [⟨.label "a", 0⟩, ⟨.instr (.regular .W64 .W64
        (.jmp (.rel (.sub (.label "t") .after_current_instruction)) false) false), 5⟩] := by
    simp (config := { decide := true }) [Kraken.Executable.directivesAtAddress,
      Kraken.Executable.withAddresses, exe, st0]
  have := step_keeps exe P st0 st' (r := .rsp) (by
    rw [hd]; intro d hm i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl <;> cases hi <;> decide) ho
  rw [this]; rfl

end VerifiedCC.Proof.Emit.RegWritesTests.Run
