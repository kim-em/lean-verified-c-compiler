/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.SeqMov

/-!
# Register-level correctness of the division core
-/

namespace VerifiedCC.Proof.Emit
open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

theorem setReg_regs (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).regs = s.regs.set r v := rfl
theorem setReg_zmms (s : MachineData) {w : Width} (r : Reg w) (v : w.type) : (s.setReg r v).zmms = s.zmms := rfl
theorem setReg_df (s : MachineData) {w : Width} (r : Reg w) (v : w.type) : (s.setReg r v).df = s.df := rfl
theorem setReg_fsBase (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).fsBase = s.fsBase := rfl
theorem setReg_gsBase (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).gsBase = s.gsBase := rfl
theorem setReg_dmem (s : MachineData) {w : Width} (r : Reg w) (v : w.type) : (s.setReg r v).dmem = s.dmem := rfl

section steps
variable [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- The dividend of a 16/32/64-bit `div`: `rdx:rax` at width `w`. -/
def divN (r : Reg64s) (w : Width) : Nat :=
  (r.get (.low .rdx w)).toNat * 2 ^ w.bits + (r.get (.low .rax w)).toNat

/-- The state after a 16/32/64-bit division writes quotient `q` and remainder `r`. -/
def divRes (s : MachineData) (st : StatusFlags) (w : Width) (q r : BitVec w.bits) : MachineData :=
  { s with status := st, regs := (s.regs.set (.low .rax w) q).set (.low .rdx w) r }

theorem wp_div (w : Width) (hw : w ≠ .W8) (hb : s.regs.get (.low .rcx w) ≠ 0)
    (hq : divN s.regs w / (s.regs.get (.low .rcx w)).toNat < 2 ^ w.bits)
    (hn : ∀ st, WpF I s.dmem F Q (next (divRes s st w
      (.ofNat _ (divN s.regs w / (s.regs.get (.low .rcx w)).toNat))
      (.ofNat _ (divN s.regs w % (s.regs.get (.low .rcx w)).toNat))))) :
    WpF I s.dmem F Q (Operation.interp (address_size := ⟨.W64⟩)
      (Operation.div (w := w) (.reg (.low .rcx w))) p s next jmp) := by
  have h1 : (s.regs.get (.low .rcx w) == 0) = false := by simpa using hb
  have hf : (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat = divN s.regs w := rfl
  cases w
  · exact absurd rfl hw
  all_goals
    simp only [Operation.interp, RegOrMem.interp, Reg.interp]
    rw [hf]
    generalize divN s.regs _ = N at hq hn ⊢
    generalize s.regs.get (.low .rcx _) = B at hq hn h1 ⊢
    have h2 : ∀ m, N / B.toNat < 2 ^ m → ((BitVec.ofNat m (N / B.toNat)).toNat != N / B.toNat) = false := by
      intro m hq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]; simp
    rw [h2 _ hq]
    simp only [h1, Bool.or_false, Bool.false_eq_true, ite_false, wpF_undefined_iff]
    intro st
    have h := hn st
    rw [divRes] at h
    rw [setReg_regs, setReg_regs, setReg_zmms, setReg_zmms, setReg_df, setReg_df, setReg_fsBase,
      setReg_fsBase, setReg_gsBase, setReg_gsBase, setReg_dmem, setReg_dmem]
    exact h

/-- The dividend of a 16/32/64-bit `idiv`: `rdx:rax` at width `w`, signed. -/
def idivN (r : Reg64s) (w : Width) : Int :=
  (r.get (.low .rdx w)).toInt * 2 ^ w.bits + (r.get (.low .rax w)).toNat

theorem wp_idiv (w : Width) (hw : w ≠ .W8) (hb : s.regs.get (.low .rcx w) ≠ 0)
    (hq : (BitVec.ofInt w.bits (idivN s.regs w |>.tdiv (s.regs.get (.low .rcx w)).toInt)).toInt =
      (idivN s.regs w).tdiv (s.regs.get (.low .rcx w)).toInt)
    (hn : ∀ st, WpF I s.dmem F Q (next (divRes s st w
      (.ofInt _ ((idivN s.regs w).tdiv (s.regs.get (.low .rcx w)).toInt))
      (.ofInt _ ((idivN s.regs w).tmod (s.regs.get (.low .rcx w)).toInt))))) :
    WpF I s.dmem F Q (Operation.interp (address_size := ⟨.W64⟩)
      (Operation.idiv (w := w) (.reg (.low .rcx w))) p s next jmp) := by
  have h1 : (s.regs.get (.low .rcx w) == 0) = false := by simpa using hb
  have hf : (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + ((s.regs.get (.low .rax w)).toNat : Int) =
    idivN s.regs w := rfl
  cases w
  · exact absurd rfl hw
  all_goals
    simp only [Operation.interp, RegOrMem.interp]
    rw [hf]
    generalize idivN s.regs _ = N at hq hn ⊢
    generalize s.regs.get (.low .rcx _) = B at hq hn h1 ⊢
    have h2 : ∀ m, (BitVec.ofInt m (N.tdiv B.toInt)).toInt = N.tdiv B.toInt →
        ((BitVec.ofInt m (N.tdiv B.toInt)).toInt != N.tdiv B.toInt) = false := by
      intro m hq; rw [hq]; simp
    rw [h2 _ hq]
    simp only [h1, Bool.or_false, Bool.false_eq_true, ite_false, wpF_undefined_iff]
    intro st
    have h := hn st
    rw [divRes] at h
    rw [setReg_regs, setReg_regs, setReg_zmms, setReg_zmms, setReg_df, setReg_df, setReg_fsBase,
      setReg_fsBase, setReg_gsBase, setReg_gsBase, setReg_dmem, setReg_dmem]
    exact h

end steps

section instrs
variable [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `xor edx, edx`. -/
theorem wp_xor_edx (hp : I.canExec p)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rdx 0, status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.xor (.reg (r32 .rdx)) (.reg (r32 .rdx)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  refine ⟨hp, fun _ => ?_⟩
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate Width.W32.bits (s.regs.get64 Reg64.rdx) ^^^
      BitVec.truncate Width.W32.bits (s.regs.get64 Reg64.rdx)) = 0 := by simp
  rw [h0]
  exact hn _

/-- `movsx R32, S8`. -/
theorem wp_movsx32_8 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((((s.regs.get64 S).truncate 8).signExtend 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp
      (i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 R)) (.reg (rw .W8 S)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, rw, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `movsx R32, S16`. -/
theorem wp_movsx32_16 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((((s.regs.get64 S).truncate 16).signExtend 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp
      (i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 R)) (.reg (rw .W16 S)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, rw, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `cdq`. -/
theorem wp_cdq (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rdx ((((s.regs.get64 .rax).truncate 32).sshiftRight 31).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) .cwd) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    MachineData.set, MachineData.setReg, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `cqo`. -/
theorem wp_cqo (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rdx ((s.regs.get64 .rax).sshiftRight 63) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) .cwd) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    MachineData.set, MachineData.setReg, set_low64, get_low64]
  exact ⟨hp, hn⟩

end instrs

end VerifiedCC.Proof.Emit
