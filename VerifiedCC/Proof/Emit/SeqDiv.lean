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

end steps

end VerifiedCC.Proof.Emit
