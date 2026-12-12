/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Wp
import VerifiedCC.Spike.CodegenProof.Bytes
import VerifiedCC.Spike.Codegen

/-!
# Codegen proof: the instructions the generator emits

For each instruction form `Codegen` emits, the outcomes of Kraken's
interpretation under the image's permissions (`WpF`), given that the
execute permission covers the instruction and, for memory accesses, that
the bytes are mapped (or, for the stack probe and stuck accesses, what the
fault is). Flag results the code does not use are left arbitrary, so the
lemmas hold for every `undefined` choice.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen

theorem i64_add_sub (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem bv_sub_eq_zero (a b : BitVec 64) : a - b = 0#64 ↔ a = b := by
  constructor
  · intro h; have := congrArg (· + b) h; simpa [BitVec.sub_add_cancel] using this
  · intro h; subst h; simp

theorem int64_toInt_ofNat (off : Nat) (h : off < 2 ^ 63) : (Int64.ofNat off).toInt = off := by
  simp [Int64.toInt, BitVec.toInt]
  rw [Nat.mod_eq_of_lt (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
  simp; omega

theorem addr_eq (x : BitVec 64) (off : Nat) (h : off < 2 ^ 63) :
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
      ((@BitVec.toAddressSize ⟨.W64⟩ x).signed + 0 + (Int64.ofNat off).toInt)) = x + BitVec.ofNat 64 off := by
  simp [BitVec.toAddressSize, BitVec.take, BitVec.signed, int64_toInt_ofNat off h, BitVec.ofInt_add]

theorem addr_ofNat (x : BitVec 64) (off : Nat) : x + BitVec.ofNat 64 off = BitVec.ofNat 64 (x.toNat + off) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wp_read {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64) (n : UInt64)
    (ok : Unit → Effects) :
    WpF I F Q (Kraken.require_access require_read_access a n ok) ↔ WpF I F Q (ok ()) := by
  unfold Kraken.require_access
  simp only []
  split <;> simp [WpF]

theorem wp_write {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64) (n : UInt64)
    (ok : Unit → Effects) :
    WpF I F Q (Kraken.require_access require_write_access a n ok) ↔ WpF I F Q (ok ()) := by
  unfold Kraken.require_access
  simp only []
  split <;> simp [WpF]

theorem ofInt_ofBytes_list (bs : List (BitVec 8)) (hl : bs.length = 8) :
    BitVec.ofInt 64 (Int.ofBytes (bs.map UInt8.ofBitVec)) = Mem.ofBytes bs := by
  match bs, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => simp only [List.map]; rw [ofInt_ofBytes8, ofBytes_eq]

/-- `[B + off]`. -/
def Ad (B : Reg64) (off : Nat) : AddrExpr := { base := some (.reg B), idx := none, disp := .int64 (Int64.ofNat off) }

theorem atRsp_eq (off : Nat) : atRsp off = Ad .rsp off := rfl
theorem at0_eq (r : Reg64) : at0 r = Ad r 0 := rfl

variable [Kraken.Labels] {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- A 64-bit load from mapped bytes. -/
theorem wp_load8 {R B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = some bs)
    (hn : WpF I F Q (next (s.setReg (.low R .W64) (Mem.ofBytes bs)))) :
    WpF I F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_read]
  have hl := (mapM_range_some 8 bs hr).1
  simp only [Width.bytes, loadInt_some hr]
  rw [ofInt_ofBytes_list bs hl]; exact hn


/-- A load from an unmapped byte faults, at the access's start address. -/
theorem wp_load8_none {R B : Reg64} {off : Nat} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.unmappedLoad (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)))) :
    WpF I F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_read]
  simp only [Width.bytes, loadInt_none hr htop hA, WpF]
  exact hf

/-- A 64-bit store to mapped bytes. -/
theorem wp_store8 {R B : Reg64} {off : Nat} {old : List (BitVec 8)} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = some old)
    (hn : WpF I F Q (next { s with dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 8 (s.regs.get64 R).toInt })) :
    WpF I F Q (Directive.interp (i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_write]
  simp only [Width.bytes, loadInt_some hr]
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn

theorem wp_store8_none {R B : Reg64} {off : Nat} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.unmappedStore (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)))) :
    WpF I F Q (Directive.interp (i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_write]
  simp only [Width.bytes, loadInt_none hr htop hA, WpF]
  exact hf

/-- A byte load, zero-extended. -/
theorem wp_load1 {R B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = some bs)
    (hn : WpF I F Q (next (s.setReg (.low R .W64) ((bs.headD 0).zeroExtend 64)))) :
    WpF I F Q (Directive.interp (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_read]
  have hl := (mapM_range_some 1 bs hr).1
  simp only [Width.bytes, loadInt_some hr]
  match bs, hl with
  | [b], _ => simp only [List.map]; rw [ofInt_ofBytes1]; exact hn

theorem wp_load1_none {R B : Reg64} {off : Nat} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.unmappedLoad (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)))) :
    WpF I F Q (Directive.interp (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_read]
  simp only [Width.bytes, loadInt_none hr htop hA, WpF]
  exact hf

/-- A byte store of the low byte of `R`. -/
theorem wp_store1 {R B : Reg64} {off : Nat} {old : List (BitVec 8)} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = some old)
    (hn : WpF I F Q (next { s with dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 1 ((s.regs.get64 R).truncate 8).toInt })) :
    WpF I F Q (Directive.interp (i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_write]
  simp only [Width.bytes, loadInt_some hr]
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn

theorem wp_store1_none {R B : Reg64} {off : Nat} (hp : I.perms.exec p) (hoff : off < 2 ^ 63)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.unmappedStore (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)))) :
    WpF I F Q (Directive.interp (i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ hoff, addr_ofNat, wp_write]
  simp only [Width.bytes, loadInt_none hr htop hA, WpF]
  exact hf

/-- The stack probe `cmp byte [rsp], 0`: flags only. -/
theorem wp_probe (hp : I.perms.exec p) {bs : List (BitVec 8)}
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = some bs)
    (hn : ∀ st, WpF I F Q (next { s with status := st })) :
    WpF I F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, AddrExpr.interp, atRsp_eq, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ (by decide), addr_ofNat, wp_read]
  simp only [Width.bytes, Nat.add_zero, loadInt_some hr]
  exact hn _

theorem wp_probe_none (hp : I.perms.exec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.unmappedLoad (BitVec.ofNat 64 (s.regs.get64 .rsp).toNat))) :
    WpF I F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, AddrExpr.interp, atRsp_eq, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _ (by decide), addr_ofNat, wp_read]
  simp only [Width.bytes, Nat.add_zero, loadInt_none (A := (s.regs.get64 .rsp).toNat) hr htop (BitVec.isLt _), WpF]
  exact hf

/-- `mov R, imm`. -/
theorem wp_movImm {R : Reg64} {v : BitVec 64} (hp : I.perms.exec p)
    (hn : WpF I F Q (next (s.setReg (.low R .W64) v))) :
    WpF I F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.imm (.int64 (Int64.ofBitVec v))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, MachineData.set,
    ConstExpr.interp!]
  exact ⟨hp, by simpa using hn⟩

/-- `mov R, S`. -/
theorem wp_movReg {R S : Reg64} (hp : I.perms.exec p)
    (hn : WpF I F Q (next (s.setReg (.low R .W64) (s.regs.get64 S)))) :
    WpF I F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.reg (.low S .W64)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp]
  exact ⟨hp, by simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn⟩

/-- The result of a register operation: registers as given, memory and
direction flag unchanged, flags arbitrary. -/
def RegRes (s : MachineData) (regs : Reg64s) (d : MachineData) : Prop :=
  d.regs = regs ∧ d.dmem = s.dmem ∧ d.df = s.df

theorem binop_code (op : BinOp) (h : op ≠ .eq ∧ op ≠ .ltu) (hp : I.perms.exec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rax (op.eval (s.regs.get64 .rax) (s.regs.get64 .rcx))) d →
      WpF I F Q (next d)) :
    ∀ c, binop op = [c] → WpF I F Q (Directive.interp c s p next jmp) := by
  intro c hc
  cases op with
  | eq | ltu => simp at h
  | add | sub | mul | and | or | xor =>
    simp only [binop, List.cons.injEq, and_true] at hc; subst hc
    simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.set, Reg.interp]
    refine ⟨hp, ?_⟩
    first
    | (intro a; apply hn; simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset,
        BitVec.drop, BitVec.take, BinOp.eval, BitVec.add_comm])
    | (intro a b c d; apply hn; simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset,
        BitVec.drop, BitVec.take, BinOp.eval, BitVec.mul_comm])
    | (apply hn; simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset,
        BitVec.drop, BitVec.take, BinOp.eval, BitVec.add_comm])

omit [Kraken.Labels] in
theorem imm_ofNat (n : Nat) : (Int64.ofNat n).toBitVec.truncate 64 = BitVec.ofNat 64 n := by
  simp [Int64.toBitVec_ofNat]

/-- `sub rsp, n`. -/
theorem wp_subRsp {n : Nat} (hp : I.perms.exec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → WpF I F Q (next d)) :
    WpF I F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- `add rsp, n`. -/
theorem wp_addRsp {n : Nat} (hp : I.perms.exec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp + BitVec.ofNat 64 n)) d → WpF I F Q (next d)) :
    WpF I F Q (Directive.interp (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take,
    BitVec.add_comm]

/-- `cmp rax, rcx`. -/
theorem wp_cmp (hp : I.perms.exec p)
    (hn : ∀ st : StatusFlags, (st.zf = true ↔ s.regs.get64 .rax = s.regs.get64 .rcx) →
      (st.cf = true ↔ (s.regs.get64 .rax).toNat < (s.regs.get64 .rcx).toNat) →
      WpF I F Q (next { s with status := st })) :
    WpF I F Q (Directive.interp (i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp]
  refine ⟨hp, hn _ ?_ ?_⟩
  · simp [StatusFlags.from_result, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take,
      bv_sub_eq_zero]
  · simp only [StatusFlags.from_result, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]
    simp only [BitVec.unsigned, bne_iff_ne, ne_eq, BitVec.toNat_sub, Width.bits]
    generalize (s.regs.get64 .rax) = a; generalize (s.regs.get64 .rcx) = b
    simp
    have ha : a.toNat < 18446744073709551616 := a.isLt
    have hb : b.toNat < 18446744073709551616 := b.isLt
    constructor
    · intro h; omega
    · intro h; omega

/-- `setcc cc, al`. -/
theorem wp_setcc {cc : CondCode} (hp : I.perms.exec p)
    (hn : WpF I F Q (next (s.setReg (.low .rax .W8) (BitVec.ofNat 8 (cc.interp s.status).toNat)))) :
    WpF I F Q (Directive.interp (i64 (w := .W8) (.setcc cc (.reg (.low .rax .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.set]
  exact ⟨hp, hn⟩

/-- `movzx R, al`-style: zero-extend the low byte of `S`. -/
theorem wp_movzxReg {R S : Reg64} (hp : I.perms.exec p)
    (hn : WpF I F Q (next (s.setReg (.low R .W64) (((s.regs.get64 S).extractLsb' 0 8).zeroExtend 64)))) :
    WpF I F Q (Directive.interp (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.reg (.low S .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.set, RegOrMem.interp,
    Reg.interp]
  refine ⟨hp, ?_⟩
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn

/-- `test rax, rax`. -/
theorem wp_test (hp : I.perms.exec p)
    (hn : ∀ st : StatusFlags, (st.zf = true ↔ s.regs.get64 .rax = 0) → WpF I F Q (next { s with status := st })) :
    WpF I F Q (Directive.interp (i64 (.test (.reg Reg.rax) (.reg Reg.rax))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp]
  refine ⟨hp, fun af => hn _ ?_⟩
  simp [StatusFlags.from_result, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- `jcc cc, l`. -/
theorem wp_jcc {cc : CondCode} {l : String} (hp : I.perms.exec p)
    (hn : WpF I F Q (if cc.interp s.status then jmp (Kraken.label! l) s else next s)) :
    WpF I F Q (Directive.interp (i64 (w := .W64) (.jcc cc l)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp]
  exact ⟨hp, hn⟩

/-- `jmp l`. -/
theorem wp_jmp {l : String} (hp : I.perms.exec p) (hn : WpF I F Q (jmp (Kraken.label! l) s)) :
    WpF I F Q (Directive.interp (i64 (w := .W64) (.jmp (relTo l))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, relTo, RelRegOrMem.interp,
    ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  simpa [Int64.ofBitVec_toBitVec, i64_add_sub] using hn

/-- `call l`: push the address after the instruction and jump. -/
theorem wp_call {l : String} {old : List (BitVec 8)} (hp : I.perms.exec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = some old)
    (hn : WpF I F Q (jmp (Kraken.label! l) { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8), dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 (s.regs.get64 .rsp - 8).toNat) 8 p.upper.toBitVec.toInt })) :
    WpF I F Q (Directive.interp (i64 (w := .W64) (.call (relTo l))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, relTo, RelRegOrMem.interp,
    ConstExpr.interp!, MachineData.store]
  refine ⟨hp, ?_⟩
  have h8 : (Width.W64.bytesv : BitVec 64) = 8 := by decide
  rw [h8, wp_write]
  simp only [Width.bytes, loadInt_some' hr, Int64.ofBitVec_toBitVec, i64_add_sub]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hn; exact hn

theorem wp_call_none {l : String} (hp : I.perms.exec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.unmappedStore (BitVec.ofNat 64 (s.regs.get64 .rsp - 8).toNat))) :
    WpF I F Q (Directive.interp (i64 (w := .W64) (.call (relTo l))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, relTo, RelRegOrMem.interp,
    ConstExpr.interp!, MachineData.store]
  refine ⟨hp, ?_⟩
  have h8 : (Width.W64.bytesv : BitVec 64) = 8 := by decide
  rw [h8, wp_write]
  simp only [Width.bytes, loadInt_none' hr htop, WpF]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hf; exact hf

/-- `ret`: pop the return address and jump to it. -/
theorem wp_ret {bs : List (BitVec 8)} (hp : I.perms.exec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 8 = some bs)
    (hn : WpF I F Q (jmp (Int64.ofBitVec (Mem.ofBytes bs)) { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) })) :
    WpF I F Q (Directive.interp (i64 (w := .W64) .ret) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.load]
  refine ⟨hp, ?_⟩
  rw [wp_read]
  have hl := (mapM_range_some 8 bs hr).1
  simp only [Width.bytes, loadInt_some' hr]
  rw [ofInt_ofBytes_list bs hl]
  simpa using hn

end VerifiedCC.Spike.CodegenProof
