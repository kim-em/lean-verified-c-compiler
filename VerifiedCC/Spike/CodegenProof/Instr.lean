/-
Copyright (c) 2026 Lean FRO, LLC.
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

theorem addr_eq (x : BitVec 64) (off : Nat) :
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
      ((@BitVec.toAddressSize ⟨.W64⟩ x).signed + 0 + (Int64.ofNat off).toInt)) = x + BitVec.ofNat 64 off := by
  simp only [BitVec.toAddressSize, BitVec.take, BitVec.signed, Width.bits, Int.add_zero, BitVec.ofInt_add,
    BitVec.ofInt_toInt, Int64.toInt]
  simp [Int64.toBitVec_ofNat]

theorem addr_ofNat (x : BitVec 64) (off : Nat) : x + BitVec.ofNat 64 off = BitVec.ofNat 64 (x.toNat + off) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The span Kraken's `require_access` checks first for an `n`-byte access
at `a`: `[a, a + n)`, cut at the end of the address space. -/
def accSpan (a : BitVec 64) (n : Nat) : Std.Rco Kraken.AddressBound :=
  ⟨a.toFin.castSucc, ⟨min (a.toNat + n) (2 ^ 64), by have := a.isLt; simp [UInt64.size]; omega⟩⟩

theorem accSpan_lower (a : BitVec 64) (n : Nat) : (accSpan a n).lower.val = a.toNat := rfl

theorem accSpan_upper (a : BitVec 64) (n : Nat) : (accSpan a n).upper.val = min (a.toNat + n) (2 ^ 64) := rfl

/-- An access whose bytes are all mapped passes the permission check. -/
theorem wp_access_ok {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop}
    {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (hacc : ∀ span ok, SpanMapped m span → (WpF I m F Q (acc span ok) ↔ WpF I m F Q (ok ())))
    (a : BitVec 64) (n : UInt64) (hr' : (Flat.readBytes (byte m) a.toNat n.toNat).isSome)
    (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access acc a n ok) ↔ WpF I m F Q (ok ()) := by
  obtain ⟨bs, hr⟩ := Option.isSome_iff_exists.mp hr'
  obtain ⟨hl, hk⟩ := mapM_range_some n.toNat bs hr
  have hmap : ∀ x, a.toNat ≤ x → x < a.toNat + n.toNat → (byte m x).isSome := fun x h1 h2 => by
    have := hk (x - a.toNat) (by omega)
    rw [show a.toNat + (x - a.toNat) = x by omega, List.getElem?_eq_getElem (by omega)] at this
    rw [this]; rfl
  have hA : a.toNat + n.toNat ≤ 2 ^ 64 := by
    by_cases h0 : n.toNat = 0
    · have := a.isLt; omega
    · have := hmap (a.toNat + n.toNat - 1) (by omega) (by omega)
      cases hb : byte m (a.toNat + n.toNat - 1) with
      | none => rw [hb] at this; cases this
      | some b => have := byte_lt hb; omega
  unfold Kraken.require_access
  rw [dite_eq_left (by simpa [UInt64.size] using hA)]
  exact hacc _ _ fun x h1 h2 => hmap x (by simpa using h1) (by simpa using h2)

/-- An access that reaches an unmapped byte is refused: its first span,
`accSpan a n`, is not all mapped (the last byte of the address space is
unmapped, so this holds of a wrapping access too). -/
theorem wp_access_none {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop}
    {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects} {G : Std.Rco Kraken.AddressBound → Prop}
    (hacc : ∀ span ok, ¬ SpanMapped m span → G span → WpF I m F Q (acc span ok))
    (a : BitVec 64) (n : UInt64) (hr : Flat.readBytes (byte m) a.toNat n.toNat = none)
    (htop : byte m (2 ^ 64 - 1) = none) (hf : G (accSpan a n.toNat)) (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access acc a n ok) := by
  obtain ⟨k, hk, hb⟩ := mapM_range_none n.toNat hr
  have ha := a.isLt
  have hns : ¬ SpanMapped m (accSpan a n.toNat) := by
    intro h
    by_cases hw : a.toNat + k < 2 ^ 64
    · have := h (a.toNat + k) (by rw [accSpan_lower]; omega) (by rw [accSpan_upper]; omega)
      rw [hb] at this; cases this
    · have := h (2 ^ 64 - 1) (by rw [accSpan_lower]; omega) (by rw [accSpan_upper]; omega)
      rw [htop] at this; cases this
  unfold Kraken.require_access
  by_cases hs : a.toFin.castSucc.val + n.toNat ≤ UInt64.size
  · rw [dite_eq_left hs]
    have he : (⟨a.toFin.castSucc, ⟨a.toFin.castSucc.val + n.toNat, Nat.lt_succ_of_le hs⟩⟩ :
        Std.Rco Kraken.AddressBound) = accSpan a n.toNat := by
      simp only [accSpan, Std.Rco.mk.injEq, true_and]
      apply Fin.ext; simp only [Fin.val_castSucc]
      have : a.toFin.val = a.toNat := rfl
      simp [UInt64.size] at hs ⊢; omega
    rw [he]; exact hacc _ _ hns hf
  · rw [dite_eq_right hs]
    have he : (⟨a.toFin.castSucc, Fin.last UInt64.size⟩ : Std.Rco Kraken.AddressBound) = accSpan a n.toNat := by
      simp only [accSpan, Std.Rco.mk.injEq, true_and]
      apply Fin.ext
      simp [UInt64.size] at hs ⊢; omega
    rw [he]; exact hacc _ _ hns hf

theorem wp_read {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64) (n : UInt64)
    (hr : (Flat.readBytes (byte m) a.toNat n.toNat).isSome) (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access require_read_access a n ok) ↔ WpF I m F Q (ok ()) :=
  wp_access_ok (fun _ _ h => by simp only [WpF]; exact ⟨fun h' => h'.1 h, fun h' => ⟨fun _ => h', fun h'' => absurd h h''⟩⟩) a n hr ok

theorem wp_write {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (hro : I.readOnly = [])
    (a : BitVec 64) (n : UInt64)
    (hr : (Flat.readBytes (byte m) a.toNat n.toNat).isSome) (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access require_write_access a n ok) ↔ WpF I m F Q (ok ()) :=
  have hw := Image.spanWritable_of_nil hro
  wp_access_ok (fun span _ h => by
    simp only [WpF]
    exact ⟨fun h' => h'.1 ⟨h, hw span⟩, fun h' => ⟨fun _ => h', fun h'' => absurd ⟨h, hw span⟩ h''⟩⟩) a n hr ok

theorem wp_read_none {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64) (n : UInt64)
    (hr : Flat.readBytes (byte m) a.toNat n.toNat = none) (htop : byte m (2 ^ 64 - 1) = none)
    (hf : F (.noRead (accSpan a n.toNat))) (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access require_read_access a n ok) :=
  wp_access_none (G := fun sp => F (.noRead sp)) (fun _ _ h hg => by simp only [WpF]; exact ⟨fun h' => absurd h' h, fun _ => hg⟩)
    a n hr htop hf ok

theorem wp_write_none {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64) (n : UInt64)
    (hr : Flat.readBytes (byte m) a.toNat n.toNat = none) (htop : byte m (2 ^ 64 - 1) = none)
    (hf : F (.noWrite (accSpan a n.toNat))) (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access require_write_access a n ok) :=
  wp_access_none (G := fun sp => F (.noWrite sp)) (fun _ _ h hg => by simp only [WpF]; exact ⟨fun h' => absurd h'.1 h, fun _ => hg⟩)
    a n hr htop hf ok

/-- A mapped access at a natural-number address lies below `2 ^ 64`. -/
theorem readBytes_ofNat {m : DataMem} {A n : Nat} {bs : List (BitVec 8)} (hr : Flat.readBytes (byte m) A n = some bs)
    (hn : 0 < n) : Flat.readBytes (byte m) (BitVec.ofNat 64 A).toNat n = some bs := by
  obtain ⟨hl, hk⟩ := mapM_range_some n bs hr
  have := hk 0 hn
  rw [List.getElem?_eq_getElem (by omega), Nat.add_zero] at this
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (byte_lt this)]; exact hr

theorem readBytes_ofNat_none {m : DataMem} {A n : Nat} (hr : Flat.readBytes (byte m) A n = none)
    (hA : A < 2 ^ 64) : Flat.readBytes (byte m) (BitVec.ofNat 64 A).toNat n = none := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA]; exact hr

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
theorem wp_load8 {R B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = some bs)
    (hn : WpF I s.dmem F Q (next (s.setReg (.low R .W64) (Mem.ofBytes bs)))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  have hl := (mapM_range_some 8 bs hr).1
  simp only [Width.bytes, loadInt_some hr]
  rw [ofInt_ofBytes_list bs hl]; exact hn


/-- A load from an unmapped byte faults, at the access's start address. -/
theorem wp_load8_none {R B : Reg64} {off : Nat} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.noRead (accSpan (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 8))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  exact wp_read_none _ _ (readBytes_ofNat_none hr hA) htop hf _

/-- A 64-bit store to mapped bytes. -/
theorem wp_store8 {R B : Reg64} {off : Nat} {old : List (BitVec 8)} (hro : I.readOnly = []) (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = some old)
    (hn : WpF I s.dmem F Q (next { s with dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 8 (s.regs.get64 R).toInt })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_write hro _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, loadInt_some hr]
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn

theorem wp_store8_none {R B : Reg64} {off : Nat} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.noWrite (accSpan (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 8))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  exact wp_write_none _ _ (readBytes_ofNat_none hr hA) htop hf _

/-- A byte load, zero-extended. -/
theorem wp_load1 {R B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = some bs)
    (hn : WpF I s.dmem F Q (next (s.setReg (.low R .W64) ((bs.headD 0).zeroExtend 64)))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  have hl := (mapM_range_some 1 bs hr).1
  simp only [Width.bytes, loadInt_some hr]
  match bs, hl with
  | [b], _ => simp only [List.map]; rw [ofInt_ofBytes1]; exact hn

theorem wp_load1_none {R B : Reg64} {off : Nat} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.noRead (accSpan (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 1))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  exact wp_read_none _ _ (readBytes_ofNat_none hr hA) htop hf _

/-- A byte store of the low byte of `R`. -/
theorem wp_store1 {R B : Reg64} {off : Nat} {old : List (BitVec 8)} (hro : I.readOnly = []) (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = some old)
    (hn : WpF I s.dmem F Q (next { s with dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 1 ((s.regs.get64 R).truncate 8).toInt })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_write hro _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, loadInt_some hr]
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn

theorem wp_store1_none {R B : Reg64} {off : Nat} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.noWrite (accSpan (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 1))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.store, MachineData.set, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  exact wp_write_none _ _ (readBytes_ofNat_none hr hA) htop hf _

/-- The stack probe `cmp byte [rsp], 0`: flags only. -/
theorem wp_probe (hp : I.canExec p) {bs : List (BitVec 8)}
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = some bs)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, atRsp_eq, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, Nat.add_zero, loadInt_some hr]
  exact hn _

theorem wp_probe_none (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 1 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noRead (accSpan (s.regs.get64 .rsp) 1))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.load, MachineData.set, MachineData.linear, AddrExpr.interp, atRsp_eq, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  simp only [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact wp_read_none _ _ hr htop hf _

/-- `mov R, imm`. -/
theorem wp_movImm {R : Reg64} {v : BitVec 64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next (s.setReg (.low R .W64) v))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.imm (.int64 (Int64.ofBitVec v))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, MachineData.set,
    ConstExpr.interp!]
  exact ⟨hp, by simpa using hn⟩

/-- `mov R, S`. -/
theorem wp_movReg {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next (s.setReg (.low R .W64) (s.regs.get64 S)))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.reg (.low R .W64)) (.reg (.low S .W64)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp]
  exact ⟨hp, by simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn⟩

/-- The result of a register operation: registers as given, memory and
direction flag unchanged, flags arbitrary. -/
def RegRes (s : MachineData) (regs : Reg64s) (d : MachineData) : Prop :=
  d.regs = regs ∧ d.dmem = s.dmem ∧ d.df = s.df

theorem binop_code (op : BinOp) (h : op ≠ .eq ∧ op ≠ .ltu) (hp : I.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rax (op.eval (s.regs.get64 .rax) (s.regs.get64 .rcx))) d →
      WpF I s.dmem F Q (next d)) :
    ∀ c, binop op = [c] → WpF I s.dmem F Q (Directive.interp c s p next jmp) := by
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
theorem wp_subRsp {n : Nat} (hp : I.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp - BitVec.ofNat 64 n)) d → WpF I s.dmem F Q (next d)) :
    WpF I s.dmem F Q (Directive.interp (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- `add rsp, n`. -/
theorem wp_addRsp {n : Nat} (hp : I.canExec p)
    (hn : ∀ d, RegRes s (s.regs.set64 .rsp (s.regs.get64 .rsp + BitVec.ofNat 64 n)) d → WpF I s.dmem F Q (next d)) :
    WpF I s.dmem F Q (Directive.interp (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, Reg.interp, ConstExpr.interp!]
  refine ⟨hp, hn _ ?_⟩
  simp [RegRes, MachineData.setReg, Reg64s.set, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take,
    BitVec.add_comm]

/-- `cmp rax, rcx`. -/
theorem wp_cmp (hp : I.canExec p)
    (hn : ∀ st : StatusFlags, (st.zf = true ↔ s.regs.get64 .rax = s.regs.get64 .rcx) →
      (st.cf = true ↔ (s.regs.get64 .rax).toNat < (s.regs.get64 .rcx).toNat) →
      WpF I s.dmem F Q (next { s with status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx))) s p next jmp) := by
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
theorem wp_setcc {cc : CondCode} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next (s.setReg (.low .rax .W8) (BitVec.ofNat 8 (cc.interp s.status).toNat)))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W8) (.setcc cc (.reg (.low .rax .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.set]
  exact ⟨hp, hn⟩

/-- `movzx R, al`-style: zero-extend the low byte of `S`. -/
theorem wp_movzxReg {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next (s.setReg (.low R .W64) (((s.regs.get64 S).extractLsb' 0 8).zeroExtend 64)))) :
    WpF I s.dmem F Q (Directive.interp (i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.reg (.low S .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.set, RegOrMem.interp,
    Reg.interp]
  refine ⟨hp, ?_⟩
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take] using hn

/-- `test rax, rax`. -/
theorem wp_test (hp : I.canExec p)
    (hn : ∀ st : StatusFlags, (st.zf = true ↔ s.regs.get64 .rax = 0) → WpF I s.dmem F Q (next { s with status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.test (.reg Reg.rax) (.reg Reg.rax))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp, Reg.interp]
  refine ⟨hp, fun af => hn _ ?_⟩
  simp [StatusFlags.from_result, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

/-- `jcc cc, l`. -/
theorem wp_jcc {cc : CondCode} {l : String} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (if cc.interp s.status then jmp (Kraken.label! l) s else next s)) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.jcc cc l)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp]
  exact ⟨hp, hn⟩

/-- `jmp l`. -/
theorem wp_jmp {l : String} (hp : I.canExec p) (hn : WpF I s.dmem F Q (jmp (Kraken.label! l) s)) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.jmp (relTo l) false)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, relTo, RelRegOrMem.interp,
    ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  simpa [Int64.ofBitVec_toBitVec, i64_add_sub] using hn

/-- `call l`: push the address after the instruction and jump. -/
theorem wp_call {l : String} {old : List (BitVec 8)} (hro : I.readOnly = []) (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = some old)
    (hn : WpF I s.dmem F Q (jmp (Kraken.label! l) { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8), dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 (s.regs.get64 .rsp - 8).toNat) 8 p.upper.toBitVec.toInt })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.call (relTo l) false)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, relTo, RelRegOrMem.interp,
    ConstExpr.interp!, MachineData.store]
  refine ⟨hp, ?_⟩
  have h8 : (Width.W64.bytesv : BitVec 64) = 8 := by decide
  rw [h8]
  refine (wp_write hro _ _ ?_ _).mpr ?_
  · exact hr.symm ▸ rfl
  simp only [Width.bytes, loadInt_some' hr, Int64.ofBitVec_toBitVec, i64_add_sub]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hn; exact hn

theorem wp_call_none {l : String} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.call (relTo l) false)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, relTo, RelRegOrMem.interp,
    ConstExpr.interp!, MachineData.store]
  refine ⟨hp, ?_⟩
  have h8 : (Width.W64.bytesv : BitVec 64) = 8 := by decide
  rw [h8]
  exact wp_write_none _ _ hr htop hf _

/-- `ret`: pop the return address and jump to it. -/
theorem wp_ret {bs : List (BitVec 8)} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 8 = some bs)
    (hn : WpF I s.dmem F Q (jmp (Int64.ofBitVec (Mem.ofBytes bs)) { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) .ret) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.load]
  refine ⟨hp, ?_⟩
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact hr.symm ▸ rfl
  have hl := (mapM_range_some 8 bs hr).1
  simp only [Width.bytes, loadInt_some' hr]
  rw [ofInt_ofBytes_list bs hl]
  simpa using hn

end VerifiedCC.Spike.CodegenProof
