/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Instr

/-!
# Emission proof toolkit: memory accesses and moves of every width

The forms emission's sequences use (`Backend/X64/Frame.lean`,
`Backend/X64/Seq.lean`), for images that may have read-only data: a write
needs its bytes mapped and outside `Image.readOnly` (`hW`), not an image
without read-only data as the spike's lemmas assume.

* Generic accesses: `wp_mload` (Kraken's `MachineData.load` of `w.bytes`
  mapped bytes) and `wp_mstore` (`MachineData.store` to mapped, writable
  bytes).
* Addresses: `addrI_eq` (`[B + d]`, any `Int` displacement, modulo `2^64`),
  `addrIdx_eq` (`[B + I*scale + d]`), `addrRip_eq` (`[rip + l - end]` is
  `label! l`).
* Instructions: loads (`movzx` W8/W16 into a 32-bit register, 32-bit and
  64-bit `mov`), stores of `al`/`ax`/`eax`/`rax`, the `lea` forms, register
  moves, immediates, the register zero- and sign-extensions and `cbw`, the
  64-bit `add` of two registers.

Loaded values are stated through `leVal`: the `w`-bit little-endian value
of the bytes, which Kraken's `Mem.loadInt` computes.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/-! ### Values of registers -/

theorem get64_set64_same (r : Reg64s) (R : Reg64) (v : BitVec 64) : (r.set64 R v).get64 R = v := by
  cases R <;> simp [Reg64s.set64, Reg64s.get64]

theorem get64_set64_other (r : Reg64s) {R S : Reg64} (h : S ≠ R) (v : BitVec 64) :
    (r.set64 R v).get64 S = r.get64 S := by
  cases R <;> cases S <;> first | exact absurd rfl h | simp [Reg64s.set64, Reg64s.get64]

theorem get_low64 (r : Reg64s) (R : Reg64) : r.get (.low R .W64) = r.get64 R := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

theorem set_low64 (r : Reg64s) (R : Reg64) (v : BitVec 64) : r.set (.low R .W64) v = r.set64 R v := rfl

theorem set_low32 (r : Reg64s) (R : Reg64) (v : BitVec 32) : r.set (.low R .W32) v = r.set64 R (v.zeroExtend 64) := rfl

theorem get_low (r : Reg64s) (R : Reg64) (w : Width) : r.get (.low R w) = (r.get64 R).truncate w.bits := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]

/-! ### Generic accesses -/

/-- The `w`-bit little-endian value of bytes, as Kraken's load computes it. -/
def leVal (w : Width) (bs : List (BitVec 8)) : BitVec w.bits := BitVec.ofInt w.bits (Int.ofBytes (bs.map UInt8.ofBitVec))

theorem leVal_64 (bs : List (BitVec 8)) (hl : bs.length = 8) : leVal .W64 bs = ofBytes bs :=
  ofInt_ofBytes_list bs hl

theorem uint64_ofNat_bytes (w : Width) : (UInt64.ofNat w.bytes).toNat = w.bytes := by
  cases w <;> rfl

/-- An access whose bytes are all mapped passes the permission check; the
continuation is told the span's bounds. -/
theorem wp_access_ok' {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop}
    {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects} (a : BitVec 64) (n : UInt64)
    (hacc : ∀ span ok, SpanMapped m span → span.lower.val = a.toNat → span.upper.val = a.toNat + n.toNat →
      (WpF I m F Q (acc span ok) ↔ WpF I m F Q (ok ())))
    (hr' : (readBytes (byte m) a.toNat n.toNat).isSome)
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
  exact hacc _ _ (fun x h1 h2 => hmap x (by simpa using h1) (by simpa using h2)) rfl rfl

/-- A write of mapped bytes none of which is read-only passes. -/
theorem wp_write' {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop}
    (a : BitVec 64) (n : UInt64) (hr : (readBytes (byte m) a.toNat n.toNat).isSome)
    (hW : ∀ x, a.toNat ≤ x → x < a.toNat + n.toNat → ¬ I.ReadOnlyAt x) (ok : Unit → Effects) :
    WpF I m F Q (Kraken.require_access require_write_access a n ok) ↔ WpF I m F Q (ok ()) :=
  wp_access_ok' a n (fun span _ h hl hu => by
    have hw : I.SpanWritable span := fun x h1 h2 => hW x (hl ▸ h1) (hu ▸ h2)
    simp only [WpF]
    exact ⟨fun h' => h'.1 ⟨h, hw⟩, fun h' => ⟨fun _ => h', fun h'' => absurd ⟨h, hw⟩ h''⟩⟩) hr ok

variable {I : Image} {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- Kraken's load of `w` mapped bytes. -/
theorem wp_mload {w : Width} {a : BitVec 64} {bs : List (BitVec 8)}
    (hr : readBytes (byte s.dmem) a.toNat w.bytes = some bs) {ret : w.type → MachineData → Effects}
    (hn : WpF I s.dmem F Q (ret (leVal w bs) s)) : WpF I s.dmem F Q (s.load a w ret) := by
  unfold MachineData.load
  refine (wp_read _ _ ?_ _).mpr ?_
  · rw [uint64_ofNat_bytes]; rw [hr]; rfl
  · simp only [loadInt_some' hr]; exact hn

/-- Kraken's store of `w` bytes to mapped bytes none of which is read-only. -/
theorem wp_mstore {w : Width} {a : BitVec 64} {old : List (BitVec 8)} {v : w.type}
    (hr : readBytes (byte s.dmem) a.toNat w.bytes = some old)
    (hW : ∀ x, a.toNat ≤ x → x < a.toNat + w.bytes → ¬ I.ReadOnlyAt x) {ret : MachineData → Effects}
    (hn : WpF I s.dmem F Q (ret { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt })) :
    WpF I s.dmem F Q (s.store a v ret) := by
  unfold MachineData.store
  refine (wp_write' _ _ ?_ ?_ _).mpr ?_
  · rw [uint64_ofNat_bytes]; rw [hr]; rfl
  · rw [uint64_ofNat_bytes]; exact hW
  · simp only [loadInt_some' hr]; exact hn

/-! ### Granted accesses (`AccA`, `WpA`)

The memory forms above with the condition `Av` on the accesses the
permissions grant (issue #998): a mapped access is one span,
`accSpan a n` (`span_eq_accSpan`), which must satisfy `Av`; a refused
access grants nothing (`accA_access_none`). -/

section Granted
variable {Av : DataAccess → Prop}

/-- A span from `a` of `n` bytes, ending within the address space, is
`accSpan a n`. -/
theorem span_eq_accSpan {span : Std.Rco Kraken.AddressBound} {a : BitVec 64} {n : Nat}
    (hl : span.lower.val = a.toNat) (hu : span.upper.val = a.toNat + n) : span = accSpan a n := by
  obtain ⟨lo, hi⟩ := span
  have hlt := hi.isLt
  simp only [UInt64.size] at hlt
  simp only [accSpan, Std.Rco.mk.injEq]
  exact ⟨Fin.ext (by simpa using hl), Fin.ext (by simp only at hu ⊢; omega)⟩

/-- The bytes of a mapped access end within the address space. -/
theorem add_le_of_readBytes {m : DataMem} {a : BitVec 64} {n : Nat}
    (hr' : (readBytes (byte m) a.toNat n).isSome) : a.toNat + n ≤ 2 ^ 64 := by
  obtain ⟨bs, hr⟩ := Option.isSome_iff_exists.mp hr'
  obtain ⟨hl, hk⟩ := mapM_range_some n bs hr
  by_cases h0 : n = 0
  · have := a.isLt; omega
  · have := hk (n - 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at this
    cases hb : byte m (a.toNat + (n - 1)) with
    | none => rw [hb] at this; cases this
    | some b => have := byte_lt hb; omega

/-- An access of `n` bytes from `a` that ends within the address space
grants one span, `accSpan a n`. -/
theorem accA_access {P : Perms} {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (a : BitVec 64) (n : UInt64) (hA : a.toNat + n.toNat ≤ 2 ^ 64)
    (hacc : ∀ ok, AccA P Av (ok ()) → AccA P Av (acc (accSpan a n.toNat) ok))
    (ok : Unit → Effects) (h : AccA P Av (ok ())) : AccA P Av (Kraken.require_access acc a n ok) := by
  have hs : a.toFin.castSucc.val + n.toNat ≤ UInt64.size := by simpa [UInt64.size] using hA
  have he : (⟨a.toFin.castSucc, ⟨a.toFin.castSucc.val + n.toNat, Nat.lt_succ_of_le hs⟩⟩ :
      Std.Rco Kraken.AddressBound) = accSpan a n.toNat := by
    simp only [accSpan, Std.Rco.mk.injEq, true_and]
    apply Fin.ext; simp only [Fin.val_castSucc]
    have : a.toFin.val = a.toNat := rfl
    simp [UInt64.size] at hs ⊢; omega
  unfold Kraken.require_access
  rw [dite_eq_left hs, he]
  exact hacc ok h

theorem accA_read {P : Perms} (a : BitVec 64) (n : UInt64) (hA : a.toNat + n.toNat ≤ 2 ^ 64)
    (hS : Av (.read (accSpan a n.toNat))) {ok : Unit → Effects} (h : AccA P Av (ok ())) :
    AccA P Av (Kraken.require_access require_read_access a n ok) :=
  accA_access a n hA (fun _ h' => by simp only [AccA]; exact fun _ => ⟨hS, h'⟩) ok h

theorem accA_write {P : Perms} (a : BitVec 64) (n : UInt64) (hA : a.toNat + n.toNat ≤ 2 ^ 64)
    (hS : Av (.write (accSpan a n.toNat))) {ok : Unit → Effects} (h : AccA P Av (ok ())) :
    AccA P Av (Kraken.require_access require_write_access a n ok) :=
  accA_access a n hA (fun _ h' => by simp only [AccA]; exact fun _ => ⟨hS, h'⟩) ok h

/-- An access that reaches an unmapped byte grants nothing that `AccA`
must check: its first span is not all mapped. -/
theorem accA_access_none {P : Perms} {m : DataMem}
    {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (hacc : ∀ span ok, ¬ SpanMapped m span → AccA P Av (acc span ok))
    (a : BitVec 64) (n : UInt64) (hr : readBytes (byte m) a.toNat n.toNat = none)
    (htop : byte m (2 ^ 64 - 1) = none) (ok : Unit → Effects) :
    AccA P Av (Kraken.require_access acc a n ok) := by
  obtain ⟨k, hk, hb⟩ := mapM_range_none n.toNat hr
  have ha := a.isLt
  unfold Kraken.require_access
  by_cases hs : a.toFin.castSucc.val + n.toNat ≤ UInt64.size
  · rw [dite_eq_left hs]
    refine hacc _ _ fun h => ?_
    have := h (a.toNat + k) (by simp only [Fin.val_castSucc]; exact Nat.le_add_right _ _)
      (by simp only [Fin.val_castSucc]; have : a.toFin.val = a.toNat := rfl; omega)
    rw [hb] at this; cases this
  · rw [dite_eq_right hs]
    refine hacc _ _ fun h => ?_
    by_cases hw : a.toNat + k < 2 ^ 64
    · have := h (a.toNat + k) (by simp only [Fin.val_castSucc]; exact Nat.le_add_right _ _)
        (by simp only [Fin.val_last, UInt64.size]; omega)
      rw [hb] at this; cases this
    · have := h (2 ^ 64 - 1) (by simp only [Fin.val_castSucc]; have : a.toFin.val = a.toNat := rfl; omega)
        (by simp only [Fin.val_last, UInt64.size]; omega)
      rw [htop] at this; cases this

theorem accA_read_none {I : Image} {m : DataMem} (a : BitVec 64) (n : UInt64)
    (hr : readBytes (byte m) a.toNat n.toNat = none) (htop : byte m (2 ^ 64 - 1) = none) (ok : Unit → Effects) :
    AccA (I.perms m) Av (Kraken.require_access require_read_access a n ok) :=
  accA_access_none (fun _ _ hn => by simp only [AccA]; exact fun h => absurd h hn) a n hr htop ok

theorem accA_write_none {I : Image} {m : DataMem} (a : BitVec 64) (n : UInt64)
    (hr : readBytes (byte m) a.toNat n.toNat = none) (htop : byte m (2 ^ 64 - 1) = none) (ok : Unit → Effects) :
    AccA (I.perms m) Av (Kraken.require_access require_write_access a n ok) :=
  accA_access_none (fun _ _ hn => by simp only [AccA]; exact fun h => absurd h.1 hn) a n hr htop ok

theorem wpA_read_none {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64)
    (n : UInt64) (hr : readBytes (byte m) a.toNat n.toNat = none) (htop : byte m (2 ^ 64 - 1) = none)
    (hf : F (.noRead (accSpan a n.toNat))) (ok : Unit → Effects) :
    WpA I m Av F Q (Kraken.require_access require_read_access a n ok) :=
  ⟨wp_read_none a n hr htop hf ok, accA_read_none a n hr htop ok⟩

theorem wpA_write_none {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64)
    (n : UInt64) (hr : readBytes (byte m) a.toNat n.toNat = none) (htop : byte m (2 ^ 64 - 1) = none)
    (hf : F (.noWrite (accSpan a n.toNat))) (ok : Unit → Effects) :
    WpA I m Av F Q (Kraken.require_access require_write_access a n ok) :=
  ⟨wp_write_none a n hr htop hf ok, accA_write_none a n hr htop ok⟩

/-- `wp_read` with the span granted satisfying `Av`. -/
theorem wpA_read {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64)
    (n : UInt64) (hr : (readBytes (byte m) a.toNat n.toNat).isSome) (hS : Av (.read (accSpan a n.toNat)))
    {ok : Unit → Effects} (h : WpA I m Av F Q (ok ())) :
    WpA I m Av F Q (Kraken.require_access require_read_access a n ok) :=
  ⟨(wp_read a n hr ok).mpr h.1, accA_read a n (add_le_of_readBytes hr) hS h.2⟩

/-- `wp_write'` with the span granted satisfying `Av`. -/
theorem wpA_write {I : Image} {m : DataMem} {F : Fault → Prop} {Q : MachineState → Prop} (a : BitVec 64)
    (n : UInt64) (hr : (readBytes (byte m) a.toNat n.toNat).isSome)
    (hW : ∀ x, a.toNat ≤ x → x < a.toNat + n.toNat → ¬ I.ReadOnlyAt x) (hS : Av (.write (accSpan a n.toNat)))
    {ok : Unit → Effects} (h : WpA I m Av F Q (ok ())) :
    WpA I m Av F Q (Kraken.require_access require_write_access a n ok) :=
  ⟨(wp_write' a n hr hW ok).mpr h.1, accA_write a n (add_le_of_readBytes hr) hS h.2⟩

/-- `wp_mload` with the span granted satisfying `Av`. -/
theorem wpA_mload {w : Width} {a : BitVec 64} {bs : List (BitVec 8)}
    (hr : readBytes (byte s.dmem) a.toNat w.bytes = some bs) (hS : Av (.read (accSpan a w.bytes)))
    {ret : w.type → MachineData → Effects}
    (hn : WpA I s.dmem Av F Q (ret (leVal w bs) s)) : WpA I s.dmem Av F Q (s.load a w ret) := by
  unfold MachineData.load
  refine wpA_read _ _ ?_ ?_ ?_
  · rw [uint64_ofNat_bytes]; rw [hr]; rfl
  · rw [uint64_ofNat_bytes]; exact hS
  · simp only [loadInt_some' hr]; exact hn

/-- `wp_mstore` with the span granted satisfying `Av`. -/
theorem wpA_mstore {w : Width} {a : BitVec 64} {old : List (BitVec 8)} {v : w.type}
    (hr : readBytes (byte s.dmem) a.toNat w.bytes = some old)
    (hW : ∀ x, a.toNat ≤ x → x < a.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : Av (.write (accSpan a w.bytes)))
    {ret : MachineData → Effects}
    (hn : WpA I s.dmem Av F Q (ret { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt })) :
    WpA I s.dmem Av F Q (s.store a v ret) := by
  unfold MachineData.store
  refine wpA_write _ _ ?_ ?_ ?_ ?_
  · rw [uint64_ofNat_bytes]; rw [hr]; rfl
  · rw [uint64_ofNat_bytes]; exact hW
  · rw [uint64_ofNat_bytes]; exact hS
  · simp only [loadInt_some' hr]; exact hn

/-- The fetch check of an instruction: `WpA` of its effect tree from the
check's continuation. -/
theorem wpA_exec {m : DataMem} {span : Std.Rco Int64} {ok : Unit → Effects} (hp : I.canExec span)
    (h : WpA I m Av F Q (ok ())) : WpA I m Av F Q (.require_exec_access span ok) :=
  ⟨by simp only [WpF]; exact ⟨hp, h.1⟩, by simp only [AccA]; exact fun _ => h.2⟩

end Granted

/-! ### Effective addresses -/

/-- The address Kraken accesses for a memory operand at 64-bit address size. -/
def eaddr [Kraken.Labels] [SymbolResolver] (s : MachineData) (a : AddrExpr) (p : Std.Rco Int64) : BitVec 64 :=
  @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p)

theorem ofInt_bmod64 (d : Int) : BitVec.ofInt 64 (d.bmod 18446744073709551616) = BitVec.ofInt 64 d := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt, Int.bmod_bmod]

theorem int64_toInt_ofInt_bv (d : Int) : BitVec.ofInt 64 (Int64.ofInt d).toInt = BitVec.ofInt 64 d := by
  simp [Int64.toInt, Int64.toBitVec_ofInt, ofInt_bmod64]

theorem eaddr_atReg [Kraken.Labels] [SymbolResolver] (s : MachineData) (B : Reg64) (d : Int) (p : Std.Rco Int64) :
    eaddr s (atReg B d) p = s.regs.get64 B + BitVec.ofInt 64 d := by
  simp only [eaddr, MachineData.linear, AddrExpr.interp, atReg, ConstExpr.interp!, BitVec.toAddressSize,
    BitVec.take, BitVec.signed, Width.bits, Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt]
  simp [Int64.toInt, Int64.toBitVec_ofInt, ofInt_bmod64]

theorem eaddr_idx [Kraken.Labels] [SymbolResolver] (s : MachineData) (B J : Reg64) (sc : Width) (p : Std.Rco Int64) :
    eaddr s { base := some (.reg B), idx := some ⟨J, sc⟩, disp := .int64 0 } p =
      s.regs.get64 B + s.regs.get64 J * BitVec.ofNat 64 sc.bytes := by
  simp only [eaddr, MachineData.linear, AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize,
    BitVec.take, BitVec.signed, Width.bits, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_mul]
  simp [Int64.toInt]

theorem eaddr_atRegIdx [Kraken.Labels] [SymbolResolver] (s : MachineData) (B J : Reg64) (p : Std.Rco Int64) :
    eaddr s (atRegIdx B J) p = s.regs.get64 B + s.regs.get64 J := by
  rw [atRegIdx, eaddr_idx]; simp

/-- A `(%rip)` operand `l - end` addresses the label. -/
theorem eaddr_rip [Kraken.Labels] [SymbolResolver] (s : MachineData) (l : Kraken.Label) (p : Std.Rco Int64) :
    eaddr s { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction } p =
      (Kraken.label! l).toBitVec := by
  simp only [eaddr, MachineData.linear, AddrExpr.interp, ConstExpr.interp!, Width.bits, Int.add_zero,
    BitVec.ofInt_add, Int64.toInt]
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, Int64.toBitVec_sub]
  simp only [BitVec.setWidth_eq]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-! ### Loads and stores -/

variable [Kraken.Labels] [SymbolResolver]

/-- `mov R, [a]` (64 bits). -/
theorem wp_ld64 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 8 = some bs)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (ofBytes bs) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.mov (.reg (r64 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine ⟨hp, ?_⟩
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wp_mload (w := .W64) hr ?_
  rw [leVal_64 bs (mapM_range_some 8 bs hr).1]; exact hn

/-- `mov R32, [a]`: 32 bits, zero-extended. -/
theorem wp_ld32 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 4 = some bs)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((leVal .W32 bs).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.mov (.reg (r32 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine ⟨hp, ?_⟩
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  exact wp_mload (w := .W32) hr hn

/-- `movzx R32, byte [a]`. -/
theorem wp_ldzx8 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 1 = some bs)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((leVal .W8 bs).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.movzx (w' := .W8) (.reg (r32 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine ⟨hp, ?_⟩
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wp_mload (w := .W8) hr ?_
  have : ((leVal .W8 bs).zeroExtend 32 : BitVec 32).zeroExtend 64 = (leVal .W8 bs).zeroExtend 64 := by
    simp [BitVec.setWidth_setWidth_of_le]
  simpa [MachineData.setReg, r32, set_low32, this] using hn

/-- `movzx R32, word [a]`. -/
theorem wp_ldzx16 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 2 = some bs)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((leVal .W16 bs).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.movzx (w' := .W16) (.reg (r32 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine ⟨hp, ?_⟩
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wp_mload (w := .W16) hr ?_
  have : ((leVal .W16 bs).zeroExtend 32 : BitVec 32).zeroExtend 64 = (leVal .W16 bs).zeroExtend 64 := by
    simp [BitVec.setWidth_setWidth_of_le]
  simpa [MachineData.setReg, r32, set_low32, this] using hn

/-- `mov [a], R` at width `w` (the low `w` bits of `R`). -/
theorem wp_st {w : Width} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {old : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat w.bytes = some old)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x)
    (hn : WpF I s.dmem F Q (next { s with dmem := Mem.storeInt s.dmem A w.bytes ((s.regs.get64 R).truncate w.bits).toInt })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := w) (.mov (.mem a) (.reg (.low R w)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine ⟨hp, ?_⟩
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wp_mstore hr hW ?_
  rw [get_low]; exact hn

/-! ### Register forms -/

/-- `lea R, [a]`. -/
theorem wp_lea {R : Reg64} {a : AddrExpr} {A : BitVec 64} (hp : I.canExec p) (hseg : a.seg = none)
    (ha : eaddr s a p = A) (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R A })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.lea (r64 R) a)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp]
  refine ⟨hp, ?_⟩
  have ha' : (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := by
    have := ha; simp only [eaddr, hseg, MachineData.linear] at this; simpa using this
  simpa [MachineData.setReg, r64, set_low64, ha'] using hn

/-- `mov R, S` (64 bits). -/
theorem wp_mov64 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (s.regs.get64 S) })) :
    WpF I s.dmem F Q (Directive.interp (movReg R S) s p next jmp) := by
  simp only [movReg, i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, MachineData.setReg, r64, set_low64, get_low64]
  exact ⟨hp, hn⟩

/-- `mov R, imm` (the encoder picks the form; Kraken's meaning is the value). -/
theorem wp_imm {R : Reg64} {v : BitVec 64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R v })) :
    WpF I s.dmem F Q (Directive.interp (movImm R v) s p next jmp) := by
  simp only [movImm, i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp,
    MachineData.set, MachineData.setReg, r64, set_low64, ConstExpr.interp!]
  exact ⟨hp, by simpa using hn⟩

/-- `not R` (64 bits); flags unchanged. -/
theorem wp_not64 {R : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (~~~ s.regs.get64 R) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.not (.reg (r64 R)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, MachineData.setReg, r64, set_low64, get_low64]
  exact ⟨hp, hn⟩

/-- `add R, S` (64 bits); flags arbitrary. -/
theorem wp_add64 {R S : Reg64} (hp : I.canExec p)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (s.regs.get64 R + s.regs.get64 S), status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.add (.reg (r64 R)) (.reg (r64 S)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, MachineData.setReg, r64, set_low64, get_low64]
  refine ⟨hp, ?_⟩
  simpa [BitVec.add_comm] using hn _

/-- `movzx R32, S8`. -/
theorem wp_movzx8r {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (((s.regs.get64 S).truncate 8).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.movzx (w' := .W8) (.reg (r32 R)) (.reg (.low S .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  refine ⟨hp, ?_⟩
  simpa [BitVec.setWidth_setWidth_of_le] using hn

/-- `movzx R32, S16`. -/
theorem wp_movzx16r {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (((s.regs.get64 S).truncate 16).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.movzx (w' := .W16) (.reg (r32 R)) (.reg (.low S .W16)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  refine ⟨hp, ?_⟩
  simpa [BitVec.setWidth_setWidth_of_le] using hn

/-- `mov R32, S32`: the low 32 bits, zero-extended. -/
theorem wp_mov32r {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (((s.regs.get64 S).truncate 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.mov (.reg (r32 R)) (.reg (r32 S)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `movsx R64, S8`. -/
theorem wp_movsx8r {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (((s.regs.get64 S).truncate 8).signExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.movsx (w' := .W8) (.reg (r64 R)) (.reg (.low S .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r64, set_low64, get_low]
  exact ⟨hp, hn⟩

/-- `movsx R64, S16`. -/
theorem wp_movsx16r {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R (((s.regs.get64 S).truncate 16).signExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.movsx (w' := .W16) (.reg (r64 R)) (.reg (.low S .W16)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r64, set_low64, get_low]
  exact ⟨hp, hn⟩

/-- `cdqe` (`cbw` at 64 bits): sign-extend `eax` into `rax`. -/
theorem wp_cdqe (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rax (((s.regs.get64 .rax).truncate 32).signExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) .cbw) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.setReg, set_low64, get_low64]
  refine ⟨hp, ?_⟩
  have : ((s.regs.get64 .rax).extractLsb' 0 32 : BitVec 32) = (s.regs.get64 .rax).truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simpa [BitVec.take, this] using hn

section GrantedInstr
variable {Av : DataAccess → Prop}

/-- `wp_ld64` with the span granted satisfying `Av`. -/
theorem wpA_ld64 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 8 = some bs) (hS : Av (.read (accSpan A 8)))
    (hn : WpA I s.dmem Av F Q (next { s with regs := s.regs.set64 R (ofBytes bs) })) :
    WpA I s.dmem Av F Q (Directive.interp (i64 (.mov (.reg (r64 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wpA_mload (w := .W64) hr hS ?_
  rw [leVal_64 bs (mapM_range_some 8 bs hr).1]; exact hn

/-- `wp_ld32` with the span granted satisfying `Av`. -/
theorem wpA_ld32 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 4 = some bs) (hS : Av (.read (accSpan A 4)))
    (hn : WpA I s.dmem Av F Q (next { s with regs := s.regs.set64 R ((leVal .W32 bs).zeroExtend 64) })) :
    WpA I s.dmem Av F Q (Directive.interp (i64 (w := .W32) (.mov (.reg (r32 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  exact wpA_mload (w := .W32) hr hS hn

/-- `wp_ldzx8` with the span granted satisfying `Av`. -/
theorem wpA_ldzx8 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 1 = some bs) (hS : Av (.read (accSpan A 1)))
    (hn : WpA I s.dmem Av F Q (next { s with regs := s.regs.set64 R ((leVal .W8 bs).zeroExtend 64) })) :
    WpA I s.dmem Av F Q
      (Directive.interp (i64 (w := .W32) (.movzx (w' := .W8) (.reg (r32 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wpA_mload (w := .W8) hr hS ?_
  have : ((leVal .W8 bs).zeroExtend 32 : BitVec 32).zeroExtend 64 = (leVal .W8 bs).zeroExtend 64 := by
    simp [BitVec.setWidth_setWidth_of_le]
  simpa [MachineData.setReg, r32, set_low32, this] using hn

/-- `wp_ldzx16` with the span granted satisfying `Av`. -/
theorem wpA_ldzx16 {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 2 = some bs) (hS : Av (.read (accSpan A 2)))
    (hn : WpA I s.dmem Av F Q (next { s with regs := s.regs.set64 R ((leVal .W16 bs).zeroExtend 64) })) :
    WpA I s.dmem Av F Q
      (Directive.interp (i64 (w := .W32) (.movzx (w' := .W16) (.reg (r32 R)) (.mem a))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wpA_mload (w := .W16) hr hS ?_
  have : ((leVal .W16 bs).zeroExtend 32 : BitVec 32).zeroExtend 64 = (leVal .W16 bs).zeroExtend 64 := by
    simp [BitVec.setWidth_setWidth_of_le]
  simpa [MachineData.setReg, r32, set_low32, this] using hn

/-- `wp_st` with the span granted satisfying `Av`. -/
theorem wpA_st {w : Width} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {old : List (BitVec 8)} (hp : I.canExec p)
    (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat w.bytes = some old)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : Av (.write (accSpan A w.bytes)))
    (hn : WpA I s.dmem Av F Q
      (next { s with dmem := Mem.storeInt s.dmem A w.bytes ((s.regs.get64 R).truncate w.bits).toInt })) :
    WpA I s.dmem Av F Q (Directive.interp (i64 (w := w) (.mov (.mem a) (.reg (.low R w)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wpA_mstore hr hW hS ?_
  rw [get_low]; exact hn

end GrantedInstr

end VerifiedCC.Proof.Emit
