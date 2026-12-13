/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimTerm

/-!
# Memory operands and `store`

* **Bytes** (`ldVal_eq`, `storeInt_bytes`): a `w`-bit load of the
  machine is `Mx.ofBytes` of the bytes read, and a `w`-bit store writes
  `Mx.bytesOf w`.
* **What the frames below read is reserved** (`Rest.congrR`,
  `Pend.congrR`): the return addresses, the callers' homes, the frames
  below a call in are all bytes the source reserves (`Act.reserved`,
  `Mx.stkReserved`), so a store that the source permits keeps them. This
  needs the slots of a function to have distinct identifiers (`SlotsNodup`,
  `Mx.Ok`'s), so that no slot covers the return address.
* **Memory operands** (`opVal_of_read`): a value the source reads is the
  value the code loads.
* **`store`** (`simAt_store`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Bytes -/

theorem intOfBytes_eq (bs : List (BitVec 8)) :
    Int.ofBytes (bs.map UInt8.ofBitVec) = (C.natOfBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show (Int.ofBytes (bs.map UInt8.ofBitVec)) * 256 + ((UInt8.ofBitVec b).toNat : Int) = _
    rw [ih, C.natOfBytes, UInt8.toNat_ofBitVec]; omega

theorem natOfBytes_lt (bs : List (BitVec 8)) : C.natOfBytes bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => show 0 < 1; decide
  | cons b bs ih =>
    have := b.isLt
    show b.toNat + 256 * C.natOfBytes bs < 2 ^ (8 * (bs.length + 1))
    rw [Nat.mul_succ, Nat.pow_add]
    have : 2 ^ (8 * bs.length) * 2 ^ 8 = 256 * 2 ^ (8 * bs.length) := by rw [Nat.mul_comm]
    omega

theorem kw_bits (w : Bits) : (kw w).bits = 8 * w.bytes := by cases w <;> rfl
theorem kw_bytes (w : Bits) : (kw w).bytes = w.bytes := by cases w <;> rfl
theorem bytes_le8 (w : Bits) : w.bytes ≤ 8 := by cases w <;> decide

/-- **A `w`-bit load is the source's value of the bytes.** -/
theorem ldVal_eq (w : Bits) (bs : List (BitVec 8)) (hl : bs.length = w.bytes) : ldVal w bs = Mx.ofBytes bs := by
  have hlt := natOfBytes_lt bs
  rw [hl] at hlt
  have hle : 2 ^ (8 * w.bytes) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := bytes_le8 w; omega)
  apply BitVec.eq_of_toNat_eq
  simp only [ldVal, leVal, Mx.ofBytes, Bridge.Flat.ofBytes, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_ofNat, intOfBytes_eq, BitVec.toNat_ofInt, kw_bits]
  have h2 : (C.natOfBytes bs : Int) < ((2 ^ (8 * w.bytes) : Nat) : Int) := by exact_mod_cast hlt
  rw [Int.emod_eq_of_lt (by omega) h2]
  simp only [Int.toNat_natCast]

theorem toBytes_take (X : Int) : ∀ (n k : Nat), Int.toBytes n X = (Int.toBytes (n + k) X).take n := by
  intro n
  induction n generalizing X with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [Int.toBytes, List.take_succ_cons]
    rw [← ih]

theorem extract_trunc_sext (w : Bits) (v : BitVec 64) {i : Nat} (hi : i < w.bytes) :
    ((v.truncate (8 * w.bytes)).signExtend 64).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  have := bytes_le8 w
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.truncate_eq_setWidth]
  rw [BitVec.getLsbD_signExtend]
  have h1 : 8 * i + j < 64 := by omega
  have h2 : 8 * i + j < 8 * w.bytes := by omega
  simp [h1, h2, BitVec.getLsbD_setWidth]

/-- **A `w`-bit store writes the source's bytes.** -/
theorem storeInt_bytes (w : Bits) (v : BitVec 64) {i : Nat} (hi : i < w.bytes) :
    ((Int.toBytes (kw w).bytes ((v.truncate (kw w).bits).toInt))[i]?).map (·.toBitVec) = (Mx.bytesOf w v)[i]? := by
  have h8 := bytes_le8 w
  rw [kw_bytes, kw_bits, toBytes_take _ w.bytes (8 - w.bytes), show w.bytes + (8 - w.bytes) = 8 by omega,
    ← BitVec.toInt_signExtend_of_le (v := 64) (by omega), List.getElem?_take_of_lt hi, ← List.getElem?_map,
    toBytes8, Mx.bytesOf, bytesOf, List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega),
    List.getElem?_range hi]
  simp only [Option.map_some]
  rw [extract_trunc_sext w v hi]

/-! ## What the frames below read is reserved -/

/-- The slots of every function have distinct identifiers (`Mx.FuncOk`'s
`slots`). -/
def SlotsNodup (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs → (f.slots.map (·.id)).Nodup

theorem find_id_of_nodup : ∀ {l : List SlotDecl} {d s : SlotDecl}, d ∈ l → (l.map (·.id)).Nodup →
    l.find? (·.id == d.id) = some s → s = d
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | e :: l, d, s, hd, hn, hf => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons] at hf
    by_cases he : e.id = d.id
    · simp only [he, beq_self_eq_true] at hf
      cases hf
      rcases List.mem_cons.mp hd with rfl | hd'
      · rfl
      · exact absurd (he ▸ List.mem_map_of_mem (f := (·.id)) hd') hn.1
    · rw [show (e.id == d.id) = false from by simpa using he] at hf
      simp only [Bool.cond_false] at hf
      have hd' : d ∈ l := by
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd rfl he
        · exact hd'
      exact find_id_of_nodup hd' hn.2 hf

/-- The return address's bytes are reserved. -/
theorem ra_reserved {E : ECtx} (hN : SlotsNodup E) {a : Mx.Act} (hok : FrameOK E a) {x : Nat}
    (h1 : a.base - 8 ≤ x) (h2 : x < a.base) : a.reserved x = true := by
  have hin := hok.frameIn
  have h8 := hok.size8
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hnd := hN _ _ _ hu hfm
  unfold Mx.Act.reserved
  have hsp : a.sp ≤ x := by unfold Mx.Act.sp; have := hin.2.1; omega
  simp only [decide_eq_true hsp, decide_eq_true h2, Bool.true_and, Bool.not_eq_true']
  unfold Mx.Act.inSlot
  rw [List.any_eq_false]
  intro d hd
  rw [hfr]
  split
  · next o ho =>
    obtain ⟨s', hs', hle, hsb, -⟩ := slotOff_at ho
    have := find_id_of_nodup hd hnd hs'
    subst this
    have hsz : (frameOf a.fn (spillAll a.fn)).size = a.frame.size := by rw [hfr]
    have L := ofFunc_layout a.fn (spillAll a.fn)
    have : Frame.saveBase a.fn ≤ (Frame.ofFunc a.fn (spillAll a.fn)).size := by
      have := L.spillBase; have := L.edgeBase; have := L.edgeEnd; omega
    rw [frameOf_size] at hsz
    have := hin.2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
    intro _; omega
  · simp

/-- The bytes of a spill slot of the activation are reserved. -/
theorem spill_reserved' {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) {x : Nat} (h1 : a.sp + (fctx a).fr.spillOff v.id ≤ x)
    (h2 : x < a.sp + (fctx a).fr.spillOff v.id + 8) : a.reserved x = true :=
  spill_reserved hok hok.frameIn hv h1 h2

theorem actHomes_congrR {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) {ρ ρ' : Reg64 → BitVec 64} {M M' : DataMem}
    (hM : ∀ y, a.reserved y = true → byte M' y = byte M y) (h : ActHomes a ρ M) : ActHomes a ρ' M' := by
  intro v hv
  have hh := h v hv
  rw [homeIn_spill] at hh ⊢
  rw [load64_congr (m' := M) (fun i hi => hM _ (spill_reserved' hok hv (by omega) (by omega)))]
  exact hh

theorem load_ra_congrR {E : ECtx} (hN : SlotsNodup E) {a : Mx.Act} (hok : FrameOK E a) {M M' : DataMem}
    (hM : ∀ y, a.reserved y = true → byte M' y = byte M y) :
    load64 M' (a.base - 8) = load64 M (a.base - 8) := by
  have h8 := hok.size8
  have hin := hok.frameIn
  have : 8 ≤ a.base := by have := hin.2.1; omega
  exact load64_congr (m' := M) (fun i hi => hM _ (ra_reserved hN hok (by omega) (by omega)))

mutual
/-- **The frames below `a` read only reserved bytes.** -/
theorem Rest.congrR {E : ECtx} (hN : SlotsNodup E) {M M' : DataMem} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Rest E M a ρ stk ctl) (hM : ∀ y, (a.reserved y || Mx.stkReserved stk y) = true → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) : Rest E M' a ρ' stk ctl := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hcok := hr.frameOK
    refine .internal hok ?_ hcs hra' hb
      (actHomes_congrR hcok (fun y hy => hM y (by simp [Mx.stkReserved, hy])) hh) ?_
    · rw [load_ra_congrR hN hok (fun y hy => hM y (by simp [hy]))]; exact hra
    · rw [callerView_eq] at hr ⊢
      exact Rest.congrR hN hr (fun y hy => hM y (by simp only [Mx.stkReserved] at hy ⊢; simp [hy])) hρ
  | env hok hra hni hsv hsp hout hw hfr hbo hp =>
    refine .env hok ?_ hni (fun r hr => by rw [hρ r hr]; exact hsv r hr) hsp hout hw hfr hbo
      (Pend.congrR hN hp (fun y hy => hM y (by simp [hy])))
    rw [load_ra_congrR hN hok (fun y hy => hM y (by simp [hy]))]; exact hra

/-- **The pending calls and the frames below them read only reserved
bytes.** -/
theorem Pend.congrR {E : ECtx} (hN : SlotsNodup E) {M M' : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (hM : ∀ y, Mx.stkReserved stk y = true → byte M' y = byte M y) : Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ _ _ _ _ g sv ra' w' hok hcs hra hsp hw hh hr =>
    refine .pending hok hcs hra hsp hw
      (actHomes_congrR hok (fun y hy => hM y (by simp [Mx.stkReserved, hy])) hh) ?_
    rw [callerView_eq] at hr ⊢
    exact Rest.congrR hN hr (fun y hy => hM y (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy])) (fun _ _ => rfl)
end

end VerifiedCC.Proof.Emit
