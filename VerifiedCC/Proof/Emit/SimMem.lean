/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimTerm
import VerifiedCC.Proof.Emit.SimFlt
import VerifiedCC.Proof.Emit.ArgWindow
import VerifiedCC.Proof.Emit.SimVol
import VerifiedCC.Proof.Emit.SeqAtomic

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

theorem leBytes_natOfBytes : ∀ bs : List (BitVec 8), Abi.leBytes (C.natOfBytes bs) bs.length = bs
  | [] => rfl
  | b :: bs => by
    have e : ∀ (x n : Nat), Abi.leBytes x (n + 1) = BitVec.ofNat 8 x :: Abi.leBytes (x / 256) n := by
      intro x n
      simp only [Abi.leBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one,
        List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hb := b.isLt
    rw [List.length_cons, e, C.natOfBytes,
      show (b.toNat + 256 * C.natOfBytes bs) / 256 = C.natOfBytes bs by omega, leBytes_natOfBytes bs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

theorem bits_n_eq (w : Bits) : w.n = 8 * w.bytes := by cases w <;> rfl

theorem ofBytes_toNat {bs : List (BitVec 8)} {w : Bits} (hl : bs.length = w.bytes) :
    (Mx.ofBytes bs).toNat = C.natOfBytes bs := by
  have hlt := natOfBytes_lt bs
  have h8 := bytes_le8 w
  have hle : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Mx.ofBytes, Bridge.Flat.ofBytes, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- A width's worth of bytes are recovered from the ABI value made of
them (a stack argument's, a volatile load's from any operand). -/
theorem valBytes_ofBytes {bs : List (BitVec 8)} {w : Bits} (hl : bs.length = w.bytes) :
    Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)) = bs := by
  have hlt := natOfBytes_lt bs
  simp only [Abi.valBytes, BitVec.toNat_setWidth, ofBytes_toNat hl]
  rw [bits_n_eq, hl.symm.trans (by rfl), show 8 * bs.length / 8 = bs.length by omega,
    Nat.mod_eq_of_lt hlt, leBytes_natOfBytes]

theorem zext_ofBytes {bs : List (BitVec 8)} {w : Bits} (hl : bs.length = w.bytes) :
    Val.zext w (Mx.ofBytes bs) = Mx.ofBytes bs := by
  have hlt := natOfBytes_lt bs
  apply BitVec.eq_of_toNat_eq
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    ofBytes_toNat hl]
  rw [bits_n_eq, ← hl, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by
    have h8 := bytes_le8 w
    have : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega)]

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
  have hva : a.inVa x = false := hok.inVa_false_top h1
  have hvo : a.inOut x = false := hok.inOut_false (by
    have L := ofFunc_layout a.fn (E.al a.fn)
    have := L.spillBase; have := L.edgeBase; have := L.edgeEnd; have := L.outEnd; have := L.slotEnd
    have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hok.2.1]; rfl
    rw [hok.sp]; have := hin.2.1; rw [hsz] at this ⊢; omega)
  have hsp : a.sp ≤ x := by rw [hok.sp]; have := hin.2.1; omega
  have hdyn := hok.dyn
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hnd := hN _ _ _ hu hfm
  unfold Mx.Act.reserved
  simp only [decide_eq_true hsp, decide_eq_true h2, Bool.true_and, Bool.not_eq_true', hva, hvo, Bool.not_false,
    Bool.and_true, Mx.Act.inDyn, hdyn, List.any_nil]
  unfold Mx.Act.inSlot
  rw [List.any_eq_false]
  intro d hd
  rw [hfr]
  split
  · next o ho =>
    obtain ⟨s', hs', hle, hsb, -⟩ := slotOff_at ho
    have := find_id_of_nodup hd hnd hs'
    subst this
    have hsz : (frameOf a.fn (E.al a.fn)).size = a.frame.size := by rw [hfr]
    have L := ofFunc_layout a.fn (E.al a.fn)
    have : Frame.saveBase a.fn ≤ (Frame.ofFunc a.fn (E.al a.fn)).size := by
      have := L.spillBase; have := L.edgeBase; have := L.edgeEnd; omega
    rw [frameOf_size] at hsz
    have := hin.2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
    intro _; omega
  · simp

theorem actHomes_congrR {E : ECtx} (hV : AlValid E) {a : Mx.Act} (hok : FrameOK E a) {ρ ρ' : Reg64 → BitVec 64}
    {M M' : DataMem} (hM : ∀ y, a.reserved y = true → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) (h : ActHomes E a ρ M) : ActHomes E a ρ' M' :=
  fun v hv => homeIn_congr (fun S hS => hρ S ((hV.of hok).regs v hv S hS))
    (fun k hk i hi => hM _ (spill_reserved hok hok.frameIn hv hk (by omega) (by omega))) (h v hv)

theorem load_ra_congrR {E : ECtx} (hN : SlotsNodup E) {a : Mx.Act} (hok : FrameOK E a) {M M' : DataMem}
    (hM : ∀ y, a.reserved y = true → byte M' y = byte M y) :
    load64 M' (a.base - 8) = load64 M (a.base - 8) := by
  have h8 := hok.size8
  have hin := hok.frameIn
  have : 8 ≤ a.base := by have := hin.2.1; omega
  exact load64_congr (m' := M) (fun i hi => hM _ (ra_reserved hN hok (by omega) (by omega)))

mutual
/-- **The frames below `a` read only reserved bytes.** -/
theorem Rest.congrR {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) {M M' : DataMem} {a : Mx.Act} {ρ ρ' : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Rest E M a ρ stk ctl) (hM : ∀ y, (a.reserved y || Mx.stkReserved stk y) = true → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) : Rest E M' a ρ' stk ctl := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hcok := hr.frameOK
    refine .internal hok ?_ hcs hra' hb
      (actHomes_congrR hV hcok (fun y hy => hM y (by simp [Mx.stkReserved, hy])) hρ hh) ?_
    · rw [load_ra_congrR hN hok (fun y hy => hM y (by simp [hy]))]; exact hra
    · exact Rest.congrR hV hN hr (fun y hy => hM y (by simp only [Mx.stkReserved] at hy ⊢; simp [hy]))
        (callerView_congr (fun y hy => hM y (by simp [Mx.stkReserved, hy.reserved hcok])) (fun r hr _ => hρ r hr))
  | env hok hra hni hsv hsp hout hfr hbo hp =>
    refine .env hok ?_ hni (fun r hr => by rw [hρ r hr]; exact hsv r hr) hsp hout hfr hbo
      (Pend.congrR hV hN hp (fun y hy => hM y (by simp [hy])))
    rw [load_ra_congrR hN hok (fun y hy => hM y (by simp [hy]))]; exact hra

/-- **The pending calls and the frames below them read only reserved
bytes.** -/
theorem Pend.congrR {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) {M M' : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (hM : ∀ y, Mx.stkReserved stk y = true → byte M' y = byte M y) : Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    refine .pending hok hcs hra hsp hco hv0
      (actHomes_congrR hV hok (fun y hy => hM y (by simp [Mx.stkReserved, hy])) (fun _ _ => rfl) hh) ?_
    exact Rest.congrR hV hN hr (fun y hy => hM y (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy]))
      (callerView_congr (fun y hy => hM y (by simp [Mx.stkReserved, hy.reserved hok])) (fun _ _ _ => rfl))
end

theorem sp_aligned {E : ECtx} {c : Mx.Act} (hok : FrameOK E c) : Bridge.Flat.frameBase c.sp = c.sp := by
  have hin := hok.frameIn
  have hc16 : c.base % 16 = 0 := hok.2.2.1.1
  have hcsz : c.frame.size % 16 = 0 := by rw [hok.2.1, frameOf_size]; exact size_mod16 _ _
  unfold Bridge.Flat.frameBase; rw [hok.sp]; have := hin.2.1; omega

theorem reserved_frame {E : ECtx} {c : Mx.Act} (hok : FrameOK E c) {y : Nat} (hy : c.reserved y = true) :
    E.I.base.stackLo ≤ y ∧ c.sp ≤ y ∧ y < c.base ∧ c.base ≤ E.I.base.top := by
  have hin := hok.frameIn
  unfold Mx.Act.reserved at hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
  exact ⟨by have := hin.1; omega, hy.1.1.1.1.1, hy.1.1.1.1.2, hin.2.2.1⟩

theorem actHomes_congrRW {E : ECtx} (hV : AlValid E) {a : Mx.Act} (hok : FrameOK E a) {ρ ρ' : Reg64 → BitVec 64}
    {M M' : DataMem} (hM : ∀ y, a.reserved y = true → a.sp + outAreaOf a.fn ≤ y → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) (h : ActHomes E a ρ M) : ActHomes E a ρ' M' := by
  intro v hv
  refine homeIn_congr (fun S hS => hρ S ((hV.of hok).regs v hv S hS)) (fun k hk i hi => hM _
    (spill_reserved hok hok.frameIn hv hk (by omega) (by omega)) ?_) (h v hv)
  have hlt := spill_lt_of_valid (hV.of hok) hv hk
  have hin := spill_in (a := E.al a.fn) hlt
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.outEnd; have := L.edgeBase
  show a.sp + outAreaOf a.fn ≤ a.sp + (Frame.ofFunc a.fn (E.al a.fn)).spillOff k + i
  rw [spillOff_eq]; omega

mutual
/-- The reserved bytes of the frames below `a` lie at or above `a`'s
frame base, in the stack. -/
theorem Rest.reserved_above {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (h : Rest E M a ρ stk ctl) (y : Nat)
    (hy : Mx.stkReserved stk y = true) : E.I.base.stackLo ≤ y ∧ a.base ≤ y ∧ y < E.I.base.top := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hr.frameOK
    simp only [Mx.stkReserved, Bool.or_eq_true] at hy
    rcases hy with hy | hy
    · have := reserved_frame hr.frameOK hy; omega
    · have := Rest.reserved_above hr y hy; omega
  | env hok hra hni hsv hsp hout hfr hbo hp =>
    have := Pend.reserved_above hp y hy; omega

/-- The reserved bytes of the pending calls and the frames below them lie
at or above the bound of the boundary's calls, in the stack. -/
theorem Pend.reserved_above {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (y : Nat) (hy : Mx.stkReserved stk y = true) :
    E.I.base.stackLo ≤ y ∧ Open.bound E.I ctl ≤ y ∧ y < E.I.base.top := by
  cases h with
  | nil => simp [Mx.stkReserved] at hy
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    have halign := sp_aligned hok
    rw [bound_ext, hsp]
    simp only [Mx.stkReserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
    rcases hy with (hy | hy) | hy
    · have := reserved_frame hok hy; omega
    · rw [halign] at hy; omega
    · have := Rest.reserved_above hr y hy; omega
end

/-- No argument window starting at or above `B` holds a byte below `B`. -/
theorem inWindow_false {top s B y : Nat} (hs : B ≤ Bridge.Flat.frameBase s) (hy : y < B) :
    Bridge.Flat.inWindow top s y = false := by
  simp only [Bridge.Flat.inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem inWindow_false_above {top s y : Nat} (hy : s + Bridge.Flat.argWindow ≤ y) :
    Bridge.Flat.inWindow top s y = false := by
  simp only [Bridge.Flat.inWindow, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem inWindows_false {top : Nat} {sps : List Nat} {y : Nat}
    (h : ∀ s ∈ sps, Bridge.Flat.inWindow top s y = false) : Bridge.Flat.inWindows top sps y = false := by
  simp only [Bridge.Flat.inWindows, List.any_eq_false]; intro s hs; simp [h s hs]

theorem inWindows_cons_false {top s : Nat} {sps : List Nat} {y : Nat}
    (h : Bridge.Flat.inWindows top (s :: sps) y = false) : Bridge.Flat.inWindows top sps y = false := by
  simp only [Bridge.Flat.inWindows, List.any_cons, Bool.or_eq_false_iff] at h; exact h.2

mutual
/-- The pending calls' argument windows lie at or above the frame base of
`a`. -/
theorem Rest.win_ge {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (h : Rest E M a ρ stk ctl) (s : Nat) (hs : s ∈ Mx.pendSps stk) :
    a.base ≤ Bridge.Flat.frameBase s := by
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hr.frameOK
    have := Rest.win_ge hr s hs
    omega
  | env hok hra hni hsv hsp hout hfr hbo hp =>
    exact Pend.win_ge hp a.base hok.2.2.1.1 (hout ▸ hbo) s hs

/-- The pending calls' argument windows lie at or above any 16-byte
aligned address at or below the bound of the boundary's calls. -/
theorem Pend.win_ge {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (B : Nat) (hB16 : B % 16 = 0) (hB : B ≤ Open.bound E.I ctl) (s : Nat)
    (hs : s ∈ Mx.pendSps stk) : B ≤ Bridge.Flat.frameBase s := by
  cases h with
  | nil => simp [Mx.pendSps] at hs
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    rw [bound_ext, hsp] at hB
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    simp only [Mx.pendSps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rw [sp_aligned hok]; exact hB
    · have := Rest.win_ge hr s hs; omega
end

/-- The pending calls' argument windows lie at or above the frame base of
`a`. -/
theorem Rest.win_above {E : ECtx} {M : DataMem} {a : Mx.Act} {ρ : Reg64 → BitVec 64}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (h : Rest E M a ρ stk ctl) {top x : Nat}
    (hx : Bridge.Flat.inWindows top (Mx.pendSps stk) x = true) : a.base ≤ x := by
  simp only [Bridge.Flat.inWindows, Bridge.Flat.inWindow, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hx
  obtain ⟨s, hs, h1, -⟩ := hx
  exact Nat.le_trans (Rest.win_ge h s hs) h1

mutual
/-- **The frames below `a` read only reserved bytes at its return address
and above, outside every pending call's argument window** (where a live
allocation of the environment may be written). -/
theorem Rest.congrW {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) {M M' : DataMem} {a : Mx.Act}
    {ρ ρ' : Reg64 → BitVec 64} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Rest E M a ρ stk ctl)
    (hM : ∀ y, (a.reserved y || Mx.stkReserved stk y) = true → a.base - 8 ≤ y →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = false → byte M' y = byte M y)
    (hρ : ∀ r ∈ allocatable, ρ' r = ρ r) : Rest E M' a ρ' stk ctl := by
  have hok := h.frameOK
  have h8 := hok.size8
  have hin := hok.frameIn
  have hra8 : 8 ≤ a.base := by have := hin.2.1; omega
  have hwg := Rest.win_ge h
  have hld : load64 M' (a.base - 8) = load64 M (a.base - 8) :=
    load64_congr (m' := M) (fun i hi => hM (a.base - 8 + i)
      (by simp [ra_reserved hN hok (x := a.base - 8 + i) (by omega) (by omega)]) (by omega)
      (inWindows_false fun s hs => inWindow_false (hwg s hs) (by omega)))
  cases h with
  | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
    have hcok := hr.frameOK
    have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
    have hcg := Rest.win_ge hr
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hcok
    refine .internal hok (by rw [hld]; exact hra) hcs hra' hb
      (actHomes_congrR hV hcok (fun y hy => hM y (by simp [Mx.stkReserved, hy]) (by
        have := (reserved_frame hcok hy).2.1; omega)
        (inWindows_false fun s hs => inWindow_false (hcg s hs) (reserved_frame hcok hy).2.2.1)) hρ hh) ?_
    exact Rest.congrW hV hN hr (fun y hy hy2 hw => hM y (by simp only [Mx.stkReserved] at hy ⊢; simp [hy])
        (by omega) hw)
      (callerView_congr (fun y hy => hM y (by simp [Mx.stkReserved, hy.reserved hcok])
        (by have := (hy.range hcok).1; omega)
        (inWindows_false fun s hs => inWindow_false (hcg s hs) (reserved_frame hcok (hy.reserved hcok)).2.2.1))
        (fun r hr _ => hρ r hr))
  | env hok hra hni hsv hsp hout hfr hbo hp =>
    refine .env hok (by rw [hld]; exact hra) hni (fun r hr => by rw [hρ r hr]; exact hsv r hr) hsp hout hfr hbo
      (Pend.congrW hV hN hp (fun y hy hy2 hw => hM y (by simp [hy]) (by rw [← hout] at hy2; omega) hw))

/-- **The pending calls and the frames below them read only reserved
bytes at the bound of the boundary's calls and above, outside every
pending call's argument window.** -/
theorem Pend.congrW {E : ECtx} (hV : AlValid E) (hN : SlotsNodup E) {M M' : DataMem} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} (h : Pend E M stk ctl)
    (hM : ∀ y, Mx.stkReserved stk y = true → Open.bound E.I ctl ≤ y →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = false → byte M' y = byte M y) :
    Pend E M' stk ctl := by
  cases h with
  | nil => exact .nil
  | @pending c _ _ _ stk' _ _ _ sv ra' dest hok hcs hra hsp hco hv0 hh hr =>
    rw [bound_ext, hsp] at hM
    have hco' := outAreaOf_of_callsOut hco
    have hle := hok.out_le
    have L := ofFunc_layout c.fn (E.al c.fn)
    have := L.slotEnd; have := L.spillBase; have := L.edgeBase
    have hc8 : c.sp ≤ c.base - 8 := sp_le_ra hok
    have hcg := Rest.win_ge hr
    have hw : ∀ y, c.sp + Bridge.Flat.argWindow ≤ y → y < c.base →
        Bridge.Flat.inWindows E.FL.top (c.sp :: Mx.pendSps stk') y = false := by
      intro y h1 h2
      refine inWindows_false fun s hs => ?_
      simp only [Mx.pendSps, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact inWindow_false_above h1
      · exact inWindow_false (hcg s hs) h2
    have haw : Bridge.Flat.argWindow = Open.argWindow := rfl
    refine .pending hok hcs hra hsp hco hv0
      (actHomes_congrRW hV hok (fun y hy hy2 => hM y (by simp [Mx.stkReserved, hy]) (by omega)
        (hw y (by rw [haw, ← hco']; exact hy2) (reserved_frame hok hy).2.2.1)) (fun _ _ => rfl) hh) ?_
    exact Rest.congrW hV hN hr (fun y hy hy2 hw' => hM y (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy]) (by omega) (by
        simp only [Mx.pendSps, Bridge.Flat.inWindows, List.any_cons, Bool.or_eq_false_iff]
        refine ⟨inWindow_false_above (by rw [haw, ← hco']; omega), ?_⟩
        simpa [Bridge.Flat.inWindows] using hw'))
      (callerView_congr (fun y hy => hM y (by simp [Mx.stkReserved, hy.reserved hok])
        (by have := hy.above_window hok; omega)
        (hw y (by have := hy.above_window hok; rw [haw, ← hco']; exact this)
          (reserved_frame hok (hy.reserved hok)).2.2.1)) (fun _ _ _ => rfl))
end

/-! ## Memory operands -/

theorem addrOf_lt {FL : Bridge.FlatLayout} {a : Mx.Act} {x : Mx.Addr} {p : Nat} (h : Mx.addrOf FL a x = some p) :
    p < 2 ^ 64 := by
  unfold Mx.addrOf at h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact BitVec.isLt _

theorem loadBytes_ok {R : Nat → Bool} {m : Mx.FMem} {p n : Nat} {bs : List (BitVec 8)}
    (h : Mx.loadBytes R m p n = .ok bs) : (∀ i < n, R (p + i) = false) ∧ Bridge.Flat.readBytes m p n = some bs := by
  unfold Mx.loadBytes at h
  split at h
  · cases h
  · next ht =>
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Bridge.Flat.touches, List.any_eq_true, List.mem_range, not_exists, not_and,
        Bool.not_eq_true] at ht
      exact ht i hi
    · split at h
      · cases h; assumption
      · cases h

theorem readOp_mem_ok {FL : Bridge.FlatLayout} {R : Nat → Bool} {a : Mx.Act} {m : Mx.FMem} {w : Bits}
    {x : Mx.Addr} {v : BitVec 64} (h : Mx.readOp FL R a m w (.mem x) = .ok v) :
    ∃ p bs, Mx.addrOf FL a x = some p ∧ Mx.loadBytes R m p w.bytes = .ok bs ∧ v = Mx.ofBytes bs := by
  cases hp : Mx.addrOf FL a x with
  | none => simp [Mx.readOp, hp, Mx.Res.ofOption, bind] at h
  | some p =>
    cases hl : Mx.loadBytes R m p w.bytes with
    | ok bs =>
      simp [Mx.readOp, hp, hl, Mx.Res.ofOption, bind, pure] at h; exact ⟨p, bs, rfl, hl, h.symm⟩
    | wrong => simp [Mx.readOp, hp, hl, Mx.Res.ofOption, bind] at h
    | stuck => simp [Mx.readOp, hp, hl, Mx.Res.ofOption, bind] at h

/-- Bytes the source may read agree. -/
theorem readBytes_agree {E : ECtx} {h : Open.Heap} {R : Nat → Bool} {M : DataMem} {m : Mx.FMem}
    (hmem : MemAgree E h R M m) {p n : Nat} {bs : List (BitVec 8)} (hR : ∀ i < n, R (p + i) = false)
    (hr : Bridge.Flat.readBytes m p n = some bs) : readBytes (byte M) p n = some bs := by
  rw [← hr]
  exact readBytes_congr fun i hi => hmem _ (hR i hi)

/-- **A value the source reads is the value the code loads.** -/
theorem opVal_of_read {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hbody : BodyAt E s a l k stk ctl)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (w : Bits) {o : Mx.Opnd} (hv : ∀ v ∈ o.vregs, v ∈ a.fn.vregs) {x : BitVec 64}
    (hrd : Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m w o = .ok x) :
    OpVal (ectxOf E a.unit (fidx E a) a.fn) E.I.base s.data w o x := by
  cases o with
  | reg r =>
    cases hrd
    exact homeVal_of_body hbody (hv r (by simp [Mx.Opnd.vregs]))
  | imm => cases hrd; rfl
  | mem ad =>
    obtain ⟨p, bs, hp, hl, rfl⟩ := readOp_mem_ok hrd
    obtain ⟨hR, hr⟩ := loadBytes_ok hl
    have hlen : bs.length = w.bytes := (mapM_range_some _ _ hr).1
    refine ⟨BitVec.ofNat 64 p, bs, addrVal_of_body hP hbody hbody.2.2.2.frameOK.frameIn
      (fun v hv' => hv v (by simpa [Mx.Opnd.vregs] using hv')) hp, ?_, (ldVal_eq w bs hlen).symm⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (addrOf_lt hp), kw_bytes]
    exact readBytes_agree hmem hR hr

/-- Bytes `Mx`'s ordinary access allows are no volatile byte, so their
accesses avoid the volatile ranges. -/
theorem natAv_ord {E : ECtx} {a : Mx.Act} {stk : List Mx.Frame} {p n : Nat}
    (h : ∀ i < n, Mx.ordReserved E.FL a stk (p + i) = false) : NatAv (SpanAvoid E.X.volRanges) p n :=
  fun _ h1 h2 => spanAvoid_ord (a := a) (stk := stk) (by
    simp only [Bridge.Flat.touches, List.any_eq_false, List.mem_range]
    intro i hi; simp [h i hi]) h1 h2

/-- **An operand the source reads ordinarily is read by accesses avoiding
the volatile ranges.** -/
theorem opMemAv_of_read {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} {m : Mx.FMem} (hbody : BodyAt E s a l k stk ctl)
    (w : Bits) {o : Mx.Opnd} (hv : ∀ v ∈ o.vregs, v ∈ a.fn.vregs) {x : BitVec 64}
    (hrd : Mx.readOp E.FL (Mx.ordReserved E.FL a stk) a m w o = .ok x) :
    OpMemAv (ectxOf E a.unit (fidx E a) a.fn) E.I.base (SpanAvoid E.X.volRanges) s.data w o := by
  cases o with
  | mem ad =>
    obtain ⟨p, bs, hp, hl, -⟩ := readOp_mem_ok hrd
    obtain ⟨hR, -⟩ := loadBytes_ok hl
    intro A hA
    have he := AddrVal.unique hA (addrVal_of_body hP hbody hbody.2.2.2.frameOK.frameIn
      (fun v hv' => hv v (by simpa [Mx.Opnd.vregs] using hv')) hp)
    rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (addrOf_lt hp), kw_bytes]
    exact natAv_ord hR
  | _ => trivial

/-! ## `store` -/

/-- **No read-only byte of the image is writable in `Mx`**
(`Mx.writable`: the stack, the units' objects that are not read-only,
the environment's live allocations outside the units' symbols), for live
allocations holding none (`HeapRO`), so a store the source permits does
not fault. From the link (`storeWritable_of`: the loader keeps the stack
out of the read-only data, the link our modifiable objects,
`LinkOut.writable`: out of the `.rodata` hull by
`Link.LinkError.readOnlyObject`, out of the kept `PT_GNU_RELRO` ranges by
`Link.Linked.relroKept`). -/
def StoreWritable (E : ECtx) : Prop :=
  ∀ h y, HeapRO E.I h → E.I.base.ReadOnlyAt y → Mx.writable E.P E.FL h y = false

theorem storeBytes_ok {R ro : Nat → Bool} {m m' : Mx.FMem} {p : Nat} {bs : List (BitVec 8)}
    (h : Mx.storeBytes R ro m p bs = .ok m') :
    (∀ i < bs.length, R (p + i) = false ∧ ro (p + i) = false) ∧
      (∀ i < bs.length, (m (p + i)).isSome) ∧
      m' = fun j => if p ≤ j ∧ j < p + bs.length then bs[j - p]? else m j := by
  unfold Mx.storeBytes at h
  split at h
  · cases h
  · next ht =>
    simp only [Bool.or_eq_true, not_or, Bridge.Flat.touches, List.any_eq_true, List.mem_range, not_exists,
      not_and, Bool.not_eq_true] at ht
    cases hw : Bridge.Flat.writeBytes m p bs with
    | none => rw [hw] at h; cases h
    | some m'' =>
      rw [hw] at h; cases h
      unfold Bridge.Flat.writeBytes at hw
      by_cases hc : (List.range bs.length).all fun i => (m (p + i)).isSome
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hw; subst hw
        simp only [List.all_eq_true, List.mem_range] at hc
        exact ⟨fun i hi => ⟨ht.1 i hi, ht.2 i hi⟩, hc, rfl⟩
      · simp only [hc] at hw; cases hw

/-- A write keeps the source's stack mapped. -/
theorem stackMapped_write {E : ECtx} {m : Mx.FMem} {p : Nat} {bs : List (BitVec 8)} (hm : StackMapped E m) :
    StackMapped E (fun j => if p ≤ j ∧ j < p + bs.length then bs[j - p]? else m j) := by
  intro x h1 h2
  show (if p ≤ x ∧ x < p + bs.length then bs[x - p]? else m x).isSome
  split
  · next hx => rw [List.getElem?_eq_getElem (by omega)]; rfl
  · exact hm x h1 h2

theorem exec_store_ok {P : List Mx.Unit} {FL : Bridge.FlatLayout} {R : Nat → Bool} {a : Mx.Act} {m : Mx.FMem}
    {w : Bits} {x : Mx.Addr} {o : Mx.Opnd} {ρ : Mx.Regs} {m' : Mx.FMem}
    (h : Mx.exec P FL R a m (.store w x o) = .ok (ρ, m')) :
    ∃ v p, Mx.readOp FL R a m w o = .ok v ∧ Mx.addrOf FL a x = some p ∧
      Mx.storeBytes R (fun x => !Mx.writable P FL a.heap x) m p (Mx.bytesOf w v) = .ok m' ∧ ρ = a.regs := by
  cases hv : Mx.readOp FL R a m w o with
  | wrong => simp [Mx.exec, hv, bind] at h
  | stuck => simp [Mx.exec, hv, bind] at h
  | ok v =>
    cases hp : Mx.addrOf FL a x with
    | none => simp [Mx.exec, hv, hp, bind, Mx.Res.ofOption] at h
    | some p =>
      cases hs : Mx.storeBytes R (fun x => !Mx.writable P FL a.heap x) m p (Mx.bytesOf w v) with
      | ok m'' =>
        simp [Mx.exec, hv, hp, hs, bind, Mx.Res.ofOption, pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, p, rfl, rfl, hs, rfl⟩
      | wrong => simp [Mx.exec, hv, hp, hs, bind, Mx.Res.ofOption] at h
      | stuck => simp [Mx.exec, hv, hp, hs, bind, Mx.Res.ofOption] at h

theorem exec_store_cases (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R : Nat → Bool) (a : Mx.Act) (m : Mx.FMem)
    (w : Bits) (x : Mx.Addr) (o : Mx.Opnd) :
    Mx.exec P FL R a m (.store w x o) = .wrong ∨ ∃ ρ m', Mx.exec P FL R a m (.store w x o) = .ok (ρ, m') := by
  cases hv : Mx.readOp FL R a m w o with
  | wrong => left; simp [Mx.exec, hv, bind]
  | stuck =>
    exfalso
    cases o with
    | reg => cases hv
    | imm => cases hv
    | mem ad =>
      cases hp : Mx.addrOf FL a ad with
      | none => simp [Mx.readOp, hp, bind, Mx.Res.ofOption] at hv
      | some p =>
        cases hl : Mx.loadBytes R m p w.bytes with
        | ok => simp [Mx.readOp, hp, hl, bind, Mx.Res.ofOption, pure] at hv
        | wrong => simp [Mx.readOp, hp, hl, bind, Mx.Res.ofOption] at hv
        | stuck =>
          unfold Mx.loadBytes at hl; split at hl
          · cases hl
          · split at hl <;> cases hl
  | ok v =>
    cases hp : Mx.addrOf FL a x with
    | none => left; simp [Mx.exec, hv, hp, bind, Mx.Res.ofOption]
    | some p =>
      cases hs : Mx.storeBytes R (fun x => !Mx.writable P FL a.heap x) m p (Mx.bytesOf w v) with
      | ok m'' => right; exact ⟨a.regs, m'', by simp [Mx.exec, hv, hp, hs, bind, Mx.Res.ofOption, pure]⟩
      | wrong => left; simp [Mx.exec, hv, hp, hs, bind, Mx.Res.ofOption]
      | stuck =>
        exfalso
        unfold Mx.storeBytes at hs; split at hs
        · cases hs
        · split at hs <;> cases hs

theorem bytesOf_length (w : Bits) (v : BitVec 64) : (Mx.bytesOf w v).length = w.bytes := by
  simp [Mx.bytesOf]

/-- **The state after a store** of the `w` bytes of `v` at `p`, none of
them reserved, from a body position: the machine's bytes are the
store's, and the invariant holds of the source's memory after it. -/
theorem store_inv {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) {s : MachineState} {ctl : List Open.Ctl}
    {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {k : Nat} {w : Bits}
    {v : BitVec 64} {p : Nat} {e : MachineData} (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hbody : BodyAt E s a l k stk ctl)
    (hR : ∀ i < w.bytes, Mx.accReserved E.FL a stk (p + i) = false)
    (hend : p + w.bytes ≤ 2 ^ 64) (hke : RegsKeep s.data e scratchRegs) (hdfe : e.df = s.data.df)
    (hme : e.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes ((v.truncate (kw w).bits).toInt)) :
    (∀ y, byte e.dmem y = if p ≤ y ∧ y < p + w.bytes then (Mx.bytesOf w v)[y - p]? else byte s.data.dmem y) ∧
      Inv E e a stk ctl h
        (fun j => if p ≤ j ∧ j < p + (Mx.bytesOf w v).length then (Mx.bytesOf w v)[j - p]? else m j) := by
  have hok := hbody.2.2.2.frameOK
  have hbyte : ∀ y, byte e.dmem y =
      if p ≤ y ∧ y < p + w.bytes then (Mx.bytesOf w v)[y - p]? else byte s.data.dmem y := by
    intro y
    rw [hme, byte_storeInt _ _ _ _ (by rw [kw_bytes]; exact hend), kw_bytes]
    split
    · next hy => rw [← storeInt_bytes w v (by omega), kw_bytes]
    · rfl
  -- the store keeps the reserved bytes outside the pending calls' windows
  have hkeep : ∀ y, (a.reserved y || Mx.stkReserved stk y) = true →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = false → byte e.dmem y = byte s.data.dmem y := by
    intro y hy hw
    rw [hbyte y]
    split
    · next hh =>
      have := hR (y - p) (by omega)
      rw [show p + (y - p) = y by omega] at this
      rcases accReserved_false this with h1 | ⟨-, h1⟩
      · rw [hy] at h1; cases h1
      · rw [hw] at h1; cases h1
    · rfl
  have hkeepA : ∀ y, a.reserved y = true → byte e.dmem y = byte s.data.dmem y := by
    intro y hy
    rw [hbyte y]
    split
    · next hh =>
      have := hR (y - p) (by omega)
      rw [show p + (y - p) = y by omega, hhp.acc_of_reserved hy] at this; cases this
    · rfl
  have hrsp : e.regs.get64 .rsp = s.data.regs.get64 .rsp := hke .rsp (by simp [scratchRegs])
  refine ⟨hbyte, by rw [hdfe]; exact hdf, ⟨fun y hy => ?_, stackMapped_write hmem.mapped⟩, by rw [hrsp]; exact hbody.2.1,
    actHomes_congrR hP.valid hok hkeepA
      (fun r hr => hke r (not_mem_scratchRegs_of_allocatable hr)) hbody.2.2.1, ?_, hhp⟩
  · rw [hbyte y, bytesOf_length]
    split
    · rfl
    · exact hmem y hy
  · exact hbody.2.2.2.congrW hP.valid hN (fun y hy _ hw => hkeep y hy hw)
      (callerView_congr (fun y hy => hkeepA y (hy.reserved hok))
      fun r hr _ => hke r (not_mem_scratchRegs_of_allocatable hr))

/-- **`store` at a body position.** -/
theorem simAt_store {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {x : Mx.Addr} {o : Mx.Opnd} {is : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .store w x o :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (.store w x o :: is) term stk m) := by
  rcases exec_store_cases E.P E.FL (Mx.accReserved E.FL a stk) a m w x o with hw | ⟨ρ, m', hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong (exec_ord_wrong hw)) (Star.refl _), Or.inl trivial⟩
  obtain ⟨v, p, hrd, hp, hst, rfl⟩ := exec_store_ok hex
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hst
  rw [bytesOf_length] at hRro hmap
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.store w x o ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.store w x o).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hov := opVal_of_read hP hbody hmem w (o := o) (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hrd
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  -- the bytes written are mapped on the machine
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  obtain ⟨old, hold⟩ : ∃ old, readBytes (byte s.data.dmem) p w.bytes = some old := by
    cases hr : readBytes (byte s.data.dmem) p w.bytes with
    | some old => exact ⟨old, rfl⟩
    | none =>
      obtain ⟨i, hi, hn⟩ := mapM_range_none _ hr
      have := hmapM i hi; rw [hn] at this; cases this
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr (.store w x o)) :=
    allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons_of _ rfl, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hS := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hne : (ectxOf E a.unit (fidx E a) a.fn).instr (.store w x o) ≠ [] := by
    simp only [SCtx.instr]
    exact List.append_ne_nil_of_right_ne_nil _ (by cases w <;> simp [storeAt])
  have hne' : ∃ c i', (sized ((ectxOf E a.unit (fidx E a) a.fn).instr (.store w x o)))[0]? = some c ∧
      c.directive = .instr i' := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨i', hi'⟩ := hall d (by rw [hds]; exact List.mem_cons_self ..)
    exact ⟨⟨d, dirSize d⟩, i', by rw [hds]; rfl, hi'⟩
  rcases exec_ord E.P E.FL a stk m (.store w x o) with hwr | heq
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hwr) (Star.refl _), Or.inl trivial⟩
  -- the source's ordinary step reads and writes no volatile byte
  obtain ⟨v', p', hrdo, hpo, hsto, -⟩ := exec_store_ok (heq.trans hex)
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hpo)
  obtain ⟨hRo, -, -⟩ := storeBytes_ok hsto
  rw [bytesOf_length] at hRo
  refine simAt_body_run hP hu hf rfl hb hdrop hbody.1 henv rfl hne'
    (Q := fun e => RegsKeep s.data e scratchRegs ∧ e.df = s.data.df ∧
      e.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes ((v.truncate (kw w).bits).toInt))
    (instr_store hS hsafe hvs hov hA (by rw [hpA, kw_bytes]; exact hold) hW
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv))
      (opMemAv_of_read hP hbody w (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hrdo)
      (by rw [hpA, kw_bytes]; exact natAv_ord fun i hi => (hRo i hi).1) fun e h1 h2 h3 => ⟨h1, h2, h3⟩)
    fun e ⟨hke, hdfe, hme⟩ => ⟨_, Plus.step (l := none) (Mx.Step.exec (by rw [heq]; exact hex)) (Star.refl _),
      (store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme).2.toMatch hhp hb hdrop hterm⟩

/-! ## Every instruction other than a call, at a body position -/

theorem readOp_ne_stuck (FL : Bridge.FlatLayout) (R : Nat → Bool) (a : Mx.Act) (m : Mx.FMem) (w : Bits)
    (o : Mx.Opnd) : Mx.readOp FL R a m w o ≠ .stuck := by
  intro hv
  cases o with
  | reg => cases hv
  | imm => cases hv
  | mem ad =>
    cases hp : Mx.addrOf FL a ad with
    | none => simp [Mx.readOp, hp, bind, Mx.Res.ofOption] at hv
    | some p =>
      cases hl : Mx.loadBytes R m p w.bytes with
      | ok => simp [Mx.readOp, hp, hl, bind, Mx.Res.ofOption, pure] at hv
      | wrong => simp [Mx.readOp, hp, hl, bind, Mx.Res.ofOption] at hv
      | stuck =>
        unfold Mx.loadBytes at hl; split at hl
        · cases hl
        · split at hl <;> cases hl

/-- A `StraightK` instruction whose operand reads `wrong` is `wrong`. -/
theorem exec_straight_wrong {P : List Mx.Unit} {FL : Bridge.FlatLayout} {R : Nat → Bool} {a : Mx.Act}
    {m : Mx.FMem} {i : Mx.Instr} (hi : StraightK i) (hw : Mx.readOp FL R a m (opndOf i).1 (opndOf i).2 = .wrong) :
    Mx.exec P FL R a m i = .wrong := by
  cases i <;> first | exact absurd hi id | (simp only [opndOf] at hw; simp [Mx.exec, hw, bind]; done) | (exfalso; cases hw)

/-- **A `StraightK` instruction at a body position**, any operand. -/
theorem simAt_straightM {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hi : StraightK i) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  have hib : i ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hov : ∀ v ∈ (opndOf i).2.vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib (by
    cases i <;> first | exact absurd hi id | simp_all [opndOf, Mx.Instr.vregs, Mx.Opnd.vregs])
  cases hro : Mx.readOp E.FL (Mx.ordReserved E.FL a stk) a m (opndOf i).1 (opndOf i).2 with
  | wrong =>
    exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong (exec_straight_wrong hi hro)) (Star.refl _),
      Or.inl trivial⟩
  | stuck => exact absurd hro (readOp_ne_stuck _ _ _ _ _ _)
  | ok v =>
    have hr : Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m (opndOf i).1 (opndOf i).2 = .ok v := by
      rcases readOp_ord E.FL a stk m (opndOf i).1 (opndOf i).2 with h' | h'
      · rw [hro] at h'; cases h'
      · rw [← h', hro]
    exact simAt_straight hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv hi hr
      (opVal_of_read hP hbody hmem _ hov hr) (opMemAv_of_read hP hbody _ hov hro)

/-- **`lea` at a body position**: an undefined address is `wrong`. -/
theorem simAt_leaM {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {dst : Mx.VReg} {x : Mx.Addr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame}
    {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .lea dst x :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) :
    SimAt E (.run s ctl h) (.run a (.lea dst x :: is) term stk m) := by
  cases hA : Mx.addrOf E.FL a x with
  | none =>
    refine .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong ?_) (Star.refl _), Or.inl trivial⟩
    simp [Mx.exec, hA, bind, Mx.Res.ofOption]
  | some p =>
    exact simAt_lea hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv (by rw [hA]; rfl)

/-! ## Volatile stores -/

/-- The bytes of a volatile store's value, as its event carries it, are
the bytes it stores. -/
theorem valBytes_low (w : Bits) (v : BitVec 64) : Abi.valBytes (.mk w.n (Mx.low w v)) = Mx.bytesOf w v := by
  simp only [Abi.valBytes, Abi.leBytes, Mx.bytesOf, Mx.low, BitVec.toNat_setWidth]
  rw [show w.n / 8 = w.bytes by cases w <;> rfl]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  apply BitVec.eq_of_toNat_eq
  have h256 : (256 : Nat) ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, bits_n_eq, h256,
    show 8 * w.bytes = 8 * i + 8 * (w.bytes - i) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem vexec_vstore_ok {P : List Mx.Unit} {FL : Bridge.FlatLayout} {R Ro : Nat → Bool} {a : Mx.Act} {m : Mx.FMem}
    {w : Bits} {x : Mx.Addr} {o : Mx.Opnd} {ev : C.Event} {ρ : Mx.Regs} {m' : Mx.FMem}
    (h : Mx.vexec P FL R Ro a m (.vstore w x o) = .ok (ev, ρ, m')) :
    ∃ v p, Mx.readOp FL Ro a m w o = .ok v ∧ Mx.addrOf FL a x = some p ∧
      Mx.storeBytes R (fun x => !Mx.writable P FL a.heap x) m p (Mx.bytesOf w v) = .ok m' ∧ ρ = a.regs ∧
      ev = .vol true p (.mk w.n (Mx.low w v)) := by
  cases hv : Mx.readOp FL Ro a m w o with
  | wrong => simp [Mx.vexec, hv, bind] at h
  | stuck => simp [Mx.vexec, hv, bind] at h
  | ok v =>
    cases hp : Mx.addrOf FL a x with
    | none => simp [Mx.vexec, hv, hp, bind, Mx.Res.ofOption] at h
    | some p =>
      cases hs : Mx.storeBytes R (fun x => !Mx.writable P FL a.heap x) m p (Mx.bytesOf w v) with
      | ok m'' =>
        simp [Mx.vexec, hv, hp, hs, bind, Mx.Res.ofOption, pure] at h
        exact ⟨v, p, rfl, rfl, h.2.2 ▸ hs, h.2.1.symm, h.1.symm⟩
      | wrong => simp [Mx.vexec, hv, hp, hs, bind, Mx.Res.ofOption] at h
      | stuck => simp [Mx.vexec, hv, hp, hs, bind, Mx.Res.ofOption] at h

theorem vexec_vstore_cases (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R Ro : Nat → Bool) (a : Mx.Act) (m : Mx.FMem)
    (w : Bits) (x : Mx.Addr) (o : Mx.Opnd) :
    Mx.vexec P FL R Ro a m (.vstore w x o) = .wrong ∨
      ∃ ev ρ m', Mx.vexec P FL R Ro a m (.vstore w x o) = .ok (ev, ρ, m') := by
  cases hv : Mx.readOp FL Ro a m w o with
  | wrong => left; simp [Mx.vexec, hv, bind]
  | stuck => exact absurd hv (readOp_ne_stuck _ _ _ _ _ _)
  | ok v =>
    cases hp : Mx.addrOf FL a x with
    | none => left; simp [Mx.vexec, hv, hp, bind, Mx.Res.ofOption]
    | some p =>
      cases hs : Mx.storeBytes R (fun x => !Mx.writable P FL a.heap x) m p (Mx.bytesOf w v) with
      | ok m'' =>
        right
        exact ⟨.vol true p (.mk w.n (Mx.low w v)), a.regs, m'', by simp [Mx.vexec, hv, hp, hs, bind, Mx.Res.ofOption, pure]⟩
      | wrong => left; simp [Mx.vexec, hv, hp, hs, bind, Mx.Res.ofOption]
      | stuck =>
        exfalso
        unfold Mx.storeBytes at hs; split at hs
        · cases hs
        · split at hs <;> cases hs

/-- The code of a store up to its access: the operand into `rax`, the
address into `rcx`, every access granted satisfying `Av`. -/
theorem seq_storePre {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop} {Q : MachineData → Prop}
    {pc : Int64} {s : MachineData}
    {c : SCtx} {w : Bits} {a : Mx.Addr} {o : Mx.Opnd} {A x : BitVec 64}
    (hS : Spans I pc (sized (c.ldOp w .rax o ++ c.addr a)))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (ha : AddrVal c I s a A) (ho : AddrOut c a [.rax, .rcx, .rdx])
    (hvo : OpAv c I Av s w o) (hva : AddrAv c Av s a)
    (hQ : ∀ e, RegEffect s e [.rax, .rcx, .rdx] → e.regs.get64 .rax = x → e.regs.get64 .rcx = A → Q e) :
    SeqWpA I F Av Q pc (sized (c.ldOp w .rax o ++ c.addr a)) s :=
  seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS
    (fun hS1 hk => seq_ldOp hS1 (by decide) hx hok hvo fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun d ⟨h1, h2⟩ hS2 => seq_addr hS2 (ha.keep h1 ho) (IndexOut.mono ho.2 (by simp)) (hva.keep h1 (by simp))
      fun e he heA => hQ e (RegEffect.comp h1 he (by simp) (by simp)) (by rw [he.regs .rax (by simp), h2]) heA

/-- A label after straight-line code is run as nothing, with no access. -/
theorem SeqWpA.snoc_label {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop} {Q : MachineData → Prop}
    {pc : Int64} {a : Code} {l : Kraken.Label} {s : MachineData}
    (h : SeqWpA I F Av Q pc (sized a) s) : SeqWpA I F Av Q pc (sized (a ++ [.label l])) s := by
  rw [sized_append]
  refine SeqWpA.append (SeqWpA.mono (fun d hd => ?_) h)
  exact SeqWp.toA_noAcc (code := [.label l]) ⟨by noacc, trivial⟩ (SeqWp.snoc_label (a := []) hd)

/-- **`vstore` at a body position**: when the source's `vexec`
succeeds, the store's code, whose last instruction's step, labelled
(`.mem`) by its one write, matches the source's volatile store event
(`Abi.AccsMatch.vol`); when it fails, the source goes wrong
(`Step.volWrong`) and nothing is matched. -/
theorem simAt_vstore {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {x : Mx.Addr} {o : Mx.Opnd} {is : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .vstore w x o :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (.vstore w x o :: is) term stk m) := by
  rcases vexec_vstore_cases E.P E.FL (Mx.accReserved E.FL a stk) (Mx.ordReserved E.FL a stk) a m w x o with
    hw | ⟨ev, ρ, m', hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.volWrong hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨v, p, hrd, hp, hst, rfl, rfl⟩ := vexec_vstore_ok hex
  have hrdo := hrd
  replace hrd := readOp_ord_ok hrd
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hst
  rw [bytesOf_length] at hRro hmap
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.vstore w x o ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.vstore w x o).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hov := opVal_of_read hP hbody hmem w (o := o) (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hrd
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hvo : OpAv (ectxOf E a.unit (fidx E a) a.fn) E.I.base (SpanAvoid E.X.volRanges) s.data w o :=
    opAv_of (fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv])))
      (opMemAv_of_read hP hbody w (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hrdo)
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  obtain ⟨old, hold⟩ : ∃ old, readBytes (byte s.data.dmem) p w.bytes = some old := by
    cases hr : readBytes (byte s.data.dmem) p w.bytes with
    | some old => exact ⟨old, rfl⟩
    | none =>
      obtain ⟨i, hi, hn⟩ := mapM_range_none _ hr
      have := hmapM i hi; rw [hn] at this; cases this
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hao : AddrOut c x [.rax, .rcx, .rdx] := by
    rw [← hcdef]
    exact hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hokO : OpOK c o := by
    rw [← hcdef]
    cases o with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a'; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  obtain ⟨i', hi'⟩ : ∃ i', storeAt w = [.instr i'] := by cases w <;> exact ⟨_, rfl⟩
  have hcode0 : c.instr (.vstore w x o) = (c.ldOp w .rax o ++ c.addr x) ++ [.instr i'] := by
    simp only [SCtx.instr, hi']
  -- the code at body position `k`: the access instruction carries its label
  have hcode : c.instrAt l k (.vstore w x o) =
      (c.ldOp w .rax o ++ c.addr x) ++ (.label (volLabel c.o c.fi l k) :: [.instr i']) := by
    simp only [SCtx.instrAt, hi', List.append_assoc]
  have hcode' : c.instrAt l k (.vstore w x o) =
      (c.ldOp w .rax o ++ c.addr x ++ [.label (volLabel c.o c.fi l k)]) ++ .instr i' :: [] := by
    rw [hcode]; simp
  -- the code's spans
  have hall : AllI (c.ldOp w .rax o ++ c.addr x) := fun d hd =>
    allI_instr c (.vstore w x o) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) d
      (by rw [hcode0]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  -- the next body position
  have hk : b.body[k]? = some (.vstore w x o) := getElem?_of_drop hdrop
  have hnext : E.pl.body a.unit (fidx E a) l (k + 1) =
      E.pl.body a.unit (fidx E a) l k + (c.ldOp w .rax o ++ c.addr x ++ [(.label (volLabel c.o c.fi l k) : Directive)]).length + 1 := by
    rw [hP.body _ _ _ _ _ _ _ hu hf hb, hP.body _ _ _ _ _ _ _ hu hf hb, instrOff_succ _ _ _ _ _ _ _ hk]
    have : (sctxOf (E.opts a.unit) (E.fns a.unit) (fidx E a) a.fn (E.al a.fn)).instrAt l k (.vstore w x o) =
        c.instrAt l k (.vstore w x o) := by rw [← hcdef]; rfl
    rw [this, hcode]; simp; omega
  refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode')
    (SeqWpA.snoc_label (seq_storePre (F := fun _ => False) (Q := fun e => RegEffect s.data e [.rax, .rcx, .rdx] ∧
      e.regs.get64 .rax = v ∧ e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre
      hov hokO hA hao hvo hva
      fun e h1 h2 h3 => ⟨h1, h2, h3⟩)) ?_
  intro t htpc hexec _ ⟨hm, hmx, hmA⟩
  have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
  refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.ldOp w .rax o ++ c.addr x ++ [(.label (volLabel c.o c.fi l k) : Directive)]).length + 1) ∧
      t'.data = { t.data with
        dmem := Mem.storeInt t.data.dmem (t.data.regs.get64 .rcx) (kw w).bytes
          ((t.data.regs.get64 .rax).truncate (kw w).bits).toInt }, ?_, ?_⟩
  · have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some old := by
      rw [hm.dmem, hrA, kw_bytes]; exact hold
    have hW' : ∀ y, (t.data.regs.get64 .rcx).toNat ≤ y → y < (t.data.regs.get64 .rcx).toNat + (kw w).bytes →
        ¬ E.I.base.ReadOnlyAt y := by rw [hmA]; exact hW
    letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    cases w <;> simp only [storeAt, i64, List.cons.injEq, and_true, Kraken.Directive.instr.injEq] at hi' <;>
      subst hi' <;> exact wp_st hexec (eaddr_atReg0 _ _ _) hr hW' ⟨rfl, rfl⟩
  · intro t' accs ⟨ht'pc, ht'd⟩ ho
    have h1 := outA_storeAt (s := t.data) hi' (by rw [hrA]; exact hend) ho t' rfl
    rw [hrA] at h1
    have hl := lift_write1 t.data.dmem t'.data.dmem h1
    have hme : t'.data.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes
        ((v.truncate (kw w).bits).toInt) := by rw [ht'd, hm.dmem, hmA, hmx]
    have hke : RegsKeep s.data t'.data scratchRegs := by
      rw [ht'd]; exact hm.regs.mono (by simp [scratchRegs])
    have hdfe : t'.data.df = s.data.df := by rw [ht'd]; exact hm.df
    obtain ⟨hbyte, hv⟩ := store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme
    refine ⟨[.vol true p (.mk w.n (Mx.low w v))], _, ?_, Plus.step (l := some _) (Mx.Step.vol hex) (Star.refl _), ?_⟩
    · obtain ⟨span, hacc, -, -⟩ := h1
      subst hacc
      show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
      rw [hl]
      refine .mem (Abi.AccsMatch.vol .nil rfl (by cases w <;> rfl) ?_)
      rw [valBytes_low]
      show (List.range w.bytes).mapM _ = _
      exact mapM_range_of _ _ (bytesOf_length w v) fun i hi => by
        rw [hbyte, ite_eq_left ⟨by omega, by omega⟩, show p + i - p = i by omega]
    · have ht' : t' = ⟨t'.data, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ := by
        cases t'; simp only at ht'pc ⊢; rw [ht'pc, hnext]
      rw [ht']
      exact hv.toMatch hhp hb hdrop hterm

/-! ## Volatile loads -/

theorem vexec_vload_ok {P : List Mx.Unit} {FL : Bridge.FlatLayout} {R Ro : Nat → Bool} {a : Mx.Act} {m : Mx.FMem}
    {w : Bits} {d : Mx.VReg} {x : Mx.Addr} {ev : C.Event} {ρ : Mx.Regs} {m' : Mx.FMem}
    (h : Mx.vexec P FL R Ro a m (.vload w d x) = .ok (ev, ρ, m')) :
    ∃ p bs, Mx.addrOf FL a x = some p ∧ Mx.loadBytes R m p w.bytes = .ok bs ∧
      ρ = a.regs.setW w d (Mx.low w (Mx.ofBytes bs)) ∧ m' = m ∧
      ev = .vol false p (.mk w.n (Mx.low w (Mx.ofBytes bs))) := by
  cases hp : Mx.addrOf FL a x with
  | none => simp [Mx.vexec, hp, bind, Mx.Res.ofOption] at h
  | some p =>
    cases hl : Mx.loadBytes R m p w.bytes with
    | ok bs =>
      simp [Mx.vexec, hp, hl, bind, Mx.Res.ofOption, pure] at h
      exact ⟨p, bs, rfl, hl, h.2.1.symm, h.2.2.symm, h.1.symm⟩
    | wrong => simp [Mx.vexec, hp, hl, bind, Mx.Res.ofOption] at h
    | stuck => simp [Mx.vexec, hp, hl, bind, Mx.Res.ofOption] at h

theorem vexec_vload_cases (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R Ro : Nat → Bool) (a : Mx.Act) (m : Mx.FMem)
    (w : Bits) (d : Mx.VReg) (x : Mx.Addr) :
    Mx.vexec P FL R Ro a m (.vload w d x) = .wrong ∨
      ∃ ev ρ m', Mx.vexec P FL R Ro a m (.vload w d x) = .ok (ev, ρ, m') := by
  cases hp : Mx.addrOf FL a x with
  | none => left; simp [Mx.vexec, hp, bind, Mx.Res.ofOption]
  | some p =>
    cases hl : Mx.loadBytes R m p w.bytes with
    | ok bs =>
      right
      exact ⟨.vol false p (.mk w.n (Mx.low w (Mx.ofBytes bs))), a.regs.setW w d (Mx.low w (Mx.ofBytes bs)), m,
        by simp [Mx.vexec, hp, hl, bind, Mx.Res.ofOption, pure]⟩
    | wrong => left; simp [Mx.vexec, hp, hl, bind, Mx.Res.ofOption]
    | stuck =>
      exfalso
      unfold Mx.loadBytes at hl; split at hl
      · cases hl
      · split at hl <;> cases hl

/-- **`vload` at a body position**: when the source's `vexec`
succeeds, its address and its access, whose step, labelled (`.mem`) by
its one read, matches the source's volatile load event
(`Abi.AccsMatch.vol`; when it fails, the source goes wrong); the
code after it, a call's `callRet`, is the continuation (`ContAt`, through
`ContSite`). -/
theorem simAt_vload {E : ECtx} (hP : Placed E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {d : Mx.VReg} {x : Mx.Addr} {is : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .vload w d x :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) :
    SimAt E (.run s ctl h) (.run a (.vload w d x :: is) term stk m) := by
  rcases vexec_vload_cases E.P E.FL (Mx.accReserved E.FL a stk) (Mx.ordReserved E.FL a stk) a m w d x with
    hw | ⟨ev, ρ, m', hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.volWrong hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨p, bs, hp, hl, rfl, rfl, rfl⟩ := vexec_vload_ok hex
  obtain ⟨hR, hrb⟩ := loadBytes_ok hl
  have hrd : readBytes (byte s.data.dmem) p w.bytes = some bs := readBytes_agree hmem hR hrb
  have hbl : bs.length = w.bytes := (mapM_range_some _ _ hrd).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.vload w d x ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.vload w d x).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := (mapM_range_some _ _ hrd).2 (w.bytes - 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at this
    have := byte_lt this; omega
  have hk : b.body[k]? = some (.vload w d x) := getElem?_of_drop hdrop
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hix : IndexOut c x.index [.rcx] := by
    rw [← hcdef]
    exact hsafe.indexOut (fun q hq => hvs _ (by
      obtain ⟨bb, ix, dp⟩ := x; cases ix <;> cases hq
      cases bb <;> simp [Mx.Instr.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
  obtain ⟨i', hi'⟩ : ∃ i', loadAt w .rax = [.instr i'] := by cases w <;> exact ⟨_, rfl⟩
  -- the code at body position `k`: the access instruction carries its label
  have hcode : c.instrAt l k (.vload w d x) =
      c.addr x ++ (.label (volLabel c.o c.fi l k) :: .instr i' :: callRet c.toFCtx false (some (w, d))) := by
    rw [instrAt_vload]; simp only [callPre, hi', List.append_assoc, List.cons_append, List.nil_append]
  have hcode' : c.instrAt l k (.vload w d x) =
      (c.addr x ++ [.label (volLabel c.o c.fi l k)]) ++ .instr i' :: callRet c.toFCtx false (some (w, d)) := by
    rw [hcode]; simp
  have hall : AllI (c.addr x) := fun dd hd =>
    allI_instr c (.vload w d x) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h) dd
      (by simp only [SCtx.instr, SCtx.ldOp, List.append_assoc]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hcont : E.pl.cont a.unit (fidx E a) l k = E.pl.body a.unit (fidx E a) l k + (c.addr x ++ [(.label (volLabel c.o c.fi l k) : Directive)]).length + 1 := by
    rw [hP.cont _ _ _ _ _ _ _ _ hu hf hb hk, hcdef]
    simp only [callPre, hi', List.length_append, List.length_cons, List.length_nil]; omega
  refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode')
    (SeqWpA.snoc_label (seq_addr (F := fun _ => False) (Q := fun e => RegEffect s.data e [.rcx, .rdx] ∧
      e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre hA hix hva fun e h1 h2 => ⟨h1, h2⟩)) ?_
  intro t htpc hexec hnx ⟨hm, hmA⟩
  have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
  have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
    rw [hm.dmem, hrA, kw_bytes]; exact hrd
  have hw := seq_loadAt (I := E.I.base) (F := fun _ => False) (pc := t.pc) (R := .rax)
    (Q := fun e => RegEffect t.data e [.rax] ∧ e.regs.get64 .rax = ldVal w bs)
    (by rw [hi']; exact ⟨hnx ▸ hexec, trivial⟩) hr fun e h1 h2 => ⟨h1, h2⟩
  rw [hi'] at hw
  simp only [sized, List.map, SeqWp, Step1, hnx] at hw
  refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.addr x ++ [(.label (volLabel c.o c.fi l k) : Directive)]).length + 1) ∧
    RegEffect t.data t'.data [.rax] ∧ t'.data.regs.get64 .rax = ldVal w bs, hw, ?_⟩
  intro t' accs ⟨ht'pc, he, hrax⟩ ho
  have h1 := outA_loadAt (s := t.data) hi' (by rw [hrA]; exact hend) ho t' rfl
  rw [hrA] at h1
  have hl1 := lift_read1 t.data.dmem (some t'.data.dmem) h1
  refine ⟨[.vol false p (.mk w.n (Mx.low w (Mx.ofBytes bs)))], _, ?_,
    Plus.step (l := some _) (Mx.Step.vol hex) (Star.refl _), ?_⟩
  · obtain ⟨span, hacc, -, -⟩ := h1
    subst hacc
    show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
    rw [hl1]
    refine .mem (Abi.AccsMatch.vol .nil rfl (by cases w <;> rfl) ?_)
    show (List.range w.bytes).mapM _ = some (Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)))
    rw [valBytes_ofBytes hbl, hm.dmem]
    exact hrd
  · -- the continuation
    have hregs : ∀ r ∈ allocatable, t'.data.regs.get64 r = s.data.regs.get64 r := fun r hr => by
      have hs := not_mem_scratchRegs_of_allocatable hr
      rw [he.regs r (fun h' => hs (by simp at h'; simp [scratchRegs, h'])),
        hm.regs r (fun h' => hs (by simp at h'; rcases h' with rfl | rfl <;> simp [scratchRegs]))]
    have hdm : t'.data.dmem = s.data.dmem := he.dmem.trans hm.dmem
    have hrsp : t'.data.regs.get64 .rsp = s.data.regs.get64 .rsp := by
      rw [he.regs .rsp (by simp), hm.regs .rsp (by simp)]
    refine ⟨hhp.regs _, by rw [he.df, hm.df]; exact hdf, by rw [hdm]; exact hmem, l, b, k + 1, hb,
      by rw [← List.drop_drop, hdrop]; rfl, hterm, ?_, .inr (.inr ⟨k, some (w, false, some d), is, term, rfl,
        .inr ⟨b, hb, by rw [← List.drop_drop, hdrop]; rfl, hterm, w, d, x, rfl, hk⟩, ?_, ?_, ?_, ?_, ?_⟩)⟩
    · have : (b.body.drop k).length = b.body.length - k := List.length_drop ..
      rw [hdrop] at this; simp at this; omega
    · show t'.pc.toBitVec = (E.addr (E.pl.cont a.unit (fidx E a) l k)).toBitVec
      rw [ht'pc, hcont]
    · rw [hrsp]; exact hbody.2.1
    · intro w' r hr
      simp only [Mx.Instr.retReg, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [Mx.Regs.setW, Mx.Regs.set, retVal, Bool.false_eq_true, ite_false, ite_true, hrax, ldVal_eq w bs hbl]
      rfl
    · intro v hv hne
      have hvd : v ≠ d := fun e => hne (w, d) rfl e.symm
      have := actHomes_congrR (ρ' := t'.data.regs.get64) (M' := t'.data.dmem) hP.valid hok (fun y _ => by rw [hdm])
        hregs hbody.2.2.1 v hv
      have hrv : (a.regs.setW w d (Mx.low w (Mx.ofBytes bs))) v = a.regs v := by
        simp [Mx.Regs.setW, Mx.Regs.set, hvd]
      show HomeIn (fctx E a) t'.data.regs.get64 t'.data.dmem a.sp v ((a.regs.setW w d (Mx.low w (Mx.ofBytes bs))) v)
      rw [hrv]; exact this
    · exact (hbody.2.2.2.congr (M' := t'.data.dmem) hP.valid (fun y _ => by rw [hdm])
        (callerView_congr (ρ' := t'.data.regs.get64) (M' := t'.data.dmem) (fun y _ => by rw [hdm])
          fun r hr _ => hregs r hr)).withRegs _

/-! ## Atomic operations (docs/design/ATOMICS.md, PR A3) -/

theorem loadBytes_ne_stuck (R : Nat → Bool) (m : Mx.FMem) (p n : Nat) : Mx.loadBytes R m p n ≠ .stuck := by
  intro hl; unfold Mx.loadBytes at hl; split at hl
  · cases hl
  · split at hl <;> cases hl

theorem storeBytes_ne_stuck (R ro : Nat → Bool) (m : Mx.FMem) (p : Nat) (bs : List (BitVec 8)) :
    Mx.storeBytes R ro m p bs ≠ .stuck := by
  intro hs; unfold Mx.storeBytes at hs; split at hs
  · cases hs
  · split at hs <;> cases hs

/-- What an atomic read-modify-write (or store) at `x` does in `Mx`: it
goes wrong, or the `w` bytes at `x`'s address are accessible and read as
`bs` (for a read-modify-write, the bytes it reads; for a store, only a
witness that they are mapped, which the `xchg` of its code needs), it
writes the bytes of `V bs` there, and leaves the registers `ρf bs`. -/
def AtomStep (P : List Mx.Unit) (FL : Bridge.FlatLayout) (a : Mx.Act) (m : Mx.FMem) (i : Mx.Instr) (w : Bits)
    (x : Mx.Addr) (V : List (BitVec 8) → BitVec 64) (ρf : List (BitVec 8) → Mx.Regs) : Prop :=
  ∀ R, Mx.exec P FL R a m i = .wrong ∨ ∃ p bs m', Mx.addrOf FL a x = some p ∧
    (∀ i < w.bytes, R (p + i) = false) ∧ Bridge.Flat.readBytes m p w.bytes = some bs ∧
    Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (V bs)) = .ok m' ∧
    Mx.exec P FL R a m i = .ok (ρf bs, m')

/-- The steps of the four memory-writing atomics share one shape. -/
theorem atomStep_of {P : List Mx.Unit} {FL : Bridge.FlatLayout} {a : Mx.Act} {m : Mx.FMem} {i : Mx.Instr} {w : Bits}
    {x : Mx.Addr} {V : List (BitVec 8) → BitVec 64} {ρf : List (BitVec 8) → Mx.Regs}
    (he : ∀ R, Mx.exec P FL R a m i = (do
      let p ← Mx.Res.ofOption (Mx.addrOf FL a x)
      let bs ← Mx.loadBytes R m p w.bytes
      let m' ← Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (V bs))
      pure (ρf bs, m'))) :
    AtomStep P FL a m i w x V ρf := by
  intro R
  rw [he R]
  cases hp : Mx.addrOf FL a x with
  | none => left; simp [bind, Mx.Res.ofOption]
  | some p =>
    cases hl : Mx.loadBytes R m p w.bytes with
    | wrong => left; simp [bind, Mx.Res.ofOption, hl]
    | stuck => exact absurd hl (loadBytes_ne_stuck _ _ _ _)
    | ok bs =>
      cases hs : Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (V bs)) with
      | wrong => left; simp [bind, Mx.Res.ofOption, hl, hs]
      | stuck => exact absurd hs (storeBytes_ne_stuck _ _ _ _ _)
      | ok m' =>
        right
        obtain ⟨h1, h2⟩ := loadBytes_ok hl
        exact ⟨p, bs, m', rfl, h1, h2, hs, by simp [bind, Mx.Res.ofOption, hl, hs, pure]⟩

/-- `astore`'s step has `AtomStep`'s shape: the bytes it writes are
readable. -/
theorem atomStep_astore (P : List Mx.Unit) (FL : Bridge.FlatLayout) (a : Mx.Act) (m : Mx.FMem) (w : Bits)
    (o : LeanCFrontend.Ast.MemOrder) (x : Mx.Addr) (src : Mx.VReg) :
    AtomStep P FL a m (.astore w o x src) w x (fun _ => a.regs src) (fun _ => a.regs) := by
  intro R
  show (do
      let p ← Mx.Res.ofOption (Mx.addrOf FL a x)
      let m' ← Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (a.regs src))
      pure (a.regs, m')) = _ ∨ _
  cases hp : Mx.addrOf FL a x with
  | none => left; simp [bind, Mx.Res.ofOption]
  | some p =>
    cases hs : Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (a.regs src)) with
    | wrong => left; simp [bind, Mx.Res.ofOption, hs]
    | stuck => exact absurd hs (storeBytes_ne_stuck _ _ _ _ _)
    | ok m' =>
      right
      obtain ⟨hR, hmap, -⟩ := storeBytes_ok hs
      rw [bytesOf_length] at hR hmap
      obtain ⟨bs, hbs⟩ : ∃ bs, Bridge.Flat.readBytes m p w.bytes = some bs := by
        cases hr : Bridge.Flat.readBytes m p w.bytes with
        | some bs => exact ⟨bs, rfl⟩
        | none =>
          obtain ⟨i, hi, hn⟩ := mapM_range_none _ hr
          have := hmap i hi; rw [hn] at this; cases this
      exact ⟨p, bs, m', rfl, fun i hi => (hR i hi).1, hbs, hs, by simp [Mx.exec, hp, bind, Mx.Res.ofOption, hs, pure]⟩

theorem low_ofBytes {w : Bits} {bs : List (BitVec 8)} (hl : bs.length = w.bytes) :
    (Mx.low w (Mx.ofBytes bs)).setWidth 64 = Mx.ofBytes bs := by
  have hlt := natOfBytes_lt bs
  rw [hl] at hlt
  apply BitVec.eq_of_toNat_eq
  simp only [Mx.low, BitVec.toNat_setWidth, ofBytes_toNat hl, bits_n_eq]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt
    (Nat.pow_le_pow_right (by decide) (by have := bytes_le8 w; omega)))]

theorem leVal_eq_trunc {w : Bits} {bs : List (BitVec 8)} (hl : bs.length = w.bytes) :
    leVal (kw w) bs = (Mx.ofBytes bs).truncate (kw w).bits := by
  rw [← ldVal_eq w bs hl]
  simp only [ldVal, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  rw [BitVec.setWidth_setWidth_of_le _ (by cases w <;> decide), BitVec.setWidth_eq]

theorem sw64 {n : Nat} (v : BitVec n) (h : n ≤ 64) : (v.setWidth 64).setWidth n = v := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

/-- The value `axadd`'s code stores is the source's. -/
theorem axadd_val (sub : Bool) (w : Bits) {bs : List (BitVec 8)} (hl : bs.length = w.bytes) (y : BitVec 64) :
    (((if sub then Mx.low w (Mx.ofBytes bs) - Mx.low w y else Mx.low w (Mx.ofBytes bs) + Mx.low w y).setWidth 64).truncate
      (kw w).bits) =
      (if sub then - y.truncate (kw w).bits else y.truncate (kw w).bits) + leVal (kw w) bs := by
  rw [leVal_eq_trunc hl]
  cases w <;> cases sub <;>
    simp only [Mx.low, BitVec.truncate_eq_setWidth, Bits.n, kw, Width.bits, Bool.false_eq_true, ite_false, ite_true,
      sw64 (n := 8) _ (by decide), sw64 (n := 16) _ (by decide), sw64 (n := 32) _ (by decide),
      sw64 (n := 64) _ (by decide)] <;>
    first | exact BitVec.add_comm _ _ | exact (BitVec.sub_eq_add_neg _ _).trans (BitVec.add_comm _ _)

/-- The value `alock`'s code stores is the source's. -/
theorem alock_val (op : Mx.LockOp) (w : Bits) {bs : List (BitVec 8)} (hl : bs.length = w.bytes) (y : BitVec 64) :
    ((op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w y)).setWidth 64).truncate (kw w).bits =
      op.eval (leVal (kw w) bs) (y.truncate (kw w).bits) := by
  rw [leVal_eq_trunc hl]
  cases w <;>
    simp only [Mx.low, BitVec.truncate_eq_setWidth, Bits.n, kw, Width.bits,
      sw64 (n := 8) _ (by decide), sw64 (n := 16) _ (by decide), sw64 (n := 32) _ (by decide),
      sw64 (n := 64) _ (by decide)]

/-- **A memory-writing atomic at a body position**, generically: if its
`Mx` step has `AtomStep`'s shape and its code, run from the matched
state with the object's bytes `bs` readable, ends where the bytes of
`V bs` are stored (after scratch registers changed) and `Post bs` holds,
and `Post` leads from the invariant after the store to the next match,
the pair is `SimAt`. -/
theorem simAt_atomMem {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h)
    {w : Bits} {x : Mx.Addr} {V : List (BitVec 8) → BitVec 64} {ρf : List (BitVec 8) → Mx.Regs}
    (hxv : ∀ v ∈ x.vregs, v ∈ i.vregs)
    (hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr i))
    (hne : (ectxOf E a.unit (fidx E a) a.fn).instr i ≠ [])
    (hst : AtomStep E.P E.FL a m i w x V ρf)
    {Post : List (BitVec 8) → MachineData → MachineData → Prop}
    (hw : ∀ (Q : MachineData → Prop) (A : BitVec 64) (bs : List (BitVec 8)), bs.length = w.bytes →
      Spans E.I.base (E.addr (E.pl.body a.unit (fidx E a) l k)) (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i)) →
      AddrVal (ectxOf E a.unit (fidx E a) a.fn) E.I.base s.data x A →
      readBytes (byte s.data.dmem) A.toNat (kw w).bytes = some bs →
      (∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ E.I.base.ReadOnlyAt y) →
      NatAv (SpanAvoid E.X.volRanges) A.toNat (kw w).bytes →
      (∀ e, (∃ m1, RegsKeep s.data m1 scratchRegs ∧ m1.df = s.data.df ∧
        m1.dmem = Mem.storeInt s.data.dmem A (kw w).bytes (((V bs).truncate (kw w).bits).toInt) ∧
        Post bs m1 e) → Q e) →
      SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q (E.addr (E.pl.body a.unit (fidx E a) l k))
        (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i)) s.data)
    (hfin : ∀ bs m1 e m', bs.length = w.bytes → Post bs m1 e → Inv E m1 a stk ctl h m' →
      Match E (.run ⟨e, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ ctl h)
        (.run { a with regs := ρf bs } is term stk m')) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  rcases hst (Mx.accReserved E.FL a stk) with hwr | ⟨p, bs, m', hp, hRl, hrl, hsb, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong (exec_ord_wrong hwr)) (Star.refl _), Or.inl trivial⟩
  have hsb' := hsb
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hsb'
  rw [bytesOf_length] at hRro hmap
  have hlen : bs.length = w.bytes := (mapM_range_some _ _ hrl).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : i ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hA := addrVal_of_body hP hbody hin (fun v hv => vregs_of_block hb hib (hxv v hv)) hp
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hrd : readBytes (byte s.data.dmem) (BitVec.ofNat 64 p).toNat (kw w).bytes = some bs := by
    rw [hpA, kw_bytes]; exact readBytes_agree hmem hRl hrl
  have hv : i.isVol = false := isVol_of_exec hex
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons_of _ hv, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hS := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hne' : ∃ c i', (sized ((ectxOf E a.unit (fidx E a) a.fn).instr i))[0]? = some c ∧
      c.directive = .instr i' := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨i', hi'⟩ := hall d (by rw [hds]; exact List.mem_cons_self ..)
    exact ⟨⟨d, dirSize d⟩, i', by rw [hds]; rfl, hi'⟩
  rcases exec_ord E.P E.FL a stk m i with hwr | heq
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hwr) (Star.refl _), Or.inl trivial⟩
  -- the source's ordinary step reads and writes no volatile byte
  rcases hst (Mx.ordReserved E.FL a stk) with hwo | ⟨p', bs', m'', hpo, -, -, hso, -⟩
  · rw [heq, hex] at hwo; cases hwo
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hpo)
  obtain ⟨hRo, -, -⟩ := storeBytes_ok hso
  rw [bytesOf_length] at hRo
  refine simAt_body_run hP hu hf rfl hb hdrop hbody.1 henv hv hne'
    (Q := fun e => ∃ m1, RegsKeep s.data m1 scratchRegs ∧ m1.df = s.data.df ∧
      m1.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes (((V bs).truncate (kw w).bits).toInt) ∧
      Post bs m1 e)
    (hw _ _ bs hlen hS hA hrd hW (by rw [hpA, kw_bytes]; exact natAv_ord fun i hi => (hRo i hi).1) fun _ h => h)
    fun e ⟨m1, hke, hdfe, hme, hpost⟩ => ⟨_, Plus.step (l := none) (Mx.Step.exec (by rw [heq]; exact hex))
      (Star.refl _), hfin bs m1 e _ hlen hpost (store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1)
        hend hke hdfe hme).2⟩

/-- The match after an atomic that writes `X` to `dst`, from the
invariant after its store. -/
theorem match_after_atomDst {E : ECtx} (hV : AlValid E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m' : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {m1 e : MachineData} {dst : Mx.VReg} {X : BitVec 64}
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hdst : dst ∈ a.fn.vregs)
    (hinv : Inv E m1 a stk ctl h m') (hpost : StoredHome (fctx E a) m1 e dst X) :
    Match E (.run ⟨e, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ ctl h)
      (.run { a with regs := a.regs.set dst X } is term stk m') :=
  match_after_dst (s := ⟨m1, s.pc⟩) hV hinv.heap hinv.df hinv.mem hb hdrop hterm
    ⟨hbody.1, hinv.rsp, hinv.homes, hinv.rest⟩ hinv.rest.frameOK.frameIn hdst ⟨m1, RegEffect.rfl', hpost⟩

/-- **`astore` at a body position.** -/
theorem simAt_astore {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {o : LeanCFrontend.Ast.MemOrder} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .astore w o x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (.astore w o x src :: is) term stk m) := by
  have hin := hbody.2.2.2.frameOK.frameIn
  have hib : Mx.Instr.astore w o x src ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.astore w o x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  refine simAt_atomMem hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR (w := w) (x := x)
    (V := fun _ => a.regs src) (ρf := fun _ => a.regs) (Post := fun _ m1 e => e = m1)
    (fun v hv => by simp [Mx.Instr.vregs, hv]) (allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h)) (by
        intro hn; simp only [SCtx.instr, List.append_eq_nil_iff, and_assoc] at hn; exact ldV_ne_nil _ _ _ hn.1)
    (atomStep_astore _ _ _ _ _ _ _ _) (fun Q A bs _ hS hA hrd hW hAv hQ => instr_astore hS hsafe hvs
      (homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))) hA hrd hW
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv)) hAv fun e h1 h2 h3 => hQ e ⟨e, h1, h2, h3, rfl⟩) ?_
  intro bs m1 e m' _ he hinv
  subst he
  exact hinv.toMatch hinv.heap hb hdrop hterm

/-- **`alock` at a body position.** -/
theorem simAt_alock {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {op : Mx.LockOp} {w : Bits} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .alock op w x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (.alock op w x src :: is) term stk m) := by
  have hin := hbody.2.2.2.frameOK.frameIn
  have hib : Mx.Instr.alock op w x src ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.alock op w x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  refine simAt_atomMem hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR (w := w) (x := x)
    (V := fun bs => (op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w (a.regs src))).setWidth 64)
    (ρf := fun _ => a.regs) (Post := fun _ m1 e => e = m1)
    (fun v hv => by simp [Mx.Instr.vregs, hv]) (allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h)) (by
        intro hn; simp only [SCtx.instr, List.append_eq_nil_iff, and_assoc] at hn; exact ldV_ne_nil _ _ _ hn.1)
    (atomStep_of fun _ => rfl) (fun Q A bs hl hS hA hrd hW hAv hQ => instr_alock hS hsafe hvs
      (homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))) hA hrd hW
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv)) hAv fun e h1 h2 h3 => hQ e ⟨e, h1, h2, by
        rw [h3, alock_val op w hl (a.regs src)], rfl⟩) ?_
  intro bs m1 e m' _ he hinv
  subst he
  exact hinv.toMatch hinv.heap hb hdrop hterm

/-- **`axchg` at a body position.** -/
theorem simAt_axchg {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {dst : Mx.VReg} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .axchg w dst x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (.axchg w dst x src :: is) term stk m) := by
  have hin := hbody.2.2.2.frameOK.frameIn
  have hib : Mx.Instr.axchg w dst x src ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.axchg w dst x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  refine simAt_atomMem hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR (w := w) (x := x)
    (V := fun _ => a.regs src) (ρf := fun bs => a.regs.setW w dst (Mx.low w (Mx.ofBytes bs)))
    (Post := fun bs m1 e => StoredHome (fctx E a) m1 e dst (ldVal w bs))
    (fun v hv => by simp [Mx.Instr.vregs, hv]) (allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h)) (by
        intro hn; simp only [SCtx.instr, List.append_eq_nil_iff, and_assoc] at hn; exact ldV_ne_nil _ _ _ hn.1)
    (atomStep_of fun _ => rfl) (fun Q A bs hl hS hA hrd hW hAv hQ => instr_axchg hS hsafe hvs
      (homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))) hA hrd hW
      (homeWritable_of_body hP hbody hin (hvs dst (by simp [Mx.Instr.vregs])))
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv)) hAv fun e ⟨m1, h1, h2, h3, h4⟩ => hQ e ⟨m1, h1, h2, h3, h4⟩) ?_
  intro bs m1 e m' hlen hpost hinv
  have := match_after_atomDst hP.valid hb hdrop hterm hbody (hvs dst (by simp [Mx.Instr.vregs])) hinv hpost
  rwa [ldVal_eq w bs hlen, ← low_ofBytes hlen] at this

/-- **`axadd` at a body position.** -/
theorem simAt_axadd {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {sub : Bool} {w : Bits} {dst : Mx.VReg} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .axadd sub w dst x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (.axadd sub w dst x src :: is) term stk m) := by
  have hin := hbody.2.2.2.frameOK.frameIn
  have hib : Mx.Instr.axadd sub w dst x src ∈ b.body :=
    List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.axadd sub w dst x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hbody.2.2.2.frameOK)
  refine simAt_atomMem hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR (w := w) (x := x)
    (V := fun bs => (if sub then Mx.low w (Mx.ofBytes bs) - Mx.low w (a.regs src)
      else Mx.low w (Mx.ofBytes bs) + Mx.low w (a.regs src)).setWidth 64)
    (ρf := fun bs => a.regs.setW w dst (Mx.low w (Mx.ofBytes bs)))
    (Post := fun bs m1 e => StoredHome (fctx E a) m1 e dst (ldVal w bs))
    (fun v hv => by simp [Mx.Instr.vregs, hv]) (allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h)) (by
        intro hn; simp only [SCtx.instr, List.append_eq_nil_iff, and_assoc] at hn; exact ldV_ne_nil _ _ _ hn.1)
    (atomStep_of fun _ => rfl) (fun Q A bs hl hS hA hrd hW hAv hQ => instr_axadd hS hsafe hvs
      (homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))) hA hrd hW
      (homeWritable_of_body hP hbody hin (hvs dst (by simp [Mx.Instr.vregs])))
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv)) hAv fun e ⟨m1, h1, h2, h3, h4⟩ => hQ e ⟨m1, h1, h2, by
        rw [h3, axadd_val sub w hl (a.regs src)], h4⟩) ?_
  intro bs m1 e m' hlen hpost hinv
  have := match_after_atomDst hP.valid hb hdrop hterm hbody (hvs dst (by simp [Mx.Instr.vregs])) hinv hpost
  rwa [ldVal_eq w bs hlen, ← low_ofBytes hlen] at this

/-- **`afence` at a body position**: its code, one `mfence`, moves the
`pc` and changes no `MachineData`. -/
theorem simAt_afence {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .afence :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) :
    SimAt E (.run s ctl h) (.run a (.afence :: is) term stk m) := by
  obtain ⟨un, hu, hmf⟩ := hbody.2.2.2.frameOK.1
  have hf := fidx_spec hu hmf
  have hall : AllI ((ectxOf E a.unit (fidx E a) a.fn).instr .afence) :=
    allI_instr _ _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons_of _ rfl, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hS := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  refine simAt_body_run hP hu hf rfl hb hdrop hbody.1 henv rfl ⟨_, _, rfl, rfl⟩ (Q := fun e => e = s.data)
    (instr_afence hS rfl) fun e he => ?_
  subst he
  exact ⟨_, Plus.step (l := none) (Mx.Step.exec rfl) (Star.refl _),
    (Inv.of_body hhp hdf hmem hbody).toMatch hhp hb hdrop hterm⟩

/-- **Every instruction other than a call at a body position.** -/
theorem simAt_instr_bodyM {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hc : ∀ f args ret, i ≠ .call f args ret) (hci : ∀ g args ret, i ≠ .callInd g args ret)
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  have henv := hbody.2.2.2.envForeign
  cases i with
  | store w x o => exact simAt_store hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | vstore w x o => exact simAt_vstore hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | vload w d x => exact simAt_vload hP hhp hdf hmem hb hdrop hterm hbody henv
  | lea dst x => exact simAt_leaM hP hhp hdf hmem hb hdrop hterm hbody henv
  | div => exact simAt_div hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv
  | call f args ret => exact absurd rfl (hc f args ret)
  | callInd g args ret => exact absurd rfl (hci g args ret)
  | fbin | fneg | fcvt | itof | ftoi | fsetcc | ftest =>
    exact simAt_flt hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv trivial
  | dynAlloc | alloca | release =>
    obtain ⟨⟨un, hu, hfm⟩, -⟩ := hbody.2.2.2.frameOK
    have hi : _ ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
    exact absurd (hP.noDyn _ _ hu _ hfm _ (block_mem hb) _ hi) (by simp [Mx.Instr.isDyn])
  | astore => exact simAt_astore hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | axchg => exact simAt_axchg hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | axadd => exact simAt_axadd hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | alock => exact simAt_alock hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | afence => exact simAt_afence hP hhp hdf hmem hb hdrop hterm hbody henv
  | _ => exact simAt_straightM hP hhp hdf hmem hb hdrop hterm hbody henv trivial

end VerifiedCC.Proof.Emit
