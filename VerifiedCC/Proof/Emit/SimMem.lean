/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimTerm
import VerifiedCC.Proof.Emit.SimFlt
import VerifiedCC.Proof.Emit.ArgWindow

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
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hh hr =>
    refine .pending hok hcs hra hsp hco
      (actHomes_congrR hV hok (fun y hy => hM y (by simp [Mx.stkReserved, hy])) (fun _ _ => rfl) hh) ?_
    exact Rest.congrR hV hN hr (fun y hy => hM y (by
      simp only [Mx.stkReserved, Bool.or_eq_true] at hy ⊢
      rcases hy with hy | hy <;> simp [hy]))
      (callerView_congr (fun y hy => hM y (by simp [Mx.stkReserved, hy.reserved hok])) (fun _ _ _ => rfl))
end

theorem sp_aligned {E : ECtx} {c : Mx.Act} (hok : FrameOK E c) : Bridge.Flat.frameBase c.sp = c.sp := by
  have hin := hok.frameIn
  have hc16 : c.base % 16 = 0 := hok.2.2.1
  have hcsz : c.frame.size % 16 = 0 := by rw [hok.2.1, frameOf_size]; exact size_mod16 _ _
  unfold Bridge.Flat.frameBase Mx.Act.sp; have := hin.2.1; omega

theorem reserved_frame {E : ECtx} {c : Mx.Act} (hok : FrameOK E c) {y : Nat} (hy : c.reserved y = true) :
    E.I.base.stackLo ≤ y ∧ c.sp ≤ y ∧ y < c.base ∧ c.base ≤ E.I.base.top := by
  have hin := hok.frameIn
  unfold Mx.Act.reserved at hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
  exact ⟨by have := hin.1; omega, hy.1.1, hy.1.2, hin.2.2.1⟩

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
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hh hr =>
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
    exact Pend.win_ge hp a.base hok.2.2.1 (hout ▸ hbo) s hs

/-- The pending calls' argument windows lie at or above any 16-byte
aligned address at or below the bound of the boundary's calls. -/
theorem Pend.win_ge {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    (h : Pend E M stk ctl) (B : Nat) (hB16 : B % 16 = 0) (hB : B ≤ Open.bound E.I ctl) (s : Nat)
    (hs : s ∈ Mx.pendSps stk) : B ≤ Bridge.Flat.frameBase s := by
  cases h with
  | nil => simp [Mx.pendSps] at hs
  | @pending c _ _ _ _ _ _ _ sv ra' dest hok hcs hra hsp hco hh hr =>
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
  | @pending c _ _ _ stk' _ _ _ sv ra' dest hok hcs hra hsp hco hh hr =>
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
    refine .pending hok hcs hra hsp hco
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

/-! ## `store` -/

/-- **No read-only byte of the image is writable in `Mx`**
(`Mx.writable`: the stack, the units' objects that are not read-only,
the environment's live allocations outside the units' symbols), for live
allocations holding none (`HeapRO`), so a store the source permits does
not fault. From the link (`storeWritable_of`: the loader keeps the stack
out of the read-only data, the link our modifiable objects,
`link_writable_not_readOnly`: out of the `.rodata` hull by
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
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hw) (Star.refl _), Or.inl trivial⟩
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
  rw [hdrop, List.flatMap_cons, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hS := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hne : (ectxOf E a.unit (fidx E a) a.fn).instr (.store w x o) ≠ [] := by
    simp only [SCtx.instr]
    exact List.append_ne_nil_of_right_ne_nil _ (by cases w <;> simp [storeAt])
  have hne' : ∃ c i', (sized ((ectxOf E a.unit (fidx E a) a.fn).instr (.store w x o)))[0]? = some c ∧
      c.directive = .instr i' := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨i', hi'⟩ := hall d (by rw [hds]; exact List.mem_cons_self ..)
    exact ⟨⟨d, dirSize d⟩, i', by rw [hds]; rfl, hi'⟩
  refine simAt_body_run hP hu hf rfl hb hdrop hbody.1 henv hne'
    (Q := fun e => RegsKeep s.data e scratchRegs ∧ e.df = s.data.df ∧
      e.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes ((v.truncate (kw w).bits).toInt))
    (instr_store hS hsafe hvs hov hA (by rw [hpA, kw_bytes]; exact hold) hW fun e h1 h2 h3 => ⟨h1, h2, h3⟩)
    fun e ⟨hke, hdfe, hme⟩ => ⟨_, Plus.step (l := none) (Mx.Step.exec hex) (Star.refl _), ?_⟩
  -- the bytes after the store
  have hbyte : ∀ y, byte e.dmem y =
      if p ≤ y ∧ y < p + w.bytes then (Mx.bytesOf w v)[y - p]? else byte s.data.dmem y := by
    intro y
    rw [hme, byte_storeInt _ _ _ _ (by rw [kw_bytes]; exact hend), kw_bytes]
    split
    · next hy => rw [← storeInt_bytes w v (by omega), kw_bytes]
    · rfl
  have hkeep : ∀ y, (a.reserved y || Mx.stkReserved stk y) = true →
      Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = false → byte e.dmem y = byte s.data.dmem y := by
    intro y hy hw
    rw [hbyte y]
    split
    · next hh =>
      have := (hRro (y - p) (by omega)).1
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
      have := (hRro (y - p) (by omega)).1
      rw [show p + (y - p) = y by omega, hhp.acc_of_reserved hy] at this; cases this
    · rfl
  have hrsp : e.regs.get64 .rsp = s.data.regs.get64 .rsp := hke .rsp (by simp [scratchRegs])
  have hv : Inv E e a stk ctl h
      (fun j => if p ≤ j ∧ j < p + (Mx.bytesOf w v).length then (Mx.bytesOf w v)[j - p]? else m j) := by
    refine ⟨by rw [hdfe]; exact hdf, ⟨fun y hy => ?_, stackMapped_write hmem.mapped⟩, by rw [hrsp]; exact hbody.2.1,
      actHomes_congrR hP.valid hok hkeepA
        (fun r hr => hke r (not_mem_scratchRegs_of_allocatable hr)) hbody.2.2.1, ?_, hhp⟩
    · rw [hbyte y, bytesOf_length]
      split
      · rfl
      · exact hmem y hy
    · exact hbody.2.2.2.congrW hP.valid hN (fun y hy _ hw => hkeep y hy hw)
        (callerView_congr (fun y hy => hkeepA y (hy.reserved hok))
        fun r hr _ => hke r (not_mem_scratchRegs_of_allocatable hr))
  exact hv.toMatch hhp hb hdrop hterm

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
  cases hr : Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m (opndOf i).1 (opndOf i).2 with
  | wrong =>
    exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong (exec_straight_wrong hi hr)) (Star.refl _),
      Or.inl trivial⟩
  | stuck => exact absurd hr (readOp_ne_stuck _ _ _ _ _ _)
  | ok v =>
    exact simAt_straight hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv hi hr
      (opVal_of_read hP hbody hmem _ (fun v hv => vregs_of_block hb hib (by
        cases i <;> first | exact absurd hi id | simp_all [opndOf, Mx.Instr.vregs, Mx.Opnd.vregs])) hr)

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
  | lea dst x => exact simAt_leaM hP hhp hdf hmem hb hdrop hterm hbody henv
  | div => exact simAt_div hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv
  | call f args ret => exact absurd rfl (hc f args ret)
  | callInd g args ret => exact absurd rfl (hci g args ret)
  | fbin | fneg | fcvt | itof | ftoi | fsetcc | ftest =>
    exact simAt_flt hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv trivial
  | _ => exact simAt_straightM hP hhp hdf hmem hb hdrop hterm hbody henv trivial

end VerifiedCC.Proof.Emit
