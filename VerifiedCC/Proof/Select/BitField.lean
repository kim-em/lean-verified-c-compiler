/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Tiler

/-!
# Selection of the bit-field accesses

BF-2 (docs/design/BITFIELDS.md, section 3). Where the flat semantics
runs a bit-field load or store (`Cfg.FAct.instr`'s `bfload`, `bfstore`),
its code (`Rules.bfLoadCode`, `bfStoreCode`) runs to the same memory,
with the registers holding the new temporaries:

* `bfGather_run`: the bytes that hold the field, read one at a time and
  combined in a register, give their little-endian value (each byte is
  a part of the flat read; the field's bytes do not wrap, so each byte's
  address modulo `2 ^ 64` is its address);
* `bfExtract_u`, `bfExtract_s`: the three shifts give the field's value
  (`C.bfValue`), zero- or sign-extended to 64 bits;
* `bfStore_bytes`: clearing the field's bits and adding the value's low
  `width` bits at the field's position gives the flat store's bytes
  (`C.bfMerge`), modulo `2 ^ (8 * n)`;
* `bfScatter_run`: the bytes stored one at a time, from the merged word
  in a register, are the flat store of them;
* `bfload_flat`, `bfstore_flat` (which runs every read before the first
  write), and `selInstr_flat`, which every
  straight-line instruction's code meets.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Rules

/-! ### Arithmetic -/

theorem shiftMask_ofNat {c : Nat} (h : c < 64) : shiftMask .b64 (BitVec.ofNat 64 c) = c := by
  simp only [shiftMask, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem natOfBytes_drop (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length) :
    C.natOfBytes (bs.drop j) = bs[j].toNat + 256 * C.natOfBytes (bs.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]; rfl

/-- The unsigned field: the bits from `sh` of the `sh + width` low bits
of `u`, shifted down, up to bit 63 and down again. -/
theorem bfExtract_u (u : BitVec 64) (sh width : Nat) (hw : sh + width ≤ 64) :
    ((u >>> sh) <<< (64 - width)) >>> (64 - width) = BitVec.ofNat 64 (u.toNat / 2 ^ sh % 2 ^ width) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hk : 2 ^ 64 = 2 ^ width * 2 ^ (64 - width) := by rw [← Nat.pow_add]; congr 1; omega
  rw [hk, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have : u.toNat / 2 ^ sh % 2 ^ width < 2 ^ width * 2 ^ (64 - width) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [Nat.mod_eq_of_lt this]

/-- Shifting up to the top and arithmetically back down sign-extends
the low `width` bits. -/
theorem sar_shl_eq_signExtend (x : BitVec 64) (width : Nat) (h0 : 0 < width) (hw : width ≤ 64) :
    (x <<< (64 - width)).sshiftRight (64 - width) = (x.setWidth width).signExtend 64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend]
  by_cases h1 : 64 - width + i < 64
  · rw [dite_eq_left_of_eq_true (eq_true h1), BitVec.getElem_shiftLeft, dite_eq_left_of_eq_true (eq_true (by omega)),
      BitVec.getElem_setWidth]
    simp only [show ¬ (64 - width + i < 64 - width) by omega, decide_false, Bool.not_false, Bool.true_and]
    congr 1; omega
  · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false (by omega)), BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp only [show (64 - 1 < 64) = True by simp, show ¬ (64 - 1 < 64 - width) by omega, decide_true,
      decide_false, Bool.not_false, Bool.true_and, show width - 1 < width by omega]
    congr 1; omega

/-- The low `n` bits of a 64-bit `ofInt`. -/
theorem setWidth_ofInt64 {n : Nat} (h : n ≤ 64) (z : Int) : (BitVec.ofInt 64 z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hk : (0 : Int) < ((2 ^ n : Nat) : Int) := by have := Nat.two_pow_pos n; omega
  have hm : (0 : Int) < ((2 ^ 64 : Nat) : Int) := by have := Nat.two_pow_pos 64; omega
  have h1 : 0 ≤ z % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  rw [← Int.emod_emod_of_dvd z hd, Int.toNat_emod h1 (by omega), Int.toNat_natCast]

/-- The signed field: as `bfExtract_u`, then sign-extended from `width`
bits. -/
theorem bfExtract_s (u : BitVec 64) (sh width : Nat) (h0 : 0 < width) (hw : sh + width ≤ 64) :
    ((u >>> sh) <<< (64 - width)).sshiftRight (64 - width) =
      BitVec.ofInt 64 (BitVec.ofNat width (u.toNat / 2 ^ sh % 2 ^ width)).toInt := by
  rw [sar_shl_eq_signExtend _ _ h0 (by omega)]
  have : (u >>> sh).setWidth width = BitVec.ofNat width (u.toNat / 2 ^ sh % 2 ^ width) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_mod]
  rw [this, ← BitVec.toInt_signExtend_of_le (v := 64) (by omega), BitVec.ofInt_toInt]

/-! ### Frames -/

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

theorem Frame.widen {k k' K0 K1 : Nat} {ρ ρ' : Regs} (h : Frame k k' ρ ρ') (h0 : K0 ≤ k) (h1 : k' ≤ K1) :
    Frame K0 K1 ρ ρ' :=
  fun r hr => h r fun j hj hj' => hr j (by omega) (by omega)

theorem Frame.comp {K0 K1 : Nat} {ρ ρ₁ ρ₂ : Regs} (h₁ : Frame K0 K1 ρ ρ₁) (h₂ : Frame K0 K1 ρ₁ ρ₂) :
    Frame K0 K1 ρ ρ₂ :=
  fun r hr => (h₂ r hr).trans (h₁ r hr)

/-! ### Reading the bytes -/

theorem byte_setW (b : BitVec 8) :
    (low .b8 (Mx.ofBytes [b])).setWidth 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Mx.ofBytes, Flat.ofBytes, C.natOfBytes, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bits.n]
  have := b.isLt
  omega

/-- **The bytes read one at a time** (`Rules.bfGather`): from the value
of the bytes from `j` in `tmpReg k`, the value of all of them, each
byte a part of the flat read. -/
theorem bfGather_run {a : Act} {m : FMem} {ad : Addr} {base n : Nat} {bs : List (BitVec 8)}
    {K0 K1 : Nat} {ρ₀ : Regs}
    (hA : ∀ ρ'', Frame K0 K1 ρ₀ ρ'' → addrOf FL { a with regs := ρ'' } ad = some base)
    (hL : Cfg.loadBytes R m base n = some bs) (hn : n ≤ 8) (hb : base + n ≤ 2 ^ 64) :
    ∀ (j k : Nat) (ρ : Regs), j ≤ n → K0 ≤ k → k + 3 * j < K1 → Frame K0 K1 ρ₀ ρ →
      ρ (tmpReg k) = BitVec.ofNat 64 (C.natOfBytes (bs.drop j)) →
      ∃ ρ', execs P FL R { a with regs := ρ } m (bfGather ad j k) = .ok (ρ', m) ∧
        Frame (k + 1) (k + 3 * j + 1) ρ ρ' ∧ ρ' (tmpReg (k + 3 * j)) = BitVec.ofNat 64 (C.natOfBytes bs) := by
  have hl := loadBytes_length hL
  intro j
  induction j with
  | zero =>
    intro k ρ _ _ _ _ hk
    exact ⟨ρ, rfl, .refl _ _ _, by simpa using hk⟩
  | succ j ih =>
    intro k ρ hj hK0 hK1 hF hk
    have hjl : j < bs.length := by omega
    have hB : Cfg.loadBytes R m (base + j) 1 = some [bs[j]] := by
      have := loadBytes_part hL (i := j) (j := 1) (by omega)
      rwa [List.take_one, List.head?_drop, List.getElem?_eq_getElem hjl, Option.toList_some] at this
    let acc := ρ (tmpReg k)
    let ρ₁ := ρ.set (tmpReg (k + 1)) (BitVec.ofNat 64 bs[j].toNat)
    let ρ₂ := ρ₁.set (tmpReg (k + 2)) (acc <<< 8)
    let ρ₃ := ρ₂.set (tmpReg (k + 3)) ((acc <<< 8) + BitVec.ofNat 64 bs[j].toNat)
    have F₁ : Frame K0 K1 ρ₀ ρ₁ := hF.set_in (by omega) (by omega) _
    have F₂ : Frame K0 K1 ρ₀ ρ₂ := F₁.set_in (by omega) (by omega) _
    have F₃ : Frame K0 K1 ρ₀ ρ₃ := F₂.set_in (by omega) (by omega) _
    have e1 : exec P FL R { a with regs := ρ } m
        (.mov .b8 (tmpReg (k + 1)) (.mem { ad with disp := ad.disp + (j : Int) })) = .ok (ρ₁, m) := by
      have hAj := addrOf_disp_add FL _ ad j (by omega) (hA ρ hF) (by simp only [Int.toNat_natCast]; omega)
      simp only [Int.toNat_natCast] at hAj
      simp only [exec, readOp, Res.ok_bind, hAj, Res.ofOption_some, loadBytes_ok hB, Res.pure_eq,
        show Bits.b8.bytes = 1 from rfl, Regs.setW, byte_setW]
      rfl
    have e2 : exec P FL R { a with regs := ρ₁ } m (.shift .shl .b64 (tmpReg (k + 2)) (tmpReg k) (.imm 8)) =
        .ok (ρ₂, m) := by
      have : ρ₁ (tmpReg k) = acc := set_tmp_other _ _ (by omega)
      simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, this, ShiftOp.eval]
      rfl
    have e3 : exec P FL R { a with regs := ρ₂ } m
        (.alu .add .b64 (tmpReg (k + 3)) (tmpReg (k + 2)) (.reg (tmpReg (k + 1)))) = .ok (ρ₃, m) := by
      have h2 : ρ₂ (tmpReg (k + 2)) = acc <<< 8 := set_tmp_same _ _ _
      have h1 : ρ₂ (tmpReg (k + 1)) = BitVec.ofNat 64 bs[j].toNat := by
        simp (disch := omega) only [ρ₂, ρ₁, set_tmp_same, set_tmp_other]
      simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, h1, h2, Alu.eval]
      rfl
    have hv : ρ₃ (tmpReg (k + 3)) = BitVec.ofNat 64 (C.natOfBytes (bs.drop j)) := by
      simp only [ρ₃, set_tmp_same]
      rw [natOfBytes_drop bs j hjl]
      have hlt := natOfBytes_lt (bs.drop (j + 1))
      simp only [List.length_drop] at hlt
      have hlt' : C.natOfBytes (List.drop (j + 1) bs) < 2 ^ 56 :=
        Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
      have hbj := bs[j].isLt
      apply BitVec.eq_of_toNat_eq
      simp only [acc, hk, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    obtain ⟨ρ', he, hF', hv'⟩ := ih (k + 3) ρ₃ (by omega) (by omega) (by omega) F₃ hv
    refine ⟨ρ', ?_, ?_, by rw [← hv']; congr 2; omega⟩
    · simp only [bfGather, List.cons_append, List.nil_append]
      rw [execs_cons_ok e1, execs_cons_ok e2, execs_cons_ok e3]; exact he
    · have G : Frame (k + 1) (k + 3 * (j + 1) + 1) ρ ρ₃ :=
        (((Frame.refl _ _ ρ).set_in (by omega) (by omega) _).set_in (by omega) (by omega) _).set_in
          (by omega) (by omega) _
      exact G.comp (hF'.widen (by omega) (by omega))

/-! ### Storing the bytes -/

theorem bytesOf_succ (V : BitVec 64) (n : Nat) :
    Flat.bytesOf V (n + 1) = Flat.bytesOf V n ++ [V.extractLsb' (8 * n) 8] := by
  simp [Flat.bytesOf, List.range_succ]

theorem bytesOf_b8_shift (V : BitVec 64) (n : Nat) :
    Mx.bytesOf .b8 (V >>> (8 * n)) = [V.extractLsb' (8 * n) 8] := by
  simp only [Mx.bytesOf, show Bits.b8.bytes = 1 from rfl, List.range_one, List.map_cons, List.map_nil,
    Nat.mul_zero, List.cons.injEq, and_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_zero,
    Nat.div_one]

theorem length_bytesOf {w : Nat} (V : BitVec w) (n : Nat) : (Flat.bytesOf V n).length = n := by
  simp [Flat.bytesOf]

/-- **The bytes stored one at a time** (`Rules.bfScatter`): byte `i` of
`src`'s value shifted down and stored at `base + i`, which is the flat
store of the `n` bytes. -/
theorem bfScatter_run {a : Act} {ad : Addr} {base : Nat} {K0 K1 : Nat} {ρ₀ : Regs}
    (hA : ∀ ρ'', Frame K0 K1 ρ₀ ρ'' → addrOf FL { a with regs := ρ'' } ad = some base)
    (src : VReg) (V : BitVec 64) (k : Nat) :
    ∀ (n : Nat) (m m' : FMem) (ρ : Regs), n ≤ 8 → base + n ≤ 2 ^ 64 → K0 ≤ k → k + n ≤ K1 → Frame K0 K1 ρ₀ ρ →
      ρ src = V → (∀ j, k ≤ j → j < k + n → src ≠ tmpReg j) →
      Cfg.storeBytes R (fun x => !writable P FL a.heap x) m base (Flat.bytesOf V n) = some m' →
      ∃ ρ', execs P FL R { a with regs := ρ } m (bfScatter ad src k n) = .ok (ρ', m') ∧ Frame k (k + n) ρ ρ' := by
  intro n
  induction n with
  | zero =>
    intro m m' ρ _ _ _ _ _ _ _ hst
    simp only [Flat.bytesOf, List.range_zero, List.map_nil] at hst
    refine ⟨ρ, ?_, .refl _ _ _⟩
    have : m' = m := by
      unfold Cfg.storeBytes at hst
      simp [Flat.touches, Flat.writeBytes] at hst
      rw [← hst]; funext j
      rw [ite_eq_right (by omega)]
    subst this; rfl
  | succ n ih =>
    intro m m' ρ hn8 hb hK0 hK1 hF hsrc hne hst
    rw [bytesOf_succ] at hst
    obtain ⟨m₁, hs₁, hs₂⟩ := storeBytes_append hst
    rw [length_bytesOf] at hs₂
    obtain ⟨ρ', he, hF'⟩ := ih m m₁ ρ (by omega) (by omega) hK0 (by omega) hF hsrc (fun j h1 h2 => hne j h1 (by omega)) hs₁
    have hF₀ : Frame K0 K1 ρ₀ ρ' := hF.comp (hF'.widen hK0 (by omega))
    have hsrc' : ρ' src = V := by
      rw [hF' src (fun j h1 h2 => hne j h1 (by omega))]; exact hsrc
    let ρ'' := ρ'.set (tmpReg (k + n)) (V >>> (8 * n))
    have F'' : Frame K0 K1 ρ₀ ρ'' := hF₀.set_in (by omega) (by omega) _
    have e1 : exec P FL R { a with regs := ρ' } m₁
        (.shift .shr .b64 (tmpReg (k + n)) src (.imm (BitVec.ofNat 64 (8 * n)))) = .ok (ρ'', m₁) := by
      have hc : 8 * n < 64 := by omega
      simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hsrc', ShiftOp.eval, shiftMask_ofNat hc]
      rfl
    have e2 : exec P FL R { a with regs := ρ'' } m₁
        (.store .b8 { ad with disp := ad.disp + (n : Int) } (.reg (tmpReg (k + n)))) = .ok (ρ'', m') := by
      have hAj := addrOf_disp_add FL _ ad n (by omega) (hA ρ'' F'') (by simp only [Int.toNat_natCast]; omega)
      simp only [Int.toNat_natCast] at hAj
      have hv : ρ'' (tmpReg (k + n)) = V >>> (8 * n) := set_tmp_same _ _ _
      simp only [exec, readOp, Res.ok_bind, hAj, Res.ofOption_some, hv, bytesOf_b8_shift, storeBytes_ok hs₂,
        Res.pure_eq]
    refine ⟨ρ'', ?_, ?_⟩
    · simp only [bfScatter]
      rw [execs_append he, execs_cons_ok e1, execs_cons_ok e2]; rfl
    · exact (hF'.mono (by omega)).comp ((Frame.refl _ _ ρ').set_in (by omega) (by omega) _)

/-! ### The field's value -/

/-- The three shifts of `bfLoadCode` give the field's value
(`C.bfValue`) as a 64-bit integer. -/
theorem bfLoad_value (bf : LeanCFrontend.Ast.BitFieldLayout) (hs : BfSel bf) (bs : List (BitVec 8))
    (hl : bs.length = C.bfCoverLen bf) :
    ShiftOp.eval (if bf.signed then .sar else .shr)
        ((BitVec.ofNat 64 (C.natOfBytes bs) >>> C.bfShift bf) <<< (64 - bf.width)) (64 - bf.width) =
      BitVec.ofInt 64 (C.bfValue bf bs) := by
  obtain ⟨h0, h8⟩ := hs
  have hsw : C.bfShift bf + bf.width ≤ 64 := by
    simp only [C.bfCoverLen, C.bfShift] at h8 ⊢; omega
  have hlt : C.natOfBytes bs < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (natOfBytes_lt bs) (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : (BitVec.ofNat 64 (C.natOfBytes bs)).toNat = C.natOfBytes bs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold C.bfValue
  cases hsg : bf.signed
  · simp only [Bool.false_eq_true, ↓reduceIte, ShiftOp.eval]
    rw [bfExtract_u _ _ _ hsw, hu, BitVec.ofInt_natCast]
  · simp only [↓reduceIte, ShiftOp.eval]
    rw [bfExtract_s _ _ _ h0 hsw, hu]

/-- Writing a 64-bit value whose low bits are a flat value into a
temporary's register. -/
theorem RegsHold.setLow {env : FTemps} {ρ : Regs} (h : RegsHold (ofFTemps env) ρ) {t : Sty} (x : Temp t)
    (v : BitVec t.width) (V : BitVec 64) (hV : low (width t) V = toW v) :
    RegsHold (ofFTemps (env.set x v)) (ρ.set (tempReg x) V) := by
  have h' := h.setFlat x v
  intro t' y
  by_cases hy : tempReg y = tempReg x
  · have := h' t' y
    rw [hy, Regs.set_same]
    rw [hy] at this
    simp only [Regs.setW, Regs.set_same] at this
    rw [← this]
    have he := tempReg_inj hy
    simp only [Sigma.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rw [hV, low, setWidth_setWidth_64 (Bits.n_le _)]
  · rw [Regs.set_other _ _ hy]
    have := h' t' y
    rwa [Regs.setW_other _ _ _ hy] at this

/-! ### The loads -/

/-- **A bit-field load's code**, where the flat `bfload` runs: the
address's code, then `bfLoadCode`: the bytes that hold the field, each
a part of the flat read, combined, and the field's value extracted into
the destination's register, last. -/
theorem bfload_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {w : Bits} {s : Bool}
    (x : Temp (.int w s)) (p : Expr .ptr) (bf : LeanCFrontend.Ast.BitFieldLayout) (sz : Nat) (hs : BfSel bf)
    {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.bfload x p bf sz) = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va (.bfload x p bf sz) k).1 = .ok (ρ', m') ∧
      RegsHold (ofFTemps temps) ρ' := by
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨v, hv, hcap, bs, hbs, rfl, rfl⟩ := hi
  rw [selInstr_bfload]
  obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ := tileHole_ok (P := P) (R := R) (ET opt) (.addr p) (tilerOK opt _)
    (m := m) h ⟨v, hv⟩ k
  rw [tileHole_addr] at he₁ hf₁ hk₁ hh₁
  dsimp only at he₁ hf₁ hk₁ hh₁
  generalize hsa : selAddr (ET opt) p k = sa at he₁ hf₁ hk₁ hh₁ ⊢
  obtain ⟨ia, ad, k₁⟩ := sa
  dsimp only at he₁ hf₁ hk₁ hh₁ ⊢
  have hs' := hs
  obtain ⟨hw0, h8⟩ := hs'
  generalize hn : C.bfCoverLen bf = n at hcap hbs h8
  have hn1 : 1 ≤ n := by rw [← hn]; simp only [C.bfCoverLen]; omega
  have hl := loadBytes_length hbs
  let K := k₁ + bfLoadScratch n
  have hA : ∀ ρ'', Frame k₁ K ρ₁ ρ'' →
      addrOf FL { a with regs := ρ'' } { ad with disp := ad.disp + (C.bfCoverOff bf : Int) } =
        some (v.toNat + C.bfCoverOff bf) := fun ρ'' hf => by
    have := addrOf_disp_add FL _ ad (C.bfCoverOff bf) (by omega) (hh₁ K ρ'' (by omega) hf v hv)
      (by simp only [Int.toNat_natCast]; omega)
    simpa only [Int.toNat_natCast] using this
  -- The bytes, combined.
  let ρ₂ := ρ₁.set (tmpReg k₁) 0
  have F₂ : Frame k₁ K ρ₁ ρ₂ := (Frame.refl _ _ _).set_in (by omega) (by simp only [K, bfLoadScratch]; omega) _
  have e0 : exec P FL R { a with regs := ρ₁ } m (.mov .b64 (tmpReg k₁) (.imm 0)) = .ok (ρ₂, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, setW_b64]; rfl
  have h0 : ρ₂ (tmpReg k₁) = BitVec.ofNat 64 (C.natOfBytes (bs.drop n)) := by
    rw [List.drop_eq_nil_of_le (by omega)]; exact set_tmp_same _ _ _
  obtain ⟨ρ₃, he₃, hf₃, hv₃⟩ := bfGather_run (P := P) hA hbs (by omega) (by omega) n k₁ ρ₂ (by omega)
    (by omega) (by simp only [K, bfLoadScratch]; omega) F₂ h0
  have F₃ : Frame k₁ K ρ₁ ρ₃ := F₂.comp (hf₃.widen (by omega) (by simp only [K, bfLoadScratch]; omega))
  -- The three shifts.
  let g := k₁ + 3 * n
  let G := BitVec.ofNat 64 (C.natOfBytes bs)
  let ρ₄ := ρ₃.set (tmpReg (g + 1)) (G >>> C.bfShift bf)
  let ρ₅ := ρ₄.set (tmpReg (g + 2)) ((G >>> C.bfShift bf) <<< (64 - bf.width))
  have F₄ : Frame k₁ K ρ₁ ρ₄ := F₃.set_in (by omega) (by simp only [K, bfLoadScratch]; omega) _
  have hsh : C.bfShift bf < 64 := by simp only [C.bfShift]; omega
  have e1 : exec P FL R { a with regs := ρ₃ } m
      (.shift .shr .b64 (tmpReg (g + 1)) (tmpReg g) (.imm (BitVec.ofNat 64 (C.bfShift bf)))) = .ok (ρ₄, m) := by
    have hG : ρ₃ (tmpReg g) = G := hv₃
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hG, ShiftOp.eval, shiftMask_ofNat hsh]
    rfl
  have e2 : exec P FL R { a with regs := ρ₄ } m
      (.shift .shl .b64 (tmpReg (g + 2)) (tmpReg (g + 1)) (.imm (BitVec.ofNat 64 (64 - bf.width)))) =
        .ok (ρ₅, m) := by
    have : ρ₄ (tmpReg (g + 1)) = G >>> C.bfShift bf := set_tmp_same _ _ _
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, this, ShiftOp.eval,
      shiftMask_ofNat (c := 64 - bf.width) (by omega)]
    rfl
  have e3 : exec P FL R { a with regs := ρ₅ } m
      (.shift (if bf.signed then .sar else .shr) .b64 (tempReg x) (tmpReg (g + 2))
        (.imm (BitVec.ofNat 64 (64 - bf.width)))) =
        .ok (ρ₅.set (tempReg x) (ShiftOp.eval (if bf.signed then .sar else .shr)
          ((G >>> C.bfShift bf) <<< (64 - bf.width)) (64 - bf.width)), m) := by
    have : ρ₅ (tmpReg (g + 2)) = (G >>> C.bfShift bf) <<< (64 - bf.width) := set_tmp_same _ _ _
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, this,
      shiftMask_ofNat (c := 64 - bf.width) (by omega)]
    rfl
  rw [bfLoad_value bf hs bs (by omega)] at e3
  have F₅ : Frame k₁ K ρ₁ ρ₅ := F₄.set_in (by omega) (by simp only [K, bfLoadScratch]; omega) _
  refine ⟨ρ₅.set (tempReg x) (BitVec.ofInt 64 (C.bfValue bf bs)), ?_, ?_⟩
  · rw [execs_append he₁]
    simp only [bfLoadCode, bfReadCode, hn, List.cons_append]
    rw [execs_cons_ok e0, execs_append he₃]
    rw [execs_cons_ok e1, execs_cons_ok e2, execs_cons_ok e3]
    rfl
  · exact RegsHold.setLow ((hf₁.trans F₅ hk₁ (by omega)).regsHold h.regs) x _ _
      (setWidth_ofInt64 (Bits.n_le _) _)

/-! ### The merged bytes -/

theorem byte_mod (N : Nat) {i m : Nat} (h : i < m) : N % 2 ^ (8 * m) / 2 ^ (8 * i) % 256 = N / 2 ^ (8 * i) % 256 := by
  have e : 2 ^ (8 * m) = 2 ^ (8 * i) * 2 ^ (8 * (m - i)) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (by
    rw [show (256 : Nat) = 2 ^ 8 from rfl]; exact Nat.pow_dvd_pow 2 (by omega))

/-- Two values agreeing on their low `n` bytes have the same `n` bytes. -/
theorem bytesOf_of_mod {n : Nat} (V : BitVec 64) (B : BitVec (8 * n))
    (h : V.toNat % 2 ^ (8 * n) = B.toNat) : Flat.bytesOf V n = Flat.bytesOf B n := by
  simp only [Flat.bytesOf, List.map_inj_left, List.mem_range]
  intro i hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ← h, show 2 ^ 8 = 256 from rfl]
  rw [byte_mod _ hi]

/-- The 64-bit value a store's code computes (`bfStoreCode`: the
field's bits cleared, then the value's low `width` bits added at the
field's position) has the flat store's bytes (`C.bfMerge`). -/
theorem bfStore_bytes (bf : LeanCFrontend.Ast.BitFieldLayout) (hs : BfSel bf) (bs : List (BitVec 8))
    (hl : bs.length = C.bfCoverLen bf) (Y : BitVec 64) (x : Int) (hY : Y.setWidth bf.width = BitVec.ofInt bf.width x) :
    Flat.bytesOf (BitVec.ofNat 64 (C.natOfBytes bs) -
        (BitVec.ofNat 64 (C.natOfBytes bs) &&& BitVec.ofNat 64 ((2 ^ bf.width - 1) * 2 ^ C.bfShift bf)) +
        (Y <<< (64 - bf.width)) >>> (64 - bf.width - C.bfShift bf)) (C.bfCoverLen bf) =
      C.bfMerge bf bs x := by
  obtain ⟨h0, h8⟩ := hs
  have hsw : C.bfShift bf + bf.width ≤ 64 := by
    simp only [C.bfCoverLen, C.bfShift] at h8 ⊢; omega
  generalize hu : C.natOfBytes bs = u
  have hlt : u < 2 ^ 64 := by
    rw [← hu]; exact Nat.lt_of_lt_of_le (natOfBytes_lt bs) (Nat.pow_le_pow_right (by decide) (by omega))
  generalize hsh : C.bfShift bf = sh at hsw
  generalize hmask : (2 ^ bf.width - 1) * 2 ^ sh = mask
  have hmlt : mask < 2 ^ 64 := by
    rw [← hmask]
    have : (2 ^ bf.width - 1) * 2 ^ sh < 2 ^ bf.width * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos bf.width; omega) (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hand : u &&& mask ≤ u := Nat.and_le_left
  -- The value's bits at the field's position.
  have hYw : Y.toNat % 2 ^ bf.width = (BitVec.ofInt bf.width x).toNat := by
    rw [← hY, BitVec.toNat_setWidth]
  have hT5 : ((Y <<< (64 - bf.width)) >>> (64 - bf.width - sh)).toNat =
      (BitVec.ofInt bf.width x).toNat * 2 ^ sh := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hk : 2 ^ 64 = 2 ^ bf.width * 2 ^ (64 - bf.width) := by rw [← Nat.pow_add]; congr 1; omega
    have hk' : 2 ^ (64 - bf.width) = 2 ^ sh * 2 ^ (64 - bf.width - sh) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hk, Nat.mul_mod_mul_right, hYw, hk', ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hbits : (BitVec.ofInt bf.width x).toNat * 2 ^ sh < 2 ^ 64 := by
    have := (BitVec.ofInt bf.width x).isLt
    have : (BitVec.ofInt bf.width x).toNat * 2 ^ sh < 2 ^ bf.width * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  unfold C.bfMerge
  simp only [hu, hl, hsh, hmask]
  rw [show C.bytesOfInt (C.bfCoverLen bf) _ = Flat.bytesOf _ (C.bfCoverLen bf) from rfl]
  apply bytesOf_of_mod
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt hmlt, hT5]
  have hsub : (2 ^ 64 - (u &&& mask) + u) % 2 ^ 64 = u - (u &&& mask) := by
    rw [show 2 ^ 64 - (u &&& mask) + u = (u - (u &&& mask)) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  have hd : 2 ^ (8 * C.bfCoverLen bf) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hd]

/-- A value extended to 64 bits by its signedness (`movx`), whose low
`width` bits are those of the value as an integer (`ival`). -/
def extOf (s : Bool) {n : Nat} (y : BitVec n) : BitVec 64 := if s then y.signExtend 64 else y.zeroExtend 64

theorem extOf_setWidth (s : Bool) {n : Nat} (hn : n ≤ 64) (y : BitVec n) {width : Nat} (hw : width ≤ 64) :
    (extOf s y).setWidth width = BitVec.ofInt width (ival s y) := by
  cases s
  · simp only [extOf, Bool.false_eq_true, ↓reduceIte, ival, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) hn))]
  · simp only [extOf, ↓reduceIte, ival]
    rw [← BitVec.ofInt_toInt (x := y.signExtend 64), setWidth_ofInt64 hw, BitVec.toInt_signExtend_of_le hn]

/-! ### The stores -/

/-- **A bit-field store's code**, where the flat `bfstore` runs: the
address's and the value's code, then `bfStoreCode`: every byte that
holds the field read (as the flat store reads them), the new bytes
computed (`bfStore_bytes`), then stored one at a time after every read,
which is the flat store. No temporary changes. -/
theorem bfstore_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {w : Bits} {s : Bool}
    (p : Expr .ptr) (v : Expr (.int w s)) (bf : LeanCFrontend.Ast.BitFieldLayout) (sz : Nat) (ini : Bool)
    (hs : BfSel bf) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.bfstore p v bf sz ini) = some (temps, m'))
    (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va (.bfstore p v bf sz ini) k).1 = .ok (ρ', m') ∧
      RegsHold (ofFTemps temps) ρ' := by
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨vp, hvp, y, hy, hcap, bs, hbs, m₁, hst, rfl, rfl⟩ := hi
  rw [selInstr_bfstore]
  -- The address.
  obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ := tileHole_ok (P := P) (R := R) (ET opt) (.addr p) (tilerOK opt _)
    (m := m) h ⟨vp, hvp⟩ k
  rw [tileHole_addr] at he₁ hf₁ hk₁ hh₁
  dsimp only at he₁ hf₁ hk₁ hh₁
  generalize hsa : selAddr (ET opt) p k = sa at he₁ hf₁ hk₁ hh₁ ⊢
  obtain ⟨ia, ad, k₁⟩ := sa
  dsimp only at he₁ hf₁ hk₁ hh₁ ⊢
  -- The value.
  have h₁ : ActRel fa { a with regs := ρ₁ } := h.withRegs (hf₁.regsHold h.regs)
  obtain ⟨ρ₂, he₂, hval, hf₂, hr₂, hk₂⟩ :=
    tilerOK (P := P) (R := R) opt (sizeOf v) (.int w s) v (Nat.le_refl _) fa { a with regs := ρ₁ } m y k₁ h₁ hy
  generalize hsv : ET opt (.int w s) v k₁ = sv at he₂ hval hf₂ hr₂ hk₂ ⊢
  obtain ⟨iv, o, k₂⟩ := sv
  dsimp only at he₂ hval hf₂ hr₂ hk₂ ⊢
  have hs' := hs
  obtain ⟨hw0, h8⟩ := hs'
  generalize hn : C.bfCoverLen bf = n at hcap hbs h8
  have hn1 : 1 ≤ n := by rw [← hn]; simp only [C.bfCoverLen]; omega
  have hl := loadBytes_length hbs
  let K := k₂ + bfStoreScratch n
  have hA : ∀ ρ'', Frame k₂ K ρ₂ ρ'' →
      addrOf FL { a with regs := ρ'' } { ad with disp := ad.disp + (C.bfCoverOff bf : Int) } =
        some (vp.toNat + C.bfCoverOff bf) := fun ρ'' hf => by
    have := addrOf_disp_add FL _ ad (C.bfCoverOff bf) (by omega)
      (hh₁ K ρ'' (by omega) (hf₂.trans hf hk₂ (by omega)) vp hvp) (by simp only [Int.toNat_natCast]; omega)
    simpa only [Int.toNat_natCast] using this
  have hO : ∀ ρ'', Frame k₂ K ρ₂ ρ'' → low w (opVal ρ'' o) = y := fun ρ'' hf => by
    rw [hr₂.stable hf]; exact hval
  -- The bytes, combined.
  let ρ₃ := ρ₂.set (tmpReg k₂) 0
  have F₃ : Frame k₂ K ρ₂ ρ₃ := (Frame.refl _ _ _).set_in (by omega) (by simp only [K, bfStoreScratch]; omega) _
  have e0 : exec P FL R { a with regs := ρ₂ } m (.mov .b64 (tmpReg k₂) (.imm 0)) = .ok (ρ₃, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, setW_b64]; rfl
  have h0 : ρ₃ (tmpReg k₂) = BitVec.ofNat 64 (C.natOfBytes (bs.drop n)) := by
    rw [List.drop_eq_nil_of_le (by omega)]; exact set_tmp_same _ _ _
  obtain ⟨ρ₄, he₄, hf₄, hv₄⟩ := bfGather_run (P := P) hA hbs (by omega) (by omega) n k₂ ρ₃ (by omega)
    (by omega) (by simp only [K, bfStoreScratch]; omega) F₃ h0
  have F₄ : Frame k₂ K ρ₂ ρ₄ := F₃.comp (hf₄.widen (by omega) (by simp only [K, bfStoreScratch]; omega))
  -- The new value.
  let g := k₂ + 3 * n
  let G := BitVec.ofNat 64 (C.natOfBytes bs)
  let M : BitVec 64 := BitVec.ofNat 64 ((2 ^ bf.width - 1) * 2 ^ C.bfShift bf)
  let Y := extOf s y
  let ρ₅ := ρ₄.set (tmpReg (g + 1)) (G &&& M)
  let ρ₆ := ρ₅.set (tmpReg (g + 2)) (G - (G &&& M))
  let ρ₇ := ρ₆.set (tmpReg (g + 3)) Y
  let ρ₈ := ρ₇.set (tmpReg (g + 4)) (Y <<< (64 - bf.width))
  let ρ₉ := ρ₈.set (tmpReg (g + 5)) ((Y <<< (64 - bf.width)) >>> (64 - bf.width - C.bfShift bf))
  let N := G - (G &&& M) + (Y <<< (64 - bf.width)) >>> (64 - bf.width - C.bfShift bf)
  let ρ₁₀ := ρ₉.set (tmpReg (g + 6)) N
  have hK : g + 7 + n ≤ K := by simp only [g, K, bfStoreScratch]; omega
  have F₅ : Frame k₂ K ρ₂ ρ₅ := F₄.set_in (by omega) (by omega) _
  have F₆ : Frame k₂ K ρ₂ ρ₆ := F₅.set_in (by omega) (by omega) _
  have F₇ : Frame k₂ K ρ₂ ρ₇ := F₆.set_in (by omega) (by omega) _
  have F₈ : Frame k₂ K ρ₂ ρ₈ := F₇.set_in (by omega) (by omega) _
  have F₉ : Frame k₂ K ρ₂ ρ₉ := F₈.set_in (by omega) (by omega) _
  have F₁₀ : Frame k₂ K ρ₂ ρ₁₀ := F₉.set_in (by omega) (by omega) _
  have hG : ρ₄ (tmpReg g) = G := hv₄
  have e1 : exec P FL R { a with regs := ρ₄ } m (.alu .and .b64 (tmpReg (g + 1)) (tmpReg g) (.imm M)) =
      .ok (ρ₅, m) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, hG, Alu.eval]; rfl
  have e2 : exec P FL R { a with regs := ρ₅ } m
      (.alu .sub .b64 (tmpReg (g + 2)) (tmpReg g) (.reg (tmpReg (g + 1)))) = .ok (ρ₆, m) := by
    have a1 : ρ₅ (tmpReg (g + 1)) = G &&& M := set_tmp_same _ _ _
    have a0 : ρ₅ (tmpReg g) = G := by simp (disch := omega) only [ρ₅, set_tmp_other]; exact hG
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, a0, a1, Alu.eval]; rfl
  have e3 : exec P FL R { a with regs := ρ₆ } m (.movx (if s then .sign else .zero) w (tmpReg (g + 3)) o) =
      .ok (ρ₇, m) := by
    have hy6 : low w (opVal ρ₆ o) = y := hO ρ₆ F₆
    simp only [exec, readOp_noMem FL R _ m w hr₂, Res.ok_bind, Res.pure_eq, hy6]
    cases s <;> rfl
  have e4 : exec P FL R { a with regs := ρ₇ } m
      (.shift .shl .b64 (tmpReg (g + 4)) (tmpReg (g + 3)) (.imm (BitVec.ofNat 64 (64 - bf.width)))) =
        .ok (ρ₈, m) := by
    have a3 : ρ₇ (tmpReg (g + 3)) = Y := set_tmp_same _ _ _
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, a3, ShiftOp.eval,
      shiftMask_ofNat (c := 64 - bf.width) (by omega)]
    rfl
  have hsw : C.bfShift bf + bf.width ≤ 64 := by
    rw [← hn] at h8; simp only [C.bfCoverLen, C.bfShift] at h8 ⊢; omega
  have e5 : exec P FL R { a with regs := ρ₈ } m
      (.shift .shr .b64 (tmpReg (g + 5)) (tmpReg (g + 4))
        (.imm (BitVec.ofNat 64 (64 - bf.width - C.bfShift bf)))) = .ok (ρ₉, m) := by
    have a4 : ρ₈ (tmpReg (g + 4)) = Y <<< (64 - bf.width) := set_tmp_same _ _ _
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, a4, ShiftOp.eval,
      shiftMask_ofNat (c := 64 - bf.width - C.bfShift bf) (by omega)]
    rfl
  have e6 : exec P FL R { a with regs := ρ₉ } m
      (.alu .add .b64 (tmpReg (g + 6)) (tmpReg (g + 2)) (.reg (tmpReg (g + 5)))) = .ok (ρ₁₀, m) := by
    have a5 : ρ₉ (tmpReg (g + 5)) = (Y <<< (64 - bf.width)) >>> (64 - bf.width - C.bfShift bf) :=
      set_tmp_same _ _ _
    have a2 : ρ₉ (tmpReg (g + 2)) = G - (G &&& M) := by
      simp (disch := omega) only [ρ₉, ρ₈, ρ₇, ρ₆, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, low_b64, a2, a5, Alu.eval]; rfl
  -- The bytes stored.
  have hN : Flat.bytesOf N n = C.bfMerge bf bs (ival s y) := by
    rw [← hn]
    exact bfStore_bytes bf hs bs (by omega) Y _ (extOf_setWidth s (Bits.n_le w) y (by omega))
  rw [← hN] at hst
  obtain ⟨ρ', he', hf'⟩ := bfScatter_run (P := P) (R := R) hA (tmpReg (g + 6)) N (g + 7) n m m₁ ρ₁₀ h8
    (by omega) (by omega) hK F₁₀ (set_tmp_same _ _ _)
    (fun j h1 _ e => by have := tmpReg_inj e; omega) hst
  refine ⟨ρ', ?_, ?_⟩
  · rw [List.append_assoc, execs_append he₁, execs_append he₂]
    simp only [bfStoreCode, bfReadCode, hn, List.cons_append, List.append_assoc]
    rw [execs_cons_ok e0, execs_append he₄]
    rw [execs_cons_ok e1, execs_cons_ok e2, execs_cons_ok e3, execs_cons_ok e4, execs_cons_ok e5,
      execs_cons_ok e6]
    exact he'
  · exact (hf₁.trans (hf₂.trans (F₁₀.comp (hf'.widen (by omega) hK)) hk₂ (by omega)) hk₁ (by omega)).regsHold
      h.regs

/-! ### Every straight-line instruction -/

/-- Every instruction that `FAct.instr` runs (not a call, not a volatile
access): the flat result is the tile's, in the activation's function
(`va_start`'s code is given the function's variadic offsets; a
bit-field access's layout is one selection lowers, `Legal`). -/
theorem selInstr_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr)
    (hs : Legal i) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va i k).1 = .ok (ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  cases i with
  | call | vload | vstore => simp [Cfg.FAct.instr] at hi
  | vaStart p => exact vaStart_flat opt h p hi k
  | vaArg x p fn => exact vaArg_flat opt h x p fn hi k
  | vaEnd p =>
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨a.regs, rfl, h.regs⟩
  | vaCopy d s => exact vaCopy_flat opt h d s hi k
  | bfload x p bf sz => exact bfload_flat opt h x p bf sz hs hi k
  | bfstore p v bf sz ini => exact bfstore_flat opt h p v bf sz ini hs hi k
  | aload | astore | armw | afence | asfence => exact hs.elim
  | _ =>
    rw [selInstr_tile opt _ (fun _ _ _ _ h => by cases h) rfl rfl rfl rfl]
    exact tileInstr_flat opt h _ hs rfl rfl hi k

end VerifiedCC.Backend.X64.Select
