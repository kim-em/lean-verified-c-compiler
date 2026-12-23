/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.VaArgBack

/-!
# The memory bridge: `va_arg`

`va_arg` (`IR.InstrStep.vaArgReg` ... `vaArgSseOvf`) simulated by the
flat machine's arm (`Cfg.FAct.instr`, `Cfg.fvaArgStep`). The source's
step is taken at the placement `fixA ta S m` of the blocks `S` its
reading of the `va_list` reveals (`vaBlocks`): if there is none there,
the IR goes wrong (`Cfg.Step.vaArgPlacedUB`); otherwise the reading is
one at `m` (`MemInv.vaRead_back`), with the values the flat bytes
spell.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-! ### Flat bytes -/

/-- Writing back the bytes a flat memory holds changes nothing. -/
theorem writeBytes_self {f : FMem} {a : Nat} {ws : List (BitVec 8)} (h : readBytes f a ws.length = some ws) :
    writeBytes f a ws = some f := by
  obtain ⟨hl, hall⟩ := readBytes_spec h
  unfold writeBytes
  rw [if_pos (by simp only [List.all_eq_true, List.mem_range]; intro i hi; rw [hall i hi]; rfl)]
  congr 1; funext j
  split
  · rename_i hj
    have := hall (j - a) (by omega)
    rw [Nat.add_sub_cancel' hj.1] at this
    rw [this, List.getElem?_eq_getElem]
  · rfl

/-! ### Blocks that keep their kind, type and size -/

theorem writable_congr {blk blk' : Block} (hk : blk'.kind = blk.kind) (ht : blk'.ty = blk.ty)
    (hs : blk'.size = blk.size) {off n : Nat} : blk'.WritableBytes off n ↔ blk.WritableBytes off n := by
  unfold Block.WritableBytes Block.WritableAt Block.isWritable Block.ConstAt
  rw [hk, ht, hs]

/-- `NoVolHit` back along `Keeps`. -/
theorem noVolHit_keeps {m m' : Mem} (hk : Keeps m m') {b : BlockId} {off n : Nat}
    (h : NoVolHit m' b off n) : NoVolHit m b off n := by
  intro blk hb hv
  obtain ⟨blk', hb', hs, -, -, -, -, -⟩ := hk.kept b blk hb
  exact h blk' hb' ((volBits_congr (hk.ty b blk blk' hb hb') hs).2 hv)

/-- `NoVolHit` forward along `Keeps`. -/
theorem noVolHit_keeps' {m m' : Mem} (hk : Keeps m m') {b : BlockId} {off n : Nat}
    (h : NoVolHit m b off n) : NoVolHit m' b off n := by
  intro blk' hb' hv
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk'', hb'', hs, -, -, -, -, -⟩ := hk.kept b blk hb
    rw [hb'] at hb''; cases hb''
    exact h blk hb ((volBits_congr (hk.ty b blk blk' hb hb') hs).1 hv)

theorem noVolHit_fixA {S : List BlockId} {m : Mem} {b : BlockId} {off n : Nat}
    (h : NoVolHit (fixA ta S m) b off n) : NoVolHit m b off n := by
  intro blk hb hv
  obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk
  refine h (fixBlk ta S b blk) (by simp [hb]) ?_
  rw [e]; exact (volBits_congr (blk := blk) rfl rfl).2 hv

/-! ### What the reads give -/

namespace MemInv

variable {m : Mem}

/-- A pointer member's reading (`VaPtrField`) of bytes related to the
flat `ws`: no pointer (`VaPtrField.none`), or one whose target `ws`
spell. -/
theorem vaPtrField_tgt (hI : MemInv ta m f) {bs : List AByte} {ws : List (BitVec 8)} (hl : bs.length = 8)
    (hwl : ws.length = 8) (hrel : ∀ i (hi : i < 8), ByteRel ta m (bs[i]'(by omega)) (ws[i]'(by omega)))
    {m' : Mem} {q : Ptr} (h : VaPtrField m bs m' q) (hI' : MemInv ta m' f) :
    q = .addr 0 ∨ ∃ t, PtrTgt ta m' q t ∧ ofBytes 64 ws = BitVec.ofNat 64 t := by
  cases h with
  | none => exact .inl rfl
  | dec hd =>
    right
    generalize hv : (Val.ptr q) = v at hd
    cases hd with
    | ptrWhole hw =>
      cases hv
      have hxs := wholePtr_eq hw
      have h0 := hrel 0 (by omega)
      simp only [hxs, List.getElem_map, List.getElem_range] at h0
      obtain ⟨-, t₀, ht₀, -⟩ := h0
      refine ⟨t₀, ht₀, ?_⟩
      have : ws = bytesOf (BitVec.ofNat 64 t₀) 8 := by
        apply List.ext_getElem (by rw [length_bytesOf, hwl])
        intro i h1 h2
        have hi := hrel i (by omega)
        simp only [hxs, List.getElem_map, List.getElem_range] at hi
        obtain ⟨-, t', ht', he⟩ := hi
        have e := PtrTgt.unique ht₀ ht'
        subst e
        unfold addrByte at he
        rw [List.getElem?_eq_getElem h2] at he
        exact (Option.some.inj he).symm
      rw [this]
      exact ofBytes_bytesOf (n := 8) _
    | @ptrInts _ m₀ ints p hw hr hi hp =>
      cases hv
      have hg := revealFrags_grow hr
      have hI₀ : MemInv ta m₀ f := hI'.congr rfl rfl rfl rfl
      have hints := hI₀.intBytes_eq (xs := bs) (ws := ws) (by omega)
        (fun i hi => (hg.memExt ta).byteRel (hrel i (by omega))) hi
      subst hints
      exact ⟨_, PtrTgt.congr rfl (hI₀.intToPtr_tgt hp), by apply BitVec.eq_of_toNat_eq; simp [ofBytes]⟩
    | ptrIndet => cases hv
    | indet h₁ => exact absurd rfl h₁

/-- An offset member's reading, of bytes related to the flat `ws`: the
value `ws` spell. -/
theorem decodeOff_eq (hI : MemInv ta m f) {bs : List AByte} {ws : List (BitVec 8)} (hl : bs.length = 4)
    (hwl : ws.length = 4) (hrel : ∀ i (hi : i < 4), ByteRel ta m (bs[i]'(by omega)) (ws[i]'(by omega)))
    {m' : Mem} {g : Int} (h : Mem.Decode m (.int 4 false) bs m' (.int g)) (hI' : MemInv ta m' f) :
    g.toNat = (ofBytes 32 ws).toNat := by
  generalize hv : (Val.int g) = v at h
  cases h with
  | int he hi =>
    have hg := exposeFrags_grow he
    have hints := hI'.intBytes_eq (xs := bs) (ws := ws) (by omega)
      (fun i hi => (hg.memExt ta).byteRel (hrel i (by omega))) hi
    subst hints
    cases hv
    rename_i ints
    have hlt := natOfBytes_lt ints
    rw [hwl] at hlt
    simp [C.intOfBytes, ofBytes, Nat.mod_eq_of_lt hlt]
  | indet => split at hv <;> cases hv

end MemInv

end VerifiedCC.Bridge
