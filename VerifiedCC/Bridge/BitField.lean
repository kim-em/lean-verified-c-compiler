/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Expr
import VerifiedCC.Bridge.AtomicMem
import VerifiedCC.Bridge.WSel
import VerifiedCCSpec.C.BitField

/-!
# The memory bridge: bit-field accesses

The source reads and writes a bit-field as the bytes that hold its bits
(`C.Mem.BFRead`, `C.Mem.BFWrite`: `C.bfCoverLen` bytes from
`C.bfCoverOff`); the flat machine reads those bytes and writes back
their merge with the new value (`Cfg.FAct.instr` at `Instr.bfload`,
`Instr.bfstore`). `MemInv.bfRead_sim` and `MemInv.bfWrite_sim` relate the
two from the flat bytes read: a byte the source holds as an integer is
the flat byte, so the source's value is the flat one, or indeterminate;
an indeterminate byte the source writes back takes the flat byte
(`C.fillIndet`'s `fill`). An indeterminate stored value lets the source
write any value of the field's width (`IR.BFStoreVal`), so the flat
machine's (`bfMerge_bfWrap`).
-/

namespace VerifiedCC.Bridge

open C IR Flat LeanCFrontend.Ast

variable {ta : TA} {m : Mem} {f : FMem}

/-- The pointer fragments among the bytes of a live object's range have
targets (`PtrTgt`), as `MemInv.exposeFrags_exists` asks. -/
theorem MemInv.frags_tgt (hI : MemInv ta m f) {b : BlockId} {blk : Block} {off n : Nat} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) (ho : blk.isObject = true) (hsz : off + n ≤ blk.size) :
    ∀ q j, (.frag q j : AByte) ∈ Mem.getBytes blk off n → ∃ t, PtrTgt ta m q t := by
  intro q j hq
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hq
  have hi' : i < n := by simpa [Mem.getBytes] using hi
  obtain ⟨a₀, hta, -⟩ := hI.placed b blk hb
  obtain ⟨w, -, hrel⟩ := hI.contents b blk a₀ (off + i) hb hal ho hta (by omega)
  have : (Mem.getBytes blk off n)[i] = blk.contents (off + i) := by simp [Mem.getBytes]
  rw [← this, he] at hrel
  obtain ⟨-, t, ht, -⟩ := hrel
  exact ⟨t, ht⟩

theorem ofInt_bfWrap (bf : BitFieldLayout) (x : Int) : BitVec.ofInt bf.width (bfWrap bf x) = BitVec.ofInt bf.width x := by
  unfold bfWrap
  split
  · unfold wrapS; exact BitVec.ofInt_toInt
  · unfold wrapU
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Int.emod_emod_of_dvd]

theorem bfWrap_bfWrap (bf : BitFieldLayout) (x : Int) : bfWrap bf (bfWrap bf x) = bfWrap bf x := by
  have h := ofInt_bfWrap bf x
  unfold bfWrap at *
  split
  · rename_i hs; simp only [hs, ↓reduceIte] at h; unfold wrapS at *; rw [h]
  · rename_i hs; simp only [hs] at h; unfold wrapU at *
    simp [Int.emod_emod_of_dvd]

theorem bfMerge_bfWrap (bf : BitFieldLayout) (bs : List (BitVec 8)) (x : Int) :
    bfMerge bf bs (bfWrap bf x) = bfMerge bf bs x := by
  unfold bfMerge; rw [ofInt_bfWrap]

@[simp] theorem length_bfMerge (bf : BitFieldLayout) (bs : List (BitVec 8)) (x : Int) :
    (bfMerge bf bs x).length = bs.length := by
  simp [bfMerge, C.bytesOfInt]

theorem mem_of_mem_bfKept {bf : BitFieldLayout} {y : AByte} : ∀ {i : Nat} {bs : List AByte}, y ∈ bfKept bf i bs → y ∈ bs
  | _, [], h => by simp [bfKept] at h
  | i, b :: bs, h => by
    simp only [bfKept, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h
      · simp at h; simp [h]
    · exact List.mem_cons_of_mem _ (mem_of_mem_bfKept h)

theorem fillIndet_eq : ∀ {os : List (Option (BitVec 8))} {ws : List (BitVec 8)} (hl : os.length = ws.length),
    (∀ i (hi : i < os.length) v, os[i] = some v → v = ws[i]'(hl ▸ hi)) → fillIndet os ws = ws
  | [], [], _, _ => rfl
  | o :: os, w :: ws, hl, h => by
    simp only [fillIndet]
    congr 1
    · cases ho : o with
      | none => rfl
      | some v => exact h 0 (by simp) v (by simp [ho])
    · exact fillIndet_eq (by simpa using hl) fun i hi v hv => h (i + 1) (by simp; omega) v (by simpa using hv)

/-- A bit-field read the flat bytes `ws` of the field's bytes give. -/
theorem MemInv.bfRead_sim (hI : MemInv ta m f) {bf : BitFieldLayout} {b : BlockId} {blk : Block} {a o : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : o + bfCoverOff bf + bfCoverLen bf ≤ blk.size)
    {ws : List (BitVec 8)} (hread : readBytes f (a + (o + bfCoverOff bf)) (bfCoverLen bf) = some ws) :
    ∃ m', Mem.BFRead m bf b o m' (bfVal bf (m'.intBytes (Mem.bfBytes blk bf o))) ∧ MemInv ta m' f ∧ Grow m m' ∧
      ∀ ints, m'.intBytes (Mem.bfBytes blk bf o) = some ints → ints = ws := by
  obtain ⟨hl, hrel⟩ := hI.read_rel hb hal ho hta hoff hread
  obtain ⟨m', hef, hI', hg, -⟩ := exposeFrags_exists _ hI (hI.frags_tgt hb hal ho hoff)
  refine ⟨m', .mk hb hef, hI', hg, fun ints h => ?_⟩
  have hxl : (Mem.bfBytes blk bf o).length = bfCoverLen bf := by simp [Mem.bfBytes, Mem.getBytes]
  refine hI'.intBytes_eq (by omega) (fun i hi => ?_) h
  have e : (Mem.bfBytes blk bf o)[i] = blk.contents (o + bfCoverOff bf + i) := by simp [Mem.bfBytes, Mem.getBytes]
  rw [e]
  exact (hg.memExt ta).byteRel (hrel i (by omega))

/-- A bit-field write of `x`, with the flat machine's write of the
merge of the flat bytes `ws` of the field's bytes. -/
theorem MemInv.bfWrite_sim (hI : MemInv ta m f) {bf : BitFieldLayout} {b : BlockId} {blk : Block} {a o : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    (hoff : o + bfCoverOff bf + bfCoverLen bf ≤ blk.size)
    {ws : List (BitVec 8)} (hread : readBytes f (a + (o + bfCoverOff bf)) (bfCoverLen bf) = some ws) (x : Int)
    {f' : FMem} (hw : writeBytes f (a + (o + bfCoverOff bf)) (bfMerge bf ws x) = some f') :
    ∃ m', Mem.BFWrite m bf b o x m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' := by
  obtain ⟨hl, hrel⟩ := hI.read_rel hb hal ho hta hoff hread
  obtain ⟨m₁, hef, hI₁, hg, -⟩ := exposeFrags_exists _ hI fun q j hq =>
    hI.frags_tgt hb hal ho hoff q j (mem_of_mem_bfKept hq)
  obtain ⟨ad, e, s, hb₁, -⟩ := hg.same b blk hb
  have hle := hg.memExt ta
  have hxl : (Mem.bfBytes (blk.flags ad e s) bf o).length = bfCoverLen bf := by simp [Mem.bfBytes, Mem.getBytes]
  have hfill : fillIndet ((Mem.bfBytes (blk.flags ad e s) bf o).map m₁.intByte) ws = ws := by
    refine fillIndet_eq (by simp [hxl, hl]) fun i hi v hv => ?_
    simp only [List.getElem_map] at hv
    have e' : (Mem.bfBytes (blk.flags ad e s) bf o)[i]'(by simpa using hi) = blk.contents (o + bfCoverOff bf + i) := by
      simp [Mem.bfBytes, Mem.getBytes]
    rw [e'] at hv
    exact hI₁.intByte_eq (hle.byteRel (hrel i (by simp [hxl] at hi; omega))) hv
  have hW := Mem.BFWrite.mk (x := x) hb hef hb₁ (fill := ws) hl
  rw [hfill] at hW
  refine ⟨_, hW, ?_, hle.trans (memExt_update hb₁ rfl id), (Keeps.ofGrow hg).trans (Keeps.setBytes hb₁ _ _)⟩
  refine hI₁.setBytes hb₁ hal ho hta (ws := bfMerge bf ws x) (by simp) (by simp [hl]; omega)
    (fun i hi => by simp [ByteRel]) (writeBytes_eq hw)

/-! ### Writability -/

theorem bfCoverLen_pos {bf : BitFieldLayout} (hw : 0 < bf.width) : 0 < bfCoverLen bf := by
  unfold bfCoverLen; omega

theorem bfMask_shift (bf : BitFieldLayout) (o : Nat) (hw : 0 < bf.width) :
    (bfMask bf o (o + bfCoverOff bf)).getLsbD (bfShift bf) = true := by
  have hs : bfShift bf < 8 := by unfold bfShift; omega
  simp only [bfMask, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, bfByteMask, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, BitVec.getLsbD_ofNat]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
  simp only [hs, decide_true, Bool.true_and, Nat.le_refl, Nat.sub_self]
  rw [Nat.testBit_two_pow_sub_one]; simp [hw]

/-- A bit-field store's writable bits (`Block.BFWritable`) select its
block (`wSel`), as `wSel_of_writableBytes` for a byte store. -/
theorem wSel_of_bfWritable {blk : Block} {bf : BitFieldLayout} {o : Nat} (h : blk.BFWritable bf o)
    (hw : 0 < bf.width) (hoff : o + bfCoverOff bf < blk.size) : wSel blk = true := by
  simp only [wSel, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨by rw [← isWritable_eq]; exact h.1, ?_⟩
  cases hc : blk.allConstB with
  | false => rfl
  | true =>
    have hs : bfShift bf < 8 := by unfold bfShift; omega
    exact absurd (Proof.CStep.Block.constAt_of_allConstB hc hoff hs)
      (h.2 _ _ (Nat.le_refl _) (by have := bfCoverLen_pos hw; omega) (bfMask_shift bf o hw))

end VerifiedCC.Bridge
