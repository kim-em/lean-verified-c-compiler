/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Correct
import VerifiedCC.Target.Loaded

/-!
# Every step of the open process keeps `OInv` (`ShapeStep`)

Lane E6. Our units' instructions map and unmap nothing (Kraken's step
keeps the domain, `X64.keeps_step`); the environment's unlisted changes
(`Open.Scribble`) keep the guard unmapped, the stack mapped and the last
byte unmapped (none of them is private, and the free stack keeps its
mapping); its listed operations (`Open.Ops`) write only mapped bytes, and
its allocations hold no read-only byte (`Open.Ops.alloc`), so the live
allocations keep `HeapRO`.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target VerifiedCC.Target.X64

/-- A step's memory with the same mapped bytes keeps the stack's shape. -/
theorem MemShape.of_sameDom {I : Open.Image} {m m' : DataMem} (h : MemShape I m) (hd : SameDom m m') :
    MemShape I m' := by
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_, ?_⟩
  · have := hd.byte x; rw [h.1 x h1 h2] at this
    exact Option.isNone_iff_eq_none.mp (by simpa using this)
  · rw [hd.byte x]; exact h.2.1 x h1 h2
  · have := hd.byte (2 ^ 64 - 1); rw [h.2.2] at this
    exact Option.isNone_iff_eq_none.mp (by simpa using this)

/-- The environment's listed operations keep the mapped bytes, and its
live allocations free of read-only bytes. -/
theorem ops_shape {I : Open.Image} {m : DataMem} {hp : Open.Heap} {ops : List VerifiedCC.C.EnvOp} {m' : DataMem}
    {hp' : Open.Heap} (h : Open.Ops I m hp ops m' hp') : SameDom m m' ∧ (HeapRO I hp → HeapRO I hp') := by
  induction h with
  | nil => exact ⟨SameDom.rfl', id⟩
  | read _ _ ih => exact ih
  | @write m _ a v _ _ _ hm _ ih =>
    refine ⟨SameDom.trans (fun k => ?_) ih.1, ih.2⟩
    rw [Std.ExtHashMap.mem_insert]
    constructor
    · rintro (hk | hk)
      · have hk : BitVec.ofNat 64 a = k := by simpa using hk
        subst hk
        have ha : a < 2 ^ 64 := by
          unfold X64.byte at hm; split at hm
          · assumption
          · cases hm
        rw [mem_iff_byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; exact hm
      · exact hk
    · exact Or.inr
  | @alloc _ hp a n _ _ _ hv _ ih =>
    refine ⟨ih.1, fun hH => ih.2 ?_⟩
    intro r hr x h1 h2
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hv x h1 h2).2
    · exact hH r hr x h1 h2
  | @free _ hp a _ _ _ _ ih =>
    refine ⟨ih.1, fun hH => ih.2 ?_⟩
    intro r hr x h1 h2
    have hsub : ∀ (l : Open.Heap), r ∈ Open.unrecord a l → r ∈ l := by
      intro l; induction l with
      | nil => simp [Open.unrecord]
      | cons q qs ihl =>
        unfold Open.unrecord; split
        · exact List.mem_cons_of_mem _
        · intro hq; rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ihl hq)
    exact hH r (hsub hp hr) x h1 h2
  | output _ ih => exact ih
  | input _ ih => exact ih
  | handoff _ _ ih => exact ih
  | @loaderWrite m _ s off v _ _ _ p _ _ hm _ ih =>
    generalize p.toBitVec.toNat + off = a at hm ih ⊢
    refine ⟨SameDom.trans (fun k => ?_) ih.1, ih.2⟩
    rw [Std.ExtHashMap.mem_insert]
    constructor
    · rintro (hk | hk)
      · have hk : BitVec.ofNat 64 a = k := by simpa using hk
        subst hk
        have ha : a < 2 ^ 64 := by
          unfold X64.byte at hm; split at hm
          · assumption
          · cases hm
        rw [mem_iff_byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; exact hm
      · exact hk
    · exact Or.inr

/-- The environment's unlisted changes keep the stack's shape: the guard,
the stack and the last byte are not private, and the free stack keeps its
mapping. -/
theorem scribble_shape {I : Open.Image} {hp : Open.Heap} {b : Nat} {m m' : DataMem}
    (hord : I.base.guardLo ≤ I.base.stackLo ∧ I.base.stackLo ≤ I.base.top)
    (hs : Open.Scribble I hp b m m') (h : MemShape I m) : MemShape I m' := by
  have hnp : ∀ x, I.base.guardLo ≤ x → x < I.base.top → ¬ Open.Private I hp x :=
    fun x h1 h2 hp => hp.2.2.1 ⟨h1, h2⟩
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_, ?_⟩
  · rw [(hs x).2 (fun hf => by have := hf.1; omega) (hnp x h1 (by omega))]; exact h.1 x h1 h2
  · by_cases hf : Open.FreeStack I hp b x
    · rw [(hs x).1 hf]; exact h.2.1 x h1 h2
    · rw [(hs x).2 hf (hnp x (by omega) h2)]; exact h.2.1 x h1 h2
  · by_cases hf : Open.FreeStack I hp b (2 ^ 64 - 1)
    · have := (hs _).1 hf; rw [h.2.2] at this
      exact Option.isNone_iff_eq_none.mp (by simpa using this)
    · rw [(hs _).2 hf (fun hp => by have := hp.1; omega)]; exact h.2.2

/-- The environment's turn keeps `MemShape` and `HeapRO`. -/
theorem envMem_shape {I : Open.Image} {b : Nat} {m : DataMem} {hp : Open.Heap} {ops : List VerifiedCC.C.EnvOp}
    {m' : DataMem} {hp' : Open.Heap}
    (hord : I.base.guardLo ≤ I.base.stackLo ∧ I.base.stackLo ≤ I.base.top)
    (he : Open.EnvMem I b m hp ops m' hp') (h : MemShape I m ∧ HeapRO I hp) : MemShape I m' ∧ HeapRO I hp' := by
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := he
  have ho := ops_shape h2
  exact ⟨scribble_shape hord h3 ((scribble_shape hord h1 h.1).of_sameDom ho.1), ho.2 h.2⟩

/-- **`ShapeStep`** of an image whose guard lies below its stack
(`X64.Loaded.order`). -/
theorem shapeStep_of {I : Open.Image} (hord : I.base.guardLo ≤ I.base.stackLo ∧ I.base.stackLo ≤ I.base.top) :
    ShapeStep I := by
  intro t l t' hi hs
  cases hs with
  | exec _ _ _ ho => exact ⟨hi.1.of_sameDom ((keeps_step I.base.exe _).out ho.out _ rfl), hi.2⟩
  | guard | trap | hwFault | unimpl => trivial
  | callOut => exact hi
  | extRet he hd => rw [show OInv I _ = (MemShape I _ ∧ HeapRO I _) from rfl, hd]; exact envMem_shape hord he hi
  | callIn _ he _ _ _ _ _ hd _ => rw [show OInv I _ = (MemShape I _ ∧ HeapRO I _) from rfl, hd]; exact envMem_shape hord he hi
  | retOut => exact hi
  | exit | abort => trivial
  | envStep he => exact envMem_shape hord he hi
  | envIdle => exact hi

end VerifiedCC.Proof.Emit
