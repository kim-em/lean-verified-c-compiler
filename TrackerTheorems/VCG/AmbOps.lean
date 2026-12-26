/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbAccess

/-!
# The pointer operations of a real memory against its view

Under `MRel E K M V`, a real pointer `p` and the view's `pv` are related
by `PRel`: `LeafRel E`, or an ambiguity of a class the view has
committed (`InK`) against its upper block's start, as the view reads
it. When the view's pointer is live, memory reads them alike
(`MRel.norm_rel`): after `norm` they are the same pointer, or an
unresolved ambiguity of a `K` class with both candidates live against
offset 0 of its upper block (`NRel`). The operations then agree:
* (iii) `ptrAddr` and `LivePtr`;
* (iv) `PtrAdd`;
* (v) `SameObj`;
* (vi) `PtrEq`, and `observe`;
* (vii) `ptrTruth`.
Real to view, an operation is carried given the view's (which the
simulation has: the view's step is not undefined); view to real, it
exists.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **A real pointer against the view's**: related by the cells, or an
ambiguity of a class the view has committed against the start of its
upper block. -/
def PRel (E : List HCell) (K : List Nat) (M : Mem) (p pv : Ptr) : Prop :=
  LeafRel E p pv ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ InK M K i ∧ pv = .blk b₂ 0 s

theorem PRel.of_leaf {E : List HCell} {K : List Nat} {M : Mem} {p pv : Ptr} (h : LeafRel E p pv) :
    PRel E K M p pv := .inl h

/-- **Normalised pointers read alike**: the same, or an unresolved
ambiguity of a `K` class with both candidates live against offset 0 of
its upper block. -/
def NRel (K : List Nat) (M : Mem) (p pv : Ptr) : Prop :=
  p = pv ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ pv = .blk b₂ 0 s ∧ InK M K i ∧ M.choiceOf i = none ∧
    M.aliveB b₁ = true ∧ M.aliveB b₂ = true

section
variable {E : List HCell} {K : List Nat} {M V : Mem}

/-! ### Blocks: the view's are the real ones but for contents -/

theorem MRel.isAlive (h : MRel E K M V) (x : BlockId) : V.isAlive x ↔ M.isAlive x := by
  unfold Mem.isAlive; rw [h.blocks]; cases M.blocks x <;> simp

theorem MRel.isLiveObject (h : MRel E K M V) (x : BlockId) : V.isLiveObject x ↔ M.isLiveObject x := by
  unfold Mem.isLiveObject; rw [h.blocks]; cases M.blocks x <;> simp

theorem MRel.ptrAddr_eq (h : MRel E K M V) (p : Ptr) : V.ptrAddr p = M.ptrAddr p := by
  cases p with
  | blk b off s => simp only [Mem.ptrAddr, h.blocks]; cases M.blocks b <;> rfl
  | addr a => rfl
  | amb b₁ b₂ i s => simp only [Mem.ptrAddr, h.blocks]; cases M.blocks b₂ <;> rfl

theorem MRel.livePtr (h : MRel E K M V) (p : Ptr) : V.LivePtr p ↔ M.LivePtr p := by
  cases p <;> simp [Mem.LivePtr, h.isAlive]

theorem isAlive_iff_aliveB {m : Mem} {x : BlockId} : m.isAlive x ↔ m.aliveB x = true := by
  unfold Mem.isAlive Mem.aliveB; cases m.blocks x <;> simp

/-- A class of `K` is not chosen false in `M`. -/
theorem MRel.choiceK_cases (h : MRel E K M V) {i : Nat} (hk : InK M K i) :
    M.choiceOf i = none ∨ M.choiceOf i = some true := by
  have hmf := (h.choiceK i hk).2
  cases e : M.choiceOf i with
  | none => exact .inl rfl
  | some x => cases x <;> simp_all

/-! ### Normalised pointers -/

/-- An ambiguity of a `K` class, normalised in `M`, against the view's
reading, the start of its upper block, when that block is live. -/
theorem MRel.norm_ambK (h : MRel E K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hk : InK M K i)
    (ha : M.aliveB b₂ = true) : NRel K M (M.norm (.amb b₁ b₂ i s)) (.blk b₂ 0 s) := by
  rcases h.choiceK_cases hk with hc | hc
  · cases ha₁ : M.aliveB b₁
    · left; simp [Mem.norm, hc, ha, ha₁]
    · right; refine ⟨b₁, b₂, i, s, ?_, rfl, hk, hc, ha₁, ha⟩
      simp [Mem.norm, hc, ha, ha₁]
  · left; simp [Mem.norm, hc]

/-- **`norm` of related pointers** (amb_ops (i), for every related
pair): when the view's is live, they read alike. -/
theorem MRel.norm_rel (h : MRel E K M V) {p pv : Ptr} (hl : PRel E K M p pv) (hva : V.LivePtr (V.norm pv)) :
    NRel K M (M.norm p) (V.norm pv) := by
  rcases hl with (rfl | ⟨c, hc, rfl, rfl⟩) | ⟨b₁, b₂, i, s, rfl, hk, rfl⟩
  · cases p with
    | blk b off s => exact .inl rfl
    | addr a => exact .inl rfl
    | amb b₁ b₂ i s =>
      by_cases hk : InK M K i
      · have hv : V.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by simp [Mem.norm, (h.choiceK i hk).1]
        rw [hv] at hva ⊢
        have ha : M.aliveB b₂ = true := by
          rw [← h.aliveB]; exact isAlive_iff_aliveB.mp hva
        exact h.norm_ambK hk ha
      · exact .inl (h.norm_amb_eq (h.choice i hk)).symm
  · have hl : V.norm c.lit = c.lit := rfl
    rw [hl]
    rcases h.norm_cell hc with e | ⟨h0, b₁, i, -, hq, hch, ha₁, -⟩
    · exact .inl e
    · right
      refine ⟨b₁, c.b, i, .whole, ?_, by simp [HCell.lit, h0], h.cellsK c hc _ _ _ _ hq, hch, ha₁,
        (h.cells c hc).2.2.1⟩
      rw [hq]; simp [Mem.norm, hch, ha₁, (h.cells c hc).2.2.1]
  · have hl : V.norm (.blk b₂ 0 s) = .blk b₂ 0 s := rfl
    rw [hl] at hva ⊢
    have ha : M.aliveB b₂ = true := by
      rw [← h.aliveB]; exact isAlive_iff_aliveB.mp hva
    exact h.norm_ambK hk ha

/-- Related normalised pointers are related pointers. -/
theorem NRel.prel {p pv : Ptr} (hn : NRel K M p pv) : PRel E K M p pv := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, hk, -⟩
  · exact .inl (.inl rfl)
  · exact .inr ⟨b₁, b₂, i, s, rfl, hk, rfl⟩

/-! ### (iii) Addresses and liveness, (vii) truth -/

theorem NRel.ptrAddr (h : MRel E K M V) {p pv : Ptr} (hn : NRel K M p pv) : M.ptrAddr p = V.ptrAddr pv := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
  · exact (h.ptrAddr_eq p).symm
  · rw [h.ptrAddr_eq]
    simp only [Mem.ptrAddr]
    cases M.blocks b₂ with
    | none => rfl
    | some blk => simp

theorem NRel.livePtr (h : MRel E K M V) {p pv : Ptr} (hn : NRel K M p pv) : M.LivePtr p ↔ V.LivePtr pv := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
  · exact (h.livePtr p).symm
  · rw [h.livePtr]; simp [Mem.LivePtr]

theorem NRel.ptrTruth (h : MRel E K M V) {p pv : Ptr} (hn : NRel K M p pv) : M.ptrTruth p = V.ptrTruth pv := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
  · cases p <;> simp [Mem.ptrTruth, h.aliveB]
  · simp [Mem.ptrTruth, h.aliveB]

/-- A pointer with a truth value is live. -/
theorem livePtr_of_ptrTruth {m : Mem} {p : Ptr} (h : m.ptrTruth p ≠ none) : m.LivePtr p := by
  cases p with
  | addr a => trivial
  | blk b off s =>
    simp only [Mem.ptrTruth] at h; split at h
    · exact isAlive_iff_aliveB.mpr ‹_›
    · exact absurd rfl h
  | amb b₁ b₂ i s =>
    simp only [Mem.ptrTruth] at h; split at h
    · exact isAlive_iff_aliveB.mpr ‹_›
    · exact absurd rfl h

/-- **(iii)** The address of related pointers, as memory reads them,
when the view's is live. -/
theorem MRel.ptrAddr_norm (h : MRel E K M V) {p pv : Ptr} (hl : PRel E K M p pv)
    (hva : V.LivePtr (V.norm pv)) : M.ptrAddr (M.norm p) = V.ptrAddr (V.norm pv) :=
  (h.norm_rel hl hva).ptrAddr h

/-- **(iii)** The real pointer is live when the view's is. -/
theorem MRel.livePtr_norm (h : MRel E K M V) {p pv : Ptr} (hl : PRel E K M p pv)
    (hva : V.LivePtr (V.norm pv)) : M.LivePtr (M.norm p) :=
  ((h.norm_rel hl hva).livePtr h).mpr hva

/-- **(vii)** Related pointers have the same truth value, when the view's
has one. -/
theorem MRel.ptrTruth_norm (h : MRel E K M V) {p pv : Ptr} (hl : PRel E K M p pv)
    (hvt : V.ptrTruth (V.norm pv) ≠ none) : M.ptrTruth (M.norm p) = V.ptrTruth (V.norm pv) :=
  (h.norm_rel hl (livePtr_of_ptrTruth hvt)).ptrTruth h

/-! ### The blocks' shape -/

/-- A real block has a view twin of the same size, liveness and kind. -/
theorem MRel.blk_fwd (h : MRel E K M V) {x : BlockId} {blk : Block} (hb : M.blocks x = some blk) :
    ∃ blkv, V.blocks x = some blkv ∧ blkv.size = blk.size ∧ blkv.alive = blk.alive ∧ blkv.isObject = blk.isObject :=
  ⟨_, h.blocks_some hb, rfl, rfl, rfl⟩

/-- A view block has a real twin of the same size, liveness and kind. -/
theorem MRel.blk_bwd (h : MRel E K M V) {x : BlockId} {blkv : Block} (hb : V.blocks x = some blkv) :
    ∃ blk, M.blocks x = some blk ∧ blkv.size = blk.size ∧ blkv.alive = blk.alive ∧ blkv.isObject = blk.isObject := by
  obtain ⟨blk, hb', rfl⟩ := h.blocks_some' hb
  exact ⟨blk, hb', rfl, rfl, rfl⟩

/-! ### (iv) Pointer arithmetic -/

/-- **(iv), real to view**: a real `PtrAdd` of related normalised
pointers, given the view's, has a related result. -/
theorem NRel.ptrAdd (h : MRel E K M V) {p pv r rv : Ptr} {k : Int} (hn : NRel K M p pv)
    (hr : M.PtrAdd p k r) (hrv : V.PtrAdd pv k rv) : PRel E K M r rv := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, hk, -⟩
  · refine .inl (.inl ?_)
    cases hr with
    | blk hb ha ho hle h0 h1 => cases hrv with | blk => rfl
    | ambZero ha => cases hrv with
      | ambZero => rfl
      | ambUp _ _ hk' => omega
      | ambDown _ _ hk' => omega
    | ambUp hb ha hk' hle => cases hrv with
      | ambZero => omega
      | ambUp => rfl
      | ambDown _ _ hk'' => omega
    | ambDown hb ha hk' hle => cases hrv with
      | ambZero => omega
      | ambUp _ _ hk'' => omega
      | ambDown hbv _ _ _ =>
        obtain ⟨blkv, hbv', hsz, -⟩ := h.blk_fwd hb
        rw [hbv'] at hbv; cases hbv; rw [hsz]
  · cases hrv with
    | blk hbv hav hov hle h0 h1 =>
      cases hr with
      | ambZero ha => exact .inr ⟨b₁, b₂, i, s, rfl, hk, by simp⟩
      | ambUp hb ha hk' hle' => exact .inl (.inl (by simp))
      | ambDown _ _ hk' => omega

/-- **(iv), view to real**: a view `PtrAdd` of related normalised
pointers has a real one, with a related result. -/
theorem NRel.ptrAdd' (h : MRel E K M V) {p pv rv : Ptr} {k : Int} (hn : NRel K M p pv)
    (hrv : V.PtrAdd pv k rv) : ∃ r, M.PtrAdd p k r ∧ PRel E K M r rv := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, hk, -, -, ha₂⟩
  · cases hrv with
    | blk hbv hav hov hle h0 h1 =>
      obtain ⟨blk, hb, hsz, hal, hob⟩ := h.blk_bwd hbv
      exact ⟨_, .blk hb (hal ▸ hav) (hob ▸ hov) (hsz ▸ hle) h0 (hsz ▸ h1), .inl (.inl rfl)⟩
    | ambZero hav => exact ⟨_, .ambZero ((h.isAlive _).mp hav), .inl (.inl rfl)⟩
    | ambUp hbv hav hk' hle =>
      obtain ⟨blk, hb, hsz, hal, -⟩ := h.blk_bwd hbv
      exact ⟨_, .ambUp hb (hal ▸ hav) hk' (hsz ▸ hle), .inl (.inl rfl)⟩
    | ambDown hbv hav hk' hle =>
      obtain ⟨blk, hb, hsz, hal, -⟩ := h.blk_bwd hbv
      refine ⟨_, .ambDown hb (hal ▸ hav) hk' (hsz ▸ hle), .inl (.inl ?_)⟩
      rw [hsz]
  · cases hrv with
    | blk hbv hav hov hle h0 h1 =>
      obtain ⟨blk, hb, hsz, hal, -⟩ := h.blk_bwd hbv
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨_, .ambZero (isAlive_iff_aliveB.mpr ha₂), .inr ⟨b₁, b₂, i, s, rfl, hk, by simp⟩⟩
      · refine ⟨_, .ambUp hb (hal ▸ hav) (by omega) (by rw [← hsz]; omega), .inl (.inl (by simp))⟩

end

end VerifiedCC.Logic.VCG
