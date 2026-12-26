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

/-! ### (vi) Pointer equality -/

/-- Related normalised pointers have related locations: the same, or an
ambiguity's against its upper block's start. -/
theorem NRel.loc {p pv : Ptr} (hn : NRel K M p pv) :
    p.loc = pv.loc ∨ ∃ b₁ b₂ i, p.loc = .amb b₁ b₂ i ∧ pv.loc = .blk b₂ 0 := by
  rcases hn with rfl | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
  · exact .inl rfl
  · exact .inr ⟨b₁, b₂, i, rfl, rfl⟩

/-- Placements read related normalised pointers alike. -/
theorem NRel.locOf {p pv : Ptr} (hn : NRel K M p pv) (pl : BlockId → Nat) :
    locOf pl p.loc = locOf pl pv.loc := by
  rcases hn.loc with e | ⟨b₁, b₂, i, e, ev⟩
  · rw [e]
  · rw [e, ev]; simp [Mem.locOf]

theorem NRel.placeWith (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p pv q qv : Ptr} (hp : NRel K M p pv)
    (hq : NRel K M q qv) {r : Bool} : M.PlaceWith p q r ↔ V.PlaceWith pv qv r := by
  unfold Mem.PlaceWith
  simp only [hp.locOf, hq.locOf]
  exact ⟨fun ⟨pl, h₁, h₂⟩ => ⟨pl, (hpl pl).mp h₁, h₂⟩, fun ⟨pl, h₁, h₂⟩ => ⟨pl, (hpl pl).mpr h₁, h₂⟩⟩

/-- Two block pointers into one block. -/
def SameBlk (p q : Ptr) : Prop := ∃ b o₁ o₂ s₁ s₂, p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂

/-- Related pointers into one block in `M` are into one block in the view. -/
theorem NRel.sameBlk {p pv q qv : Ptr} (hp : NRel K M p pv) (hq : NRel K M q qv) (h : SameBlk p q) :
    SameBlk pv qv := by
  obtain ⟨b, o₁, o₂, s₁, s₂, rfl, rfl⟩ := h
  rcases hp with rfl | ⟨_, _, _, _, hc, -⟩
  · rcases hq with rfl | ⟨_, _, _, _, hc, -⟩
    · exact ⟨b, o₁, o₂, s₁, s₂, rfl, rfl⟩
    · cases hc
  · cases hc

theorem not_sameBlk {p q : Ptr} : (¬ SameBlk p q) ↔ ∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂) := by
  unfold SameBlk
  constructor
  · intro h b o₁ o₂ s₁ s₂ e; exact h ⟨b, o₁, o₂, s₁, s₂, e.1, e.2⟩
  · rintro h ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩; exact h b o₁ o₂ s₁ s₂ ⟨e₁, e₂⟩

/-- The address of a block pointer. -/
theorem ptrAddr_blk {m : Mem} {b : BlockId} {o : Nat} {s : PtrSub} {a : Nat} (h : m.ptrAddr (.blk b o s) = some a) :
    ∃ ab, ∀ o' s', m.ptrAddr (.blk b o' s') = some (ab + o') := by
  simp only [Mem.ptrAddr] at h ⊢
  split at h
  · rename_i blk _
    split at h
    · obtain ⟨ab, hab, -⟩ := Option.map_eq_some_iff.mp h
      exact ⟨ab, fun _ _ => by simp [*]⟩
    · cases h
  · cases h

/-- A placement reads two pointers into one block apart by their offsets. -/
theorem locOf_blk (pl : BlockId → Nat) (b : BlockId) (o₁ o₂ : Nat) (s₁ s₂ : PtrSub) :
    decide (locOf pl (Ptr.blk b o₁ s₁).loc = locOf pl (Ptr.blk b o₂ s₂).loc) = (o₁ == o₂) := by
  simp only [Ptr.loc, Mem.locOf]; by_cases h : o₁ = o₂ <;> simp [h]

/-- **(vi), real to view**: related normalised pointers compare equal
alike. -/
theorem NRel.ptrEq (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
    (hex : ∃ pl, Placement M pl) {p pv q qv : Ptr} (hp : NRel K M p pv) (hq : NRel K M q qv) {r : Bool}
    (he : M.PtrEq p q r) : V.PtrEq pv qv r := by
  have hlp := hp.livePtr h; have hlq := hq.livePtr h
  have hap := hp.ptrAddr h; have haq := hq.ptrAddr h
  -- the view's pointers into one block: equality is by offsets
  have hsb : ∀ b o₁ o₂ s₁ s₂, pv = .blk b o₁ s₁ → qv = .blk b o₂ s₂ → V.isAlive b → r = (o₁ == o₂) → V.PtrEq pv qv r :=
    by rintro b o₁ o₂ s₁ s₂ rfl rfl ha rfl; exact .sameBlock ha
  cases he with
  | sameBlock ha =>
    obtain ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩ := hp.sameBlk hq ⟨_, _, _, _, _, rfl, rfl⟩
    rcases hp with hp | ⟨_, _, _, _, hc, -⟩
    · rcases hq with hq | ⟨_, _, _, _, hc, -⟩
      · rw [← hp, ← hq]; exact .sameBlock ((h.isAlive _).mpr ha)
      · cases hc
    · cases hc
  | known hl₁ hl₂ hnb ha₁ ha₂ =>
    by_cases hs : SameBlk pv qv
    · obtain ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩ := hs
      subst e₁; subst e₂
      rw [hap] at ha₁; rw [haq] at ha₂
      obtain ⟨ab, hab⟩ := ptrAddr_blk ha₁
      rw [hab] at ha₁ ha₂; cases ha₁; cases ha₂
      refine hsb b o₁ o₂ s₁ s₂ rfl rfl ((hlp.mp hl₁)) ?_
      rw [Bool.eq_iff_iff]; simp
    · exact .known (hlp.mp hl₁) (hlq.mp hl₂) (not_sameBlk.mp hs) (hap ▸ ha₁) (haq ▸ ha₂)
  | unknownNe hl₁ hl₂ hnb hna hnm =>
    by_cases hs : SameBlk pv qv
    · obtain ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩ := hs
      subst e₁; subst e₂
      refine hsb b o₁ o₂ s₁ s₂ rfl rfl (hlp.mp hl₁) ?_
      obtain ⟨pl, hpl₀⟩ := hex
      cases ho : o₁ == o₂
      · rfl
      · exact absurd ((hp.placeWith hpl hq).mpr ⟨pl, (hpl pl).mp hpl₀, by rw [locOf_blk, ho]⟩) hnm
    · exact .unknownNe (hlp.mp hl₁) (hlq.mp hl₂) (not_sameBlk.mp hs) (by rwa [← hap, ← haq])
        (fun hm => hnm ((hp.placeWith hpl hq).mpr hm))
  | unknownMay hl₁ hl₂ hnb hna hm hw =>
    by_cases hs : SameBlk pv qv
    · obtain ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩ := hs
      subst e₁; subst e₂
      refine hsb b o₁ o₂ s₁ s₂ rfl rfl (hlp.mp hl₁) ?_
      obtain ⟨pl, -, hr⟩ := (hp.placeWith hpl hq).mp hw
      rw [locOf_blk] at hr; exact hr.symm
    · exact .unknownMay (hlp.mp hl₁) (hlq.mp hl₂) (not_sameBlk.mp hs) (by rwa [← hap, ← haq])
        ((hp.placeWith hpl hq).mp hm) ((hp.placeWith hpl hq).mp hw)

/-- Related normalised pointers into one block in `M` are the view's. -/
theorem NRel.eq_of_blk {p pv : Ptr} (hp : NRel K M p pv) {b : BlockId} {o : Nat} {s : PtrSub}
    (e : p = .blk b o s) : p = pv := by
  rcases hp with hp | ⟨_, _, _, _, hc, -⟩
  · exact hp
  · rw [e] at hc; cases hc

/-- **(vi), view to real**: the view's outcome of comparing related
normalised pointers is a real one. -/
theorem NRel.ptrEq' (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
    (hex : ∃ pl, Placement M pl) {p pv q qv : Ptr} (hp : NRel K M p pv) (hq : NRel K M q qv) {r : Bool}
    (he : V.PtrEq pv qv r) : M.PtrEq p q r := by
  have hlp := hp.livePtr h; have hlq := hq.livePtr h
  have hap := hp.ptrAddr h; have haq := hq.ptrAddr h
  have hns : ¬ SameBlk pv qv → ∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂) :=
    fun hs => not_sameBlk.mp fun hb => hs (hp.sameBlk hq hb)
  cases he with
  | @sameBlock b o₁ o₂ s₁ s₂ ha =>
    have hl₁ : M.LivePtr p := hlp.mpr ha
    have hl₂ : M.LivePtr q := hlq.mpr ha
    by_cases hs : SameBlk p q
    · obtain ⟨b', o₁', o₂', s₁', s₂', e₁, e₂⟩ := hs
      rw [hp.eq_of_blk e₁, hq.eq_of_blk e₂]; exact .sameBlock ((h.isAlive _).mp ha)
    · have hnb := not_sameBlk.mp hs
      by_cases hna : M.ptrAddr p = none ∨ M.ptrAddr q = none
      · obtain ⟨pl, hpl₀⟩ := hex
        by_cases ho : o₁ = o₂
        · have hw : M.PlaceWith p q (o₁ == o₂) :=
            (hp.placeWith hpl hq).mpr ⟨pl, (hpl pl).mp hpl₀, by rw [locOf_blk]⟩
          have hm : M.MayAlias p q := by
            have e : (o₁ == o₂) = true := by simp [ho]
            unfold Mem.MayAlias; rwa [e] at hw
          exact .unknownMay hl₁ hl₂ hnb hna hm hw
        · have hnm : ¬ M.MayAlias p q := by
            intro hm
            obtain ⟨pl', -, hr⟩ := (hp.placeWith hpl hq).mp hm
            rw [locOf_blk] at hr; simp [ho] at hr
          have e : (o₁ == o₂) = false := by simp [ho]
          rw [e]; exact .unknownNe hl₁ hl₂ hnb hna hnm
      · obtain ⟨a₁, h₁⟩ : ∃ a₁, M.ptrAddr p = some a₁ := by
          cases e : M.ptrAddr p with
          | none => exact absurd (.inl e) hna
          | some a => exact ⟨a, rfl⟩
        obtain ⟨a₂, h₂⟩ : ∃ a₂, M.ptrAddr q = some a₂ := by
          cases e : M.ptrAddr q with
          | none => exact absurd (.inr e) hna
          | some a => exact ⟨a, rfl⟩
        rw [hap] at h₁; rw [haq] at h₂
        obtain ⟨ab, hab⟩ := ptrAddr_blk h₁
        have e₁ := (hab o₁ s₁).symm.trans h₁; have e₂ := (hab o₂ s₂).symm.trans h₂
        cases e₁; cases e₂
        have := Mem.PtrEq.known hl₁ hl₂ hnb (hap.trans (hab o₁ s₁)) (haq.trans (hab o₂ s₂))
        have e : (ab + o₁ == ab + o₂) = (o₁ == o₂) := by rw [Bool.eq_iff_iff]; simp
        rwa [e] at this
  | known hl₁ hl₂ hnb ha₁ ha₂ =>
    exact .known (hlp.mpr hl₁) (hlq.mpr hl₂) (hns (not_sameBlk.mpr hnb)) (hap ▸ ha₁) (haq ▸ ha₂)
  | unknownNe hl₁ hl₂ hnb hna hnm =>
    exact .unknownNe (hlp.mpr hl₁) (hlq.mpr hl₂) (hns (not_sameBlk.mpr hnb)) (by rwa [hap, haq])
      (fun hm => hnm ((hp.placeWith hpl hq).mp hm))
  | unknownMay hl₁ hl₂ hnb hna hm hw =>
    exact .unknownMay (hlp.mpr hl₁) (hlq.mpr hl₂) (hns (not_sameBlk.mpr hnb)) (by rwa [hap, haq])
      ((hp.placeWith hpl hq).mpr hm) ((hp.placeWith hpl hq).mpr hw)

/-! ### The operations on related pointers, as `Red` applies them -/

theorem ptrEq_live {m : Mem} {p q : Ptr} {r : Bool} (h : m.PtrEq p q r) : m.LivePtr p ∧ m.LivePtr q := by
  cases h with
  | sameBlock ha => exact ⟨ha, ha⟩
  | known h₁ h₂ => exact ⟨h₁, h₂⟩
  | unknownNe h₁ h₂ => exact ⟨h₁, h₂⟩
  | unknownMay h₁ h₂ => exact ⟨h₁, h₂⟩

/-- An ambiguity memory still reads as one has both candidates live. -/
theorem norm_amb_alive {m : Mem} {x : Ptr} {b₁ b₂ i : Nat} {s : PtrSub} (h : m.norm x = .amb b₁ b₂ i s) :
    m.aliveB b₂ = true := by
  cases x with
  | blk => cases h
  | addr => cases h
  | amb c₁ c₂ j t =>
    simp only [Mem.norm] at h
    split at h
    · cases h
    · cases h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h

/-- A pointer as memory reads it, with a sum, is live. -/
theorem ptrAdd_live {m : Mem} {x r : Ptr} {k : Int} (h : m.PtrAdd (m.norm x) k r) : m.LivePtr (m.norm x) := by
  generalize e : m.norm x = p at h
  cases h with
  | blk hb ha => exact ⟨_, hb, ha⟩
  | ambZero ha => exact ha
  | ambUp hb ha => exact ⟨_, hb, ha⟩
  | ambDown => exact isAlive_iff_aliveB.mpr (norm_amb_alive e)

/-- **(iv), real to view, as `Red.ptrAdd` applies it**. -/
theorem MRel.ptrAdd_norm (h : MRel E K M V) {p pv r rv : Ptr} {k : Int} (hp : PRel E K M p pv)
    (hr : M.PtrAdd (M.norm p) k r) (hrv : V.PtrAdd (V.norm pv) k rv) : PRel E K M r rv :=
  (h.norm_rel hp (ptrAdd_live hrv)).ptrAdd h hr hrv

/-- **(iv), view to real, as `Red.ptrAdd` applies it**. -/
theorem MRel.ptrAdd_norm' (h : MRel E K M V) {p pv rv : Ptr} {k : Int} (hp : PRel E K M p pv)
    (hrv : V.PtrAdd (V.norm pv) k rv) : ∃ r, M.PtrAdd (M.norm p) k r ∧ PRel E K M r rv :=
  (h.norm_rel hp (ptrAdd_live hrv)).ptrAdd' h hrv

/-- **(vi), real to view, as `Red.ptrEq` applies it**: given the view's
comparison, the same outcome. -/
theorem MRel.ptrEq_norm (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
    (hex : ∃ pl, Placement M pl) {p pv q qv : Ptr} (hp : PRel E K M p pv) (hq : PRel E K M q qv) {r r' : Bool}
    (hv : V.PtrEq (V.norm pv) (V.norm qv) r') (he : M.PtrEq (M.norm p) (M.norm q) r) :
    V.PtrEq (V.norm pv) (V.norm qv) r :=
  (h.norm_rel hp (ptrEq_live hv).1).ptrEq h hpl hex (h.norm_rel hq (ptrEq_live hv).2) he

/-- **(vi), view to real, as `Red.ptrEq` applies it**. -/
theorem MRel.ptrEq_norm' (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
    (hex : ∃ pl, Placement M pl) {p pv q qv : Ptr} (hp : PRel E K M p pv) (hq : PRel E K M q qv) {r : Bool}
    (hv : V.PtrEq (V.norm pv) (V.norm qv) r) : M.PtrEq (M.norm p) (M.norm q) r :=
  (h.norm_rel hp (ptrEq_live hv).1).ptrEq' h hpl hex (h.norm_rel hq (ptrEq_live hv).2) hv

end

end VerifiedCC.Logic.VCG
