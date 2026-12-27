/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbLoad

/-!
# The pointer operations of a real memory against its view

Under `MRel K M V`, a real pointer `p` and the view's `pv` are related
by `PRel`. When the view's pointer is live, memory reads them alike
(`MRel.norm_rel`): after `norm` they are the same pointer (of no class
of `K`), or an unresolved ambiguity of a `K` class with both candidates
live against offset 0 of its upper block (`NRel`). The operations then
agree. Real to view, an operation is carried given the view's (the
simulation has it: the view's step is not undefined); view to real, it
exists.
* (iii) `ptrAddr` and `LivePtr`: `MRel.ptrAddr_norm`, `MRel.livePtr_norm`.
* (iv) `PtrAdd`: `MRel.ptrAdd_norm`, `MRel.ptrAdd_norm'`.
* (v) `SameObj`, with the memories after it related: `MRel.sameObj_norm`,
  `MRel.sameObj_norm'`. Premises: view to real, the real comparison is
  defined and its ambiguities have distinct candidates. A real link
  touching `K`: `MRel.link_K`, `MRel.link_KK`.
* (vi) `PtrEq`: `MRel.ptrEq_norm`, `MRel.ptrEq_norm'` (a placement
  exists); `observe`: `MRel.observe_norm`.
* (vii) `ptrTruth`: `MRel.ptrTruth_norm`.
* Choices: `MRel.commit_K` (a real commit of a `K` class to its upper
  block), `MRel.commit_out` and `MRel.link_out` (classes outside `K`, in
  both).
* Placements: `LocRel.locOf_eq`, `MRel.consistent_iff`,
  `MRel.placement_iff`; `consistent_commit` (no constraint reads a
  choice, so none stands in the way of committing a `K` class).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **Normalised pointers read alike**: the same, or an unresolved
ambiguity of a `K` class with both candidates live against offset 0 of
its upper block. -/
def NRel (K : KG) (M : Mem) (p pv : Ptr) : Prop :=
  (p = pv ∧ NotK K M p ∧ PairOK K M p) ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ pv = .blk b₂ 0 s ∧ InK M K i ∧ Adj M b₁ b₂ ∧
    M.choiceOf i = none ∧ M.aliveB b₁ = true ∧ M.aliveB b₂ = true ∧ PairOK K M p

theorem notK_blk {K : KG} {M : Mem} (b : BlockId) (o : Nat) (s : PtrSub) : NotK K M (.blk b o s) :=
  fun _ _ _ _ e => by cases e

theorem notK_addr {K : KG} {M : Mem} (a : BitVec 64) : NotK K M (.addr a) :=
  fun _ _ _ _ e => by cases e

theorem pairOK_blk {K : KG} {M : Mem} (b : BlockId) (o : Nat) (s : PtrSub) : PairOK K M (.blk b o s) :=
  fun _ _ _ _ e => by cases e

theorem pairOK_addr {K : KG} {M : Mem} (a : BitVec 64) : PairOK K M (.addr a) :=
  fun _ _ _ _ e => by cases e

/-- Memory reads an ambiguity with its ghost candidates as one. -/
theorem norm_pairOK {K : KG} {M : Mem} {p : Ptr} (h : PairOK K M p) : PairOK K M (M.norm p) := by
  intro b₁ b₂ i s e
  cases p with
  | blk => cases e
  | addr => cases e
  | amb c₁ c₂ j t =>
    simp only [Mem.norm] at e
    split at e
    · cases e
    · cases e
    · split at e
      · split at e
        · cases e; exact h _ _ _ _ rfl
        · cases e
      · cases e

/-- Memory reads a pointer of no class of `K` as one. -/
theorem norm_notK {K : KG} {M : Mem} {p : Ptr} (h : NotK K M p) : NotK K M (M.norm p) := by
  intro b₁ b₂ i s e
  cases p with
  | blk => cases e
  | addr => cases e
  | amb c₁ c₂ j t =>
    simp only [Mem.norm] at e
    split at e
    · cases e
    · cases e
    · split at e
      · split at e
        · cases e; exact h _ _ _ _ rfl
        · cases e
      · cases e

section
variable {K : KG} {M V : Mem}

/-! ### Blocks: the view's are the real ones but for contents -/

theorem MRel.isLiveObject (h : MRel K M V) (x : BlockId) : V.isLiveObject x ↔ M.isLiveObject x := by
  rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;>
    simp [Mem.isLiveObject, Block.isObject, h₁, h₂]

theorem MRel.ptrAddr_eq (h : MRel K M V) (p : Ptr) : V.ptrAddr p = M.ptrAddr p := by
  cases p with
  | blk b off s =>
    rcases h.blocks b with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [Mem.ptrAddr, h₁, h₂]
  | addr a => rfl
  | amb b₁ b₂ i s =>
    rcases h.blocks b₂ with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [Mem.ptrAddr, h₁, h₂]

theorem isAlive_iff_aliveB {m : Mem} {x : BlockId} : m.isAlive x ↔ m.aliveB x = true := by
  unfold Mem.isAlive Mem.aliveB; cases m.blocks x <;> simp

/-- A class of `K` is not chosen false in `M`. -/
theorem MRel.choiceK_cases (h : MRel K M V) {i : Nat} (hk : InK M K i) :
    M.choiceOf i = none ∨ M.choiceOf i = some true := by
  have hmf := (h.choiceK i hk).2
  cases e : M.choiceOf i with
  | none => exact .inl rfl
  | some x => cases x <;> simp_all

/-! ### Normalised pointers -/

/-- An ambiguity of a `K` class, normalised in `M`, against the view's
reading, the start of its upper block, when that block is live. -/
theorem MRel.norm_ambK (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hk : InK M K i) (hadj : Adj M b₁ b₂)
    (hpo : PairOK K M (.amb b₁ b₂ i s)) (ha : M.aliveB b₂ = true) :
    NRel K M (M.norm (.amb b₁ b₂ i s)) (.blk b₂ 0 s) := by
  rcases h.choiceK_cases hk with hc | hc
  · cases ha₁ : M.aliveB b₁
    · have e : M.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by simp [Mem.norm, hc, ha, ha₁]
      rw [e]; exact .inl ⟨rfl, notK_blk _ _ _, pairOK_blk _ _ _⟩
    · right; refine ⟨b₁, b₂, i, s, ?_, rfl, hk, hadj, hc, ha₁, ha, ?_⟩
      · simp [Mem.norm, hc, ha, ha₁]
      · have e : M.norm (.amb b₁ b₂ i s) = .amb b₁ b₂ i s := by simp [Mem.norm, hc, ha, ha₁]
        rw [e]; exact hpo
  · have e : M.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by simp [Mem.norm, hc]
    rw [e]; exact .inl ⟨rfl, notK_blk _ _ _, pairOK_blk _ _ _⟩

/-- **`norm` of related pointers** (amb_ops (i)): when the view's is
live, they read alike. -/
theorem MRel.norm_rel (h : MRel K M V) {p pv : Ptr} (hl : PRel K M p pv) (hva : V.LivePtr (V.norm pv)) :
    NRel K M (M.norm p) (V.norm pv) := by
  rcases hl with ⟨rfl, hnk, hpo⟩ | ⟨b₁, b₂, i, s, rfl, hpo, hk, hadj, hpv⟩
  · cases p with
    | blk b off s => exact .inl ⟨rfl, hnk, hpo⟩
    | addr a => exact .inl ⟨rfl, hnk, hpo⟩
    | amb b₁ b₂ i s =>
      exact .inl ⟨(h.norm_amb_eq (h.choice i (hnk _ _ _ _ rfl))).symm, norm_notK hnk, norm_pairOK hpo⟩
  · have hl : V.norm pv = .blk b₂ 0 s := h.normv_K hk hpv
    rw [hl] at hva ⊢
    have ha : M.aliveB b₂ = true := by
      rw [← h.aliveB]; exact isAlive_iff_aliveB.mp hva
    exact h.norm_ambK hk hadj hpo ha

/-- Related normalised pointers are related pointers. -/
theorem NRel.prel {p pv : Ptr} (hn : NRel K M p pv) : PRel K M p pv := by
  rcases hn with ⟨rfl, hnk, hpo⟩ | ⟨b₁, b₂, i, s, rfl, rfl, hk, hadj, -, -, -, hpo⟩
  · exact .inl ⟨rfl, hnk, hpo⟩
  · exact .inr ⟨b₁, b₂, i, s, rfl, hpo, hk, hadj, .inl rfl⟩

/-! ### (iii) Addresses and liveness, (vii) truth -/

theorem NRel.ptrAddr (h : MRel K M V) {p pv : Ptr} (hn : NRel K M p pv) : M.ptrAddr p = V.ptrAddr pv := by
  rcases hn with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
  · exact (h.ptrAddr_eq p).symm
  · rw [h.ptrAddr_eq]
    simp only [Mem.ptrAddr]
    cases M.blocks b₂ with
    | none => rfl
    | some blk => simp

theorem NRel.livePtr (h : MRel K M V) {p pv : Ptr} (hn : NRel K M p pv) : M.LivePtr p ↔ V.LivePtr pv := by
  rcases hn with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
  · exact (h.livePtr p).symm
  · rw [h.livePtr]; simp [Mem.LivePtr]

theorem NRel.ptrTruth (h : MRel K M V) {p pv : Ptr} (hn : NRel K M p pv) : M.ptrTruth p = V.ptrTruth pv := by
  rcases hn with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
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
theorem MRel.ptrAddr_norm (h : MRel K M V) {p pv : Ptr} (hl : PRel K M p pv)
    (hva : V.LivePtr (V.norm pv)) : M.ptrAddr (M.norm p) = V.ptrAddr (V.norm pv) :=
  (h.norm_rel hl hva).ptrAddr h

/-- **(iii)** The real pointer is live when the view's is. -/
theorem MRel.livePtr_norm (h : MRel K M V) {p pv : Ptr} (hl : PRel K M p pv)
    (hva : V.LivePtr (V.norm pv)) : M.LivePtr (M.norm p) :=
  ((h.norm_rel hl hva).livePtr h).mpr hva

/-- **(vii)** Related pointers have the same truth value, when the view's
has one. -/
theorem MRel.ptrTruth_norm (h : MRel K M V) {p pv : Ptr} (hl : PRel K M p pv)
    (hvt : V.ptrTruth (V.norm pv) ≠ none) : M.ptrTruth (M.norm p) = V.ptrTruth (V.norm pv) :=
  (h.norm_rel hl (livePtr_of_ptrTruth hvt)).ptrTruth h

/-! ### The blocks' shape -/

/-- A real block has a view twin of the same size, liveness and kind. -/
theorem MRel.blk_fwd (h : MRel K M V) {x : BlockId} {blk : Block} (hb : M.blocks x = some blk) :
    ∃ blkv, V.blocks x = some blkv ∧ blkv.size = blk.size ∧ blkv.alive = blk.alive ∧ blkv.isObject = blk.isObject := by
  obtain ⟨cs, hv, -⟩ := h.blocks_some hb
  exact ⟨_, hv, rfl, rfl, rfl⟩

/-- A view block has a real twin of the same size, liveness and kind. -/
theorem MRel.blk_bwd (h : MRel K M V) {x : BlockId} {blkv : Block} (hb : V.blocks x = some blkv) :
    ∃ blk, M.blocks x = some blk ∧ blkv.size = blk.size ∧ blkv.alive = blk.alive ∧ blkv.isObject = blk.isObject := by
  obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
  exact ⟨blk, hb', rfl, rfl, rfl⟩

/-! ### (iv) Pointer arithmetic -/

/-- The sum of a pointer of no class of `K` is of none. -/
theorem ptrAdd_notK {m : Mem} {p r : Ptr} {k : Int} (hn : NotK K M p) (h : m.PtrAdd p k r) : NotK K M r := by
  cases h with
  | blk => exact notK_blk _ _ _
  | ambZero => exact hn
  | ambUp => exact notK_blk _ _ _
  | ambDown => exact notK_blk _ _ _

theorem ptrAdd_pairOK {m : Mem} {p r : Ptr} {k : Int} (hn : PairOK K M p) (h : m.PtrAdd p k r) : PairOK K M r := by
  cases h with
  | blk => exact pairOK_blk _ _ _
  | ambZero => exact hn
  | ambUp => exact pairOK_blk _ _ _
  | ambDown => exact pairOK_blk _ _ _

/-- **(iv), real to view**: a real `PtrAdd` of related normalised
pointers, given the view's, has a related result. -/
theorem NRel.ptrAdd (h : MRel K M V) {p pv r rv : Ptr} {k : Int} (hn : NRel K M p pv)
    (hr : M.PtrAdd p k r) (hrv : V.PtrAdd pv k rv) : PRel K M r rv := by
  rcases hn with ⟨rfl, hnk, hpo⟩ | ⟨b₁, b₂, i, s, rfl, rfl, hk, hadj, -, -, -, hpo⟩
  · refine .inl ⟨?_, ptrAdd_notK hnk hr, ptrAdd_pairOK hpo hr⟩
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
      | ambZero ha => exact .inr ⟨b₁, b₂, i, s, rfl, hpo, hk, hadj, .inl (by simp)⟩
      | ambUp hb ha hk' hle' => exact .inl ⟨by simp, notK_blk _ _ _, pairOK_blk _ _ _⟩
      | ambDown _ _ hk' => omega

/-- **(iv), view to real**: a view `PtrAdd` of related normalised
pointers has a real one, with a related result. -/
theorem NRel.ptrAdd' (h : MRel K M V) {p pv rv : Ptr} {k : Int} (hn : NRel K M p pv)
    (hrv : V.PtrAdd pv k rv) : ∃ r, M.PtrAdd p k r ∧ PRel K M r rv := by
  rcases hn with ⟨rfl, hnk, hpo⟩ | ⟨b₁, b₂, i, s, rfl, rfl, hk, hadj, -, -, ha₂, hpo⟩
  · have hr : M.PtrAdd p k rv := by
      cases hrv with
      | blk hbv hav hov hle h0 h1 =>
        obtain ⟨blk, hb, hsz, hal, hob⟩ := h.blk_bwd hbv
        exact .blk hb (hal ▸ hav) (hob ▸ hov) (hsz ▸ hle) h0 (hsz ▸ h1)
      | ambZero hav => exact .ambZero ((h.isAlive _).mp hav)
      | ambUp hbv hav hk' hle =>
        obtain ⟨blk, hb, hsz, hal, -⟩ := h.blk_bwd hbv
        exact .ambUp hb (hal ▸ hav) hk' (hsz ▸ hle)
      | ambDown hbv hav hk' hle =>
        obtain ⟨blk, hb, hsz, hal, -⟩ := h.blk_bwd hbv
        rw [hsz]; exact .ambDown hb (hal ▸ hav) hk' (hsz ▸ hle)
    exact ⟨rv, hr, .inl ⟨rfl, ptrAdd_notK hnk hr, ptrAdd_pairOK hpo hr⟩⟩
  · cases hrv with
    | blk hbv hav hov hle h0 h1 =>
      obtain ⟨blk, hb, hsz, hal, -⟩ := h.blk_bwd hbv
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨_, .ambZero (isAlive_iff_aliveB.mpr ha₂), .inr ⟨b₁, b₂, i, s, rfl, hpo, hk, hadj, .inl (by simp)⟩⟩
      · refine ⟨_, .ambUp hb (hal ▸ hav) (by omega) (by rw [← hsz]; omega), .inl ⟨by simp, notK_blk _ _ _, pairOK_blk _ _ _⟩⟩

/-! ### (vi) Pointer equality -/

/-- Related normalised pointers have related locations: the same, or an
ambiguity's against its upper block's start. -/
theorem NRel.loc {p pv : Ptr} (hn : NRel K M p pv) :
    p.loc = pv.loc ∨ ∃ b₁ b₂ i, p.loc = .amb b₁ b₂ i ∧ pv.loc = .blk b₂ 0 := by
  rcases hn with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, rfl, -⟩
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
  rcases hp with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
  · rcases hq with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
    · exact ⟨b, o₁, o₂, s₁, s₂, rfl, rfl⟩
    · cases hc
  · cases hc

theorem not_sameBlk {p q : Ptr} : (¬ SameBlk p q) ↔ ∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂) := by
  unfold SameBlk
  constructor
  · intro h b o₁ o₂ s₁ s₂ e; exact h ⟨b, o₁, o₂, s₁, s₂, e.1, e.2⟩
  · rintro h ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩; exact h b o₁ o₂ s₁ s₂ ⟨e₁, e₂⟩

/-- The address of a block pointer. -/
theorem ptrAddr_blk_off {m : Mem} {b : BlockId} {o : Nat} {s : PtrSub} {a : Nat} (h : m.ptrAddr (.blk b o s) = some a) :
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
theorem NRel.ptrEq (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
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
    rcases hp with ⟨hp, -⟩ | ⟨_, _, _, _, hc, -⟩
    · rcases hq with ⟨hq, -⟩ | ⟨_, _, _, _, hc, -⟩
      · rw [← hp, ← hq]; exact .sameBlock ((h.isAlive _).mpr ha)
      · cases hc
    · cases hc
  | known hl₁ hl₂ hnb ha₁ ha₂ =>
    by_cases hs : SameBlk pv qv
    · obtain ⟨b, o₁, o₂, s₁, s₂, e₁, e₂⟩ := hs
      subst e₁; subst e₂
      rw [hap] at ha₁; rw [haq] at ha₂
      obtain ⟨ab, hab⟩ := ptrAddr_blk_off ha₁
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
  rcases hp with ⟨hp, -⟩ | ⟨_, _, _, _, hc, -⟩
  · exact hp
  · rw [e] at hc; cases hc

/-- **(vi), view to real**: the view's outcome of comparing related
normalised pointers is a real one. -/
theorem NRel.ptrEq' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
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
        obtain ⟨ab, hab⟩ := ptrAddr_blk_off h₁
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
theorem MRel.ptrAdd_norm (h : MRel K M V) {p pv r rv : Ptr} {k : Int} (hp : PRel K M p pv)
    (hr : M.PtrAdd (M.norm p) k r) (hrv : V.PtrAdd (V.norm pv) k rv) : PRel K M r rv :=
  (h.norm_rel hp (ptrAdd_live hrv)).ptrAdd h hr hrv

/-- **(iv), view to real, as `Red.ptrAdd` applies it**. -/
theorem MRel.ptrAdd_norm' (h : MRel K M V) {p pv rv : Ptr} {k : Int} (hp : PRel K M p pv)
    (hrv : V.PtrAdd (V.norm pv) k rv) : ∃ r, M.PtrAdd (M.norm p) k r ∧ PRel K M r rv :=
  (h.norm_rel hp (ptrAdd_live hrv)).ptrAdd' h hrv

/-- **(vi), real to view, as `Red.ptrEq` applies it**: given the view's
comparison, the same outcome. -/
theorem MRel.ptrEq_norm (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
    (hex : ∃ pl, Placement M pl) {p pv q qv : Ptr} (hp : PRel K M p pv) (hq : PRel K M q qv) {r r' : Bool}
    (hv : V.PtrEq (V.norm pv) (V.norm qv) r') (he : M.PtrEq (M.norm p) (M.norm q) r) :
    V.PtrEq (V.norm pv) (V.norm qv) r :=
  (h.norm_rel hp (ptrEq_live hv).1).ptrEq h hpl hex (h.norm_rel hq (ptrEq_live hv).2) he

/-- **(vi), view to real, as `Red.ptrEq` applies it**. -/
theorem MRel.ptrEq_norm' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl)
    (hex : ∃ pl, Placement M pl) {p pv q qv : Ptr} (hp : PRel K M p pv) (hq : PRel K M q qv) {r : Bool}
    (hv : V.PtrEq (V.norm pv) (V.norm qv) r) : M.PtrEq (M.norm p) (M.norm q) r :=
  (h.norm_rel hp (ptrEq_live hv).1).ptrEq' h hpl hex (h.norm_rel hq (ptrEq_live hv).2) hv

/-! ### Choices: commits and links -/

/-- A related memory with other choices: related when the classes of
`K` are chosen true in the view and not false in `M`, and the others
alike. -/
theorem MRel.withChoice (h : MRel K M V) (f g : Nat → Option Bool)
    (hK : ∀ j, InK M K j → ({ V with ambChoice := g } : Mem).choiceOf j = some true ∧
      ({ M with ambChoice := f } : Mem).choiceOf j ≠ some false)
    (hn : ∀ j, ¬ InK M K j → ({ V with ambChoice := g } : Mem).choiceOf j = ({ M with ambChoice := f } : Mem).choiceOf j) :
    MRel K { M with ambChoice := f } { V with ambChoice := g } where
  blocks x := by
    rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, hb⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨blk, blkv, h₁, h₂, hb.mono ⟨rfl, Nat.le_refl _, fun x blk h => ⟨blk, h, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩⟩
  choiceK j hj := hK j ((InK.congr rfl).mp hj)
  choice j hj := hn j fun h' => hj ((InK.congr rfl).mpr h')
  cons := h.cons
  fresh j hj h' := h.fresh j hj ((InK.congr rfl).mp h')
  rest := by
    have e := congrArg (fun X : Mem => ({ X with ambChoice := f } : Mem)) h.rest
    simpa using e
  bounded := h.bounded
  repOff := h.repOff
  classPair := h.classPair
  repFresh := h.repFresh
  held := (h.offKeep (M' := { M with ambChoice := f })
    ⟨rfl, Nat.le_refl _, fun x blk h => ⟨blk, h, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩ rfl rfl (Nat.le_refl _)).1
  consBelow := h.consBelow

/-- A commit sets the choices of a class. -/
theorem commit_eta (m : Mem) (p : Ptr) (c : Bool) : ∃ f, m.commit p c = { m with ambChoice := f } := by
  unfold Mem.commit
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨m.ambChoice, rfl⟩
  · exact ⟨m.ambChoice, rfl⟩

theorem commit_choiceOf (m : Mem) {b₁ b₂ i : Nat} {s : PtrSub} (c : Bool) (j : Nat) :
    (m.commit (.amb b₁ b₂ i s) c).choiceOf j =
      if m.choiceOf i = none ∧ m.ambRep j = m.ambRep i then some c else m.choiceOf j := by
  unfold Mem.commit
  by_cases h : m.choiceOf i = none
  · simp only [h, true_and]
    by_cases hj : m.ambRep j = m.ambRep i <;> simp [Mem.choiceOf, hj]
  · simp [h]

/-- A class of `K` shares its representative only with classes of `K`. -/
theorem inK_of_rep {j i : Nat} (hi : InK M K i) (e : M.ambRep j = M.ambRep i) : InK M K j := by
  obtain ⟨k, hk, hk'⟩ := hi; exact ⟨k, hk, e.trans hk'⟩

/-- **A real commit of a `K` class to its upper block** keeps the
relation: the view has that choice already. -/
theorem MRel.commit_K (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hk : InK M K i) :
    MRel K (M.commit (.amb b₁ b₂ i s) true) V := by
  obtain ⟨f, e⟩ := commit_eta M (.amb b₁ b₂ i s) true
  have hV : V = { V with ambChoice := V.ambChoice } := rfl
  rw [e, hV]
  refine h.withChoice f V.ambChoice (fun j hj => ⟨(h.choiceK j hj).1, ?_⟩) (fun j hj => ?_)
  · have := commit_choiceOf M (b₁ := b₁) (b₂ := b₂) (i := i) (s := s) true j
    rw [e] at this; rw [this]
    split
    · simp
    · exact (h.choiceK j hj).2
  · have := commit_choiceOf M (b₁ := b₁) (b₂ := b₂) (i := i) (s := s) true j
    rw [e] at this; rw [this]
    have hne : ¬ (M.choiceOf i = none ∧ M.ambRep j = M.ambRep i) := fun h' => hj (inK_of_rep hk h'.2)
    simp only [hne, ↓reduceIte]; exact h.choice j hj

/-- **A commit of a class outside `K`, in both**, keeps the relation. -/
theorem MRel.commit_out (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hk : ¬ InK M K i) (c : Bool) :
    MRel K (M.commit (.amb b₁ b₂ i s) c) (V.commit (.amb b₁ b₂ i s) c) := by
  obtain ⟨f, e⟩ := commit_eta M (.amb b₁ b₂ i s) c
  obtain ⟨g, ev⟩ := commit_eta V (.amb b₁ b₂ i s) c
  have hM := commit_choiceOf M (b₁ := b₁) (b₂ := b₂) (i := i) (s := s) c
  have hV := commit_choiceOf V (b₁ := b₁) (b₂ := b₂) (i := i) (s := s) c
  rw [e] at hM; rw [ev] at hV
  rw [e, ev]
  have hi := h.choice i hk
  refine h.withChoice f g (fun j hj => ?_) (fun j hj => ?_)
  · have hne : ¬ (M.ambRep j = M.ambRep i) := fun e' => by
      obtain ⟨k, hk', hk''⟩ := hj; exact hk ⟨k, hk', e'.symm.trans hk''⟩
    have hnv : ¬ (V.ambRep j = V.ambRep i) := fun e' => hne ((h.repOff i j hk).mpr e'.symm).symm
    have hne' : ¬ (M.choiceOf i = none ∧ M.ambRep j = M.ambRep i) := fun h' => hne h'.2
    have hne'' : ¬ (V.choiceOf i = none ∧ V.ambRep j = V.ambRep i) := fun h' => hnv h'.2
    rw [hM, hV]; simp only [hne', hne'', ↓reduceIte]
    exact h.choiceK j hj
  · rw [hM, hV, hi, h.choice j hj]
    simp only [(h.repOff j i hj).symm]

theorem Adj.congrB {M' : Mem} (hb : M'.blocks = M.blocks) {b₁ b₂ : BlockId} (h : Adj M b₁ b₂) : Adj M' b₁ b₂ := by
  unfold Adj at h ⊢; rw [hb]; exact h

theorem PairOK.congrN {M' : Mem} (hn : M'.ambNext = M.ambNext) (hb : M'.blocks = M.blocks) {p : Ptr}
    (h : PairOK K M p) : PairOK K M' p := by
  intro b₁ b₂ i s e; rw [hn]; unfold AdjP; rw [hb]; exact h b₁ b₂ i s e

theorem PRel.congrK {M' : Mem} (hK : ∀ i, InK M K i ↔ InK M' K i) (hb : M'.blocks = M.blocks)
    (hn : M'.ambNext = M.ambNext) {p pv : Ptr} (h : PRel K M p pv) : PRel K M' p pv := by
  rcases h with ⟨h, hnk, hp⟩ | ⟨b₁, b₂, i, s, h₁, hp, hk, ha, h₂⟩
  · exact .inl ⟨h, fun b₁ b₂ i s e hi => hnk b₁ b₂ i s e ((hK i).mpr hi), hp.congrN hn hb⟩
  · exact .inr ⟨b₁, b₂, i, s, h₁, hp.congrN hn hb, (hK i).mp hk, ha.congrB hb, h₂⟩

theorem BlkRel.congrK {M' : Mem} (hK : ∀ i, InK M K i ↔ InK M' K i) (hb : M'.blocks = M.blocks)
    (hn : M'.ambNext = M.ambNext) {blk blkv : Block} (h : BlkRel K M blk blkv) : BlkRel K M' blk blkv := by
  obtain ⟨cs, h₁, h₂, h₃⟩ := h
  refine ⟨cs, h₁, fun j => (h₂ j).imp fun h => ?_, fun off ho => ?_⟩
  · rcases h with h | ⟨p, pv, k, e₁, e₂, hp⟩
    · exact .inl h
    · exact .inr ⟨p, pv, k, e₁, e₂, hp.congrK hK hb hn⟩
  · rcases h₃ off ho with h | ⟨p, pv, e₁, e₂, hp⟩
    · exact .inl h
    · exact .inr ⟨p, pv, e₁, e₂, hp.congrK hK hb hn⟩

/-- Linking two classes outside `K` leaves `K`'s classes as they were. -/
theorem inK_link {i j : Nat} (hi : ¬ InK M K i) (hj : ¬ InK M K j) (x : Nat) :
    InK (M.link i j) K x ↔ InK M K x := by
  have hk : ∀ k ∈ K.cls, M.ambRep k ≠ M.ambRep j := fun k hk e => hj ⟨k, hk, e.symm⟩
  simp only [InK, Mem.link]
  constructor
  · rintro ⟨k, hkK, e⟩
    simp only [hk k hkK, ↓reduceIte] at e
    split at e
    · exact absurd ⟨k, hkK, e⟩ hi
    · exact ⟨k, hkK, e⟩
  · rintro ⟨k, hkK, e⟩
    refine ⟨k, hkK, ?_⟩
    have h₂ : M.ambRep x ≠ M.ambRep j := by rw [e]; exact hk k hkK
    simp only [hk k hkK, h₂, ↓reduceIte]; exact e

/-- **Linking two classes outside `K`, in both**, keeps the relation:
`i` and `j` issued with the same candidates. -/
theorem MRel.link_out (h : MRel K M V) {i j : Nat} (hi : ¬ InK M K i) (hj : ¬ InK M K j)
    (hil : i < M.ambNext) (hjl : j < M.ambNext) (hij : K.pair i = K.pair j) :
    MRel K (M.link i j) (V.link i j) := by
  have hlk := inK_link (K := K) hi hj
  have hji : ¬ InK M K j := hj
  refine {
    blocks := fun x => ?_
    choiceK := fun x hx => ?_
    choice := fun x hx => ?_
    cons := h.cons
    fresh := fun x hx h' => h.fresh x hx ((hlk x).mp h')
    rest := ?_
    bounded := h.bounded
    repOff := fun x y hx => ?_
    classPair := fun x y hx hy e => ?_
    repFresh := fun k hk x hxk => ?_
    held := fun b₁ b₂ x s ha => let ⟨pv, hp⟩ := h.held b₁ b₂ x s ha; ⟨pv, hp.congrK (fun y => (hlk y).symm) rfl rfl⟩
    consBelow := h.consBelow }
  · rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, hb⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨blk, blkv, h₁, h₂, hb.congrK (fun y => (hlk y).symm) rfl rfl⟩
  · have hx' := (hlk x).mp hx
    have hne : M.ambRep x ≠ M.ambRep j := fun e => hj (inK_of_rep hx' e.symm)
    have hnv : V.ambRep x ≠ V.ambRep j := fun e => hne ((h.repOff j x hj).mpr e.symm).symm
    have := h.choiceK x hx'
    simpa [Mem.choiceOf, Mem.link, hne, hnv] using this
  · have hx' : ¬ InK M K x := fun h' => hx ((hlk x).mpr h')
    have ci := h.choice i hi
    have cx := h.choice x hx'
    simp only [Mem.choiceOf] at ci cx
    simp only [Mem.choiceOf, Mem.link, (h.repOff x j hx').symm]
    split
    · exact ci
    · exact cx
  · have e := congrArg (fun X : Mem => ({ X with ambRep := (M.link i j).ambRep } : Mem)) h.rest
    simpa [Mem.link] using e
  · have hx' : ¬ InK M K x := fun h' => hx ((hlk x).mpr h')
    have e1 := h.repOff x j hx'
    have e2 := h.repOff j y hj
    have e3 := h.repOff i y hi
    have e4 := h.repOff x i hx'
    have e5 := h.repOff x y hx'
    simp only [Mem.link]
    by_cases a : M.ambRep x = M.ambRep j <;> by_cases b : M.ambRep y = M.ambRep j
    · have a' := e1.mp a; have b' := (e2.mp b.symm).symm
      simp [a, b, a', b']
    · have a' := e1.mp a; have b' : ¬ V.ambRep y = V.ambRep j := fun h' => b ((e2.mpr h'.symm).symm)
      simp only [a, b, a', b', ↓reduceIte]; exact e3
    · have a' : ¬ V.ambRep x = V.ambRep j := fun h' => a (e1.mpr h')
      have b' := (e2.mp b.symm).symm
      simp only [a, b, a', b', ↓reduceIte]; exact e4
    · have a' : ¬ V.ambRep x = V.ambRep j := fun h' => a (e1.mpr h')
      have b' : ¬ V.ambRep y = V.ambRep j := fun h' => b ((e2.mpr h'.symm).symm)
      simp only [a, b, a', b', ↓reduceIte]; exact e5
  · have hx' : x < M.ambNext := hx
    have hy' : y < M.ambNext := hy
    simp only [Mem.link] at e
    by_cases a : M.ambRep x = M.ambRep j <;> by_cases b : M.ambRep y = M.ambRep j <;>
      simp only [a, b, ↓reduceIte] at e
    · exact (h.classPair x j hx' hjl a).trans (h.classPair y j hy' hjl b).symm
    · exact (h.classPair x j hx' hjl a).trans (hij.symm.trans (h.classPair i y hil hy' e))
    · exact (h.classPair x i hx' hil e).trans (hij.trans (h.classPair y j hy' hjl b).symm)
    · exact h.classPair x y hx' hy' e
  · have hk' : M.ambNext ≤ k := hk
    have hjk : j ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hjl hk')
    have hik : i ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hil hk')
    have hkj : M.ambRep k ≠ M.ambRep j := fun e => h.repFresh k hk' j hjk e.symm
    simp only [Mem.link, hkj, ↓reduceIte]
    split
    · exact h.repFresh k hk' i hik
    · exact h.repFresh k hk' x hxk

/-! ### Links touching `K` -/

/-- `x` is in one of the two classes a link `i j` merges. -/
def LinkS (M : Mem) (i j x : Nat) : Prop := M.ambRep x = M.ambRep i ∨ M.ambRep x = M.ambRep j

theorem link_rep_S {M : Mem} {i j x : Nat} (hx : LinkS M i j x) : (M.link i j).ambRep x = M.ambRep i := by
  simp only [Mem.link]; split
  · rfl
  · rcases hx with e | e
    · exact e
    · contradiction

theorem link_rep_nS {M : Mem} {i j x : Nat} (hx : ¬ LinkS M i j x) : (M.link i j).ambRep x = M.ambRep x := by
  simp only [Mem.link]; split
  · exact absurd (.inr ‹_›) hx
  · rfl

theorem link_rep_eq {M : Mem} {i j x y : Nat} :
    (M.link i j).ambRep x = (M.link i j).ambRep y ↔
      (LinkS M i j x ∧ LinkS M i j y) ∨ (¬ LinkS M i j x ∧ ¬ LinkS M i j y ∧ M.ambRep x = M.ambRep y) := by
  by_cases hx : LinkS M i j x <;> by_cases hy : LinkS M i j y
  · simp [link_rep_S hx, link_rep_S hy, hx, hy]
  · rw [link_rep_S hx, link_rep_nS hy]
    constructor
    · intro e; exact absurd (.inl e.symm) hy
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h hy
      · exact absurd hx h
  · rw [link_rep_nS hx, link_rep_S hy]
    constructor
    · intro e; exact absurd (.inl e) hx
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩)
      · exact absurd h hx
      · exact absurd hy h
  · rw [link_rep_nS hx, link_rep_nS hy]
    constructor
    · intro e; exact .inr ⟨hx, hy, e⟩
    · rintro (⟨h, -⟩ | ⟨-, -, e⟩)
      · exact absurd h hx
      · exact e

/-- After a link with a class of `K`, `K`'s classes are the old ones and
the two merged ones. -/
theorem inK_link_K {i j : Nat} (hij : InK M K i ∨ InK M K j) (x : Nat) :
    InK (M.link i j) K x ↔ InK M K x ∨ LinkS M i j x := by
  have hroot : ∃ k ∈ K.cls, LinkS M i j k := by
    rcases hij with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
    · exact ⟨k, hk, .inl e.symm⟩
    · exact ⟨k, hk, .inr e.symm⟩
  constructor
  · rintro ⟨k, hk, e⟩
    rcases link_rep_eq.mp e with ⟨hx, -⟩ | ⟨-, -, e'⟩
    · exact .inr hx
    · exact .inl ⟨k, hk, e'⟩
  · rintro (⟨k, hk, e⟩ | hx)
    · by_cases hx : LinkS M i j x
      · obtain ⟨k₀, hk₀, hs⟩ := hroot
        exact ⟨k₀, hk₀, link_rep_eq.mpr (.inl ⟨hx, hs⟩)⟩
      · have hks : ¬ LinkS M i j k := fun h' => hx (by
          rcases h' with e' | e'
          · exact .inl (e.trans e')
          · exact .inr (e.trans e'))
        exact ⟨k, hk, link_rep_eq.mpr (.inr ⟨hx, hks, e⟩)⟩
    · obtain ⟨k₀, hk₀, hs⟩ := hroot
      exact ⟨k₀, hk₀, link_rep_eq.mpr (.inl ⟨hx, hs⟩)⟩

/-- A link keeps the ghost's agreement within classes, for identifiers
issued with the same candidates. -/
theorem MRel.classPair_link (h : MRel K M V) {i j : Nat} (hil : i < M.ambNext) (hjl : j < M.ambNext)
    (hij : K.pair i = K.pair j) :
    ∀ x y, x < (M.link i j).ambNext → y < (M.link i j).ambNext → (M.link i j).ambRep x = (M.link i j).ambRep y →
      K.pair x = K.pair y := by
  intro x y hx hy e
  have hx' : x < M.ambNext := hx
  have hy' : y < M.ambNext := hy
  have pS : ∀ z, z < M.ambNext → LinkS M i j z → K.pair z = K.pair i := fun z hz hs => by
    rcases hs with e' | e'
    · exact h.classPair z i hz hil e'
    · exact (h.classPair z j hz hjl e').trans hij.symm
  rcases link_rep_eq.mp e with ⟨sx, sy⟩ | ⟨-, -, e'⟩
  · exact (pS x hx' sx).trans (pS y hy' sy).symm
  · exact h.classPair x y hx' hy' e'

theorem MRel.repFresh_link (h : MRel K M V) {i j : Nat} (hil : i < M.ambNext) (hjl : j < M.ambNext) :
    ∀ k, (M.link i j).ambNext ≤ k → ∀ x, x ≠ k → (M.link i j).ambRep x ≠ (M.link i j).ambRep k := by
  intro k hk x hxk
  have hk' : M.ambNext ≤ k := hk
  have hks : ¬ LinkS M i j k := by
    rintro (e | e)
    · exact h.repFresh k hk' i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hil hk')) e.symm
    · exact h.repFresh k hk' j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjl hk')) e.symm
  intro e
  rcases link_rep_eq.mp e with ⟨-, hk₂⟩ | ⟨-, -, e'⟩
  · exact hks hk₂
  · exact h.repFresh k hk' x hxk e'

/-- **A link of a class of `K` with an ambiguity `n` outside it** of the
same candidates: what was related stays related, `n`'s class now
read as of `K`. -/
theorem PRel.link_K (h : MRel K M V) {i j n : Nat} {b₁ b₂ : BlockId} (hij : InK M K i ∨ InK M K j)
    (hn : n < M.ambNext) (hnp : K.pair n = (b₁, b₂)) (hadj : Adj M b₁ b₂)
    (hS : ∀ x, LinkS M i j x → InK M K x ∨ M.ambRep x = M.ambRep n) {p pv : Ptr} (hp : PRel K M p pv) :
    PRel K (M.link i j) p pv := by
  have hlk := inK_link_K (K := K) hij
  rcases hp with ⟨rfl, hnk, hpo⟩ | ⟨c₁, c₂, x, s, rfl, hpo, hk, ha, hpv⟩
  · cases p with
    | amb c₁ c₂ x s =>
      by_cases hs : LinkS M i j x
      · rcases hS x hs with hk | e
        · exact absurd hk (hnk _ _ _ _ rfl)
        · obtain ⟨hxl, hxp, -⟩ := hpo _ _ _ _ rfl
          have e₂ : (c₁, c₂) = (b₁, b₂) := hxp.symm.trans ((h.classPair x n hxl hn e).trans hnp)
          cases e₂
          exact .inr ⟨b₁, b₂, x, s, rfl, hpo, (hlk x).mpr (.inr hs), hadj, .inr rfl⟩
      · exact .inl ⟨rfl, fun _ _ _ _ e hk' => by
          cases e; rcases (hlk x).mp hk' with hk'' | hs'
          · exact hnk _ _ _ _ rfl hk''
          · exact hs hs', hpo⟩
    | blk => exact .inl ⟨rfl, notK_blk _ _ _, pairOK_blk _ _ _⟩
    | addr => exact .inl ⟨rfl, notK_addr _, pairOK_addr _⟩
  · exact .inr ⟨c₁, c₂, x, s, rfl, hpo, (hlk x).mpr (.inl hk), ha, hpv⟩

theorem BlkRel.link_K (h : MRel K M V) {i j n : Nat} {b₁ b₂ : BlockId} (hij : InK M K i ∨ InK M K j)
    (hn : n < M.ambNext) (hnp : K.pair n = (b₁, b₂)) (hadj : Adj M b₁ b₂)
    (hS : ∀ x, LinkS M i j x → InK M K x ∨ M.ambRep x = M.ambRep n) {blk blkv : Block}
    (hb : BlkRel K M blk blkv) : BlkRel K (M.link i j) blk blkv := by
  obtain ⟨cs, h₁, h₂, h₃⟩ := hb
  refine ⟨cs, h₁, fun j' => (h₂ j').imp fun h' => ?_, fun off ho => ?_⟩
  · rcases h' with h' | ⟨p, pv, k, e₁, e₂, hp⟩
    · exact .inl h'
    · exact .inr ⟨p, pv, k, e₁, e₂, hp.link_K h hij hn hnp hadj hS⟩
  · rcases h₃ off ho with h' | ⟨p, pv, e₁, e₂, hp⟩
    · exact .inl h'
    · exact .inr ⟨p, pv, e₁, e₂, hp.link_K h hij hn hnp hadj hS⟩

/-- **A real link of a class of `K` with an unchosen ambiguity `n`
outside it**, of the same candidates, against the view's commit of `n`
to its upper block (`SameObj.secondAmb`, `SameObj.ambSecond`). -/
theorem MRel.link_K (h : MRel K M V) {i j n : Nat} {b₁ b₂ : BlockId} {s : PtrSub}
    (hkn : (InK M K i ∧ n = j) ∨ (InK M K j ∧ n = i)) (hnk : ¬ InK M K n) (hcn : M.choiceOf n = none)
    (hil : i < M.ambNext) (hjl : j < M.ambNext) (hpij : K.pair i = K.pair j)
    (hnp : K.pair n = (b₁, b₂)) (hadj : Adj M b₁ b₂) :
    MRel K (M.link i j) (V.commit (.amb b₁ b₂ n s) true) := by
  have hij : InK M K i ∨ InK M K j := by
    rcases hkn with ⟨h', -⟩ | ⟨h', -⟩
    · exact .inl h'
    · exact .inr h'
  have hn : n < M.ambNext := by rcases hkn with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hS : ∀ x, LinkS M i j x → InK M K x ∨ M.ambRep x = M.ambRep n := by
    intro x hx
    rcases hkn with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> rcases hx with e | e
    · exact .inl (inK_of_rep hk e)
    · exact .inr e
    · exact .inr e
    · exact .inl (inK_of_rep hk e)
  have hSn : LinkS M i j n := by
    rcases hkn with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr rfl
    · exact .inl rfl
  have hlk := inK_link_K (K := K) hij
  have hvn : V.choiceOf n = none := (h.choice n hnk).trans hcn
  have hVc : ∀ x, (V.commit (.amb b₁ b₂ n s) true).choiceOf x =
      if V.ambRep x = V.ambRep n then some true else V.choiceOf x := fun x => by
    rw [commit_choiceOf]; simp [hvn]
  -- the choice in `M.link i j` of a merged class: `i`'s
  have hMS : ∀ x, LinkS M i j x → (M.link i j).choiceOf x = M.choiceOf i := fun x hx => by
    simp only [Mem.choiceOf, link_rep_S hx]; rfl
  have hMn : ∀ x, ¬ LinkS M i j x → (M.link i j).choiceOf x = M.choiceOf x := fun x hx => by
    simp only [Mem.choiceOf, link_rep_nS hx]; rfl
  have hci : M.choiceOf i ≠ some false := by
    rcases hkn with ⟨hk, -⟩ | ⟨-, rfl⟩
    · exact (h.choiceK i hk).2
    · rw [hcn]; simp
  refine {
    blocks := fun x => ?_
    choiceK := fun x hx => ?_
    choice := fun x hx => ?_
    cons := ?_
    fresh := fun x hx h' => ?_
    rest := ?_
    bounded := h.bounded
    repOff := fun x y hx => ?_
    classPair := h.classPair_link hil hjl hpij
    repFresh := h.repFresh_link hil hjl
    held := fun b₁ b₂ x s ha => let ⟨pv, hp⟩ := h.held b₁ b₂ x s ha; ⟨pv, hp.link_K h hij hn hnp hadj hS⟩
    consBelow := h.consBelow }
  · rw [PtrTo.commit_blocks]
    rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, hb⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨blk, blkv, h₁, h₂, hb.link_K h hij hn hnp hadj hS⟩
  · rw [hVc]
    refine ⟨?_, ?_⟩
    · split
      · rfl
      · rename_i hne
        rcases (hlk x).mp hx with hk | hs
        · exact (h.choiceK x hk).1
        · rcases hS x hs with hk | e
          · exact (h.choiceK x hk).1
          · exact absurd ((h.repOff n x hnk).mp e.symm).symm hne
    · by_cases hs : LinkS M i j x
      · rw [hMS x hs]; exact hci
      · rw [hMn x hs]
        rcases (hlk x).mp hx with hk | hs'
        · exact (h.choiceK x hk).2
        · exact absurd hs' hs
  · have hx' : ¬ InK M K x ∧ ¬ LinkS M i j x := ⟨fun h' => hx ((hlk x).mpr (.inl h')), fun h' => hx ((hlk x).mpr (.inr h'))⟩
    have hxn : ¬ V.ambRep x = V.ambRep n := fun e => hx'.2 (by
      rcases hkn with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr ((h.repOff x _ hx'.1).mpr e)
      · exact .inl ((h.repOff x _ hx'.1).mpr e))
    rw [hVc, hMn x hx'.2]; simp only [hxn, ↓reduceIte]; exact h.choice x hx'.1
  · rw [commit_constraints]; exact h.cons
  · rcases (hlk x).mp h' with hk | hs
    · exact h.fresh x hx hk
    · have hx' : M.ambNext ≤ x := hx
      rcases hs with e | e
      · exact h.repFresh x hx' i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hil hx')) e.symm
      · exact h.repFresh x hx' j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hjl hx')) e.symm
  · have e := congrArg (fun X : Mem => ({ X with ambRep := (M.link i j).ambRep } : Mem)) h.rest
    simp only [Mem.commit, hvn, ↓reduceIte]
    simpa [Mem.link] using e
  · have hx' : ¬ InK M K x ∧ ¬ LinkS M i j x := ⟨fun h' => hx ((hlk x).mpr (.inl h')), fun h' => hx ((hlk x).mpr (.inr h'))⟩
    rw [commit_ambRep]
    constructor
    · intro e
      rcases link_rep_eq.mp e with ⟨hs, -⟩ | ⟨-, -, e'⟩
      · exact absurd hs hx'.2
      · exact (h.repOff x y hx'.1).mp e'
    · intro e
      have e' := (h.repOff x y hx'.1).mpr e
      have hy : ¬ LinkS M i j y := fun hy => hx'.2 (by
        rcases hy with e'' | e''
        · exact .inl (e'.trans e'')
        · exact .inr (e'.trans e''))
      exact link_rep_eq.mpr (.inr ⟨hx'.2, hy, e'⟩)

/-- **A real link of two classes of `K`**: the view has both chosen
already. -/
theorem MRel.link_KK (h : MRel K M V) {i j : Nat} (hi : InK M K i) (hj : InK M K j)
    (hil : i < M.ambNext) (hjl : j < M.ambNext) (hpij : K.pair i = K.pair j) :
    MRel K (M.link i j) V := by
  have hlk := inK_link_K (K := K) (j := j) (.inl hi)
  have hSK : ∀ x, LinkS M i j x → InK M K x := fun x hx => by
    rcases hx with e | e
    · exact inK_of_rep hi e
    · exact inK_of_rep hj e
  have hlk' : ∀ x, InK (M.link i j) K x ↔ InK M K x := fun x =>
    ⟨fun h' => ((hlk x).mp h').elim id (hSK x), fun h' => (hlk x).mpr (.inl h')⟩
  have hMS : ∀ x, LinkS M i j x → (M.link i j).choiceOf x = M.choiceOf i := fun x hx => by
    simp only [Mem.choiceOf, link_rep_S hx]; rfl
  have hMn : ∀ x, ¬ LinkS M i j x → (M.link i j).choiceOf x = M.choiceOf x := fun x hx => by
    simp only [Mem.choiceOf, link_rep_nS hx]; rfl
  refine {
    blocks := fun x => ?_
    choiceK := fun x hx => ?_
    choice := fun x hx => ?_
    cons := h.cons
    fresh := fun x hx h' => h.fresh x hx ((hlk' x).mp h')
    rest := ?_
    bounded := h.bounded
    repOff := fun x y hx => ?_
    classPair := h.classPair_link hil hjl hpij
    repFresh := h.repFresh_link hil hjl
    held := fun b₁ b₂ x s ha => let ⟨pv, hp⟩ := h.held b₁ b₂ x s ha; ⟨pv, hp.congrK (fun y => (hlk' y).symm) rfl rfl⟩
    consBelow := h.consBelow }
  · rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, hb⟩
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨blk, blkv, h₁, h₂, hb.congrK (fun y => (hlk' y).symm) rfl rfl⟩
  · have hx' := (hlk' x).mp hx
    refine ⟨(h.choiceK x hx').1, ?_⟩
    by_cases hs : LinkS M i j x
    · rw [hMS x hs]; exact (h.choiceK i hi).2
    · rw [hMn x hs]; exact (h.choiceK x hx').2
  · have hx' : ¬ InK M K x := fun h' => hx ((hlk' x).mpr h')
    have hs : ¬ LinkS M i j x := fun h' => hx' (hSK x h')
    rw [hMn x hs]; exact h.choice x hx'
  · have e := congrArg (fun X : Mem => ({ X with ambRep := (M.link i j).ambRep } : Mem)) h.rest
    simpa [Mem.link] using e
  · have hx' : ¬ InK M K x := fun h' => hx ((hlk' x).mpr h')
    have hs : ¬ LinkS M i j x := fun h' => hx' (hSK x h')
    constructor
    · intro e
      rcases link_rep_eq.mp e with ⟨hs', -⟩ | ⟨-, -, e'⟩
      · exact absurd hs' hs
      · exact (h.repOff x y hx').mp e'
    · intro e
      have e' := (h.repOff x y hx').mpr e
      have hy : ¬ LinkS M i j y := fun hy => hs (by
        rcases hy with e'' | e''
        · exact .inl (e'.trans e'')
        · exact .inr (e'.trans e''))
      exact link_rep_eq.mpr (.inr ⟨hs, hy, e'⟩)

/-! ### (v) Relational comparison and subtraction -/

/-- An ambiguity the view still reads as one is of a class outside `K`,
with no choice. -/
theorem MRel.vnorm_amb (h : MRel K M V) {x : Ptr} {b₁ b₂ i : Nat} {s : PtrSub} (e : V.norm x = .amb b₁ b₂ i s) :
    ¬ InK M K i ∧ V.choiceOf i = none := by
  have hc : V.choiceOf i = none := by
    cases x with
    | blk => cases e
    | addr => cases e
    | amb c₁ c₂ j t =>
      simp only [Mem.norm] at e
      split at e
      · cases e
      · cases e
      · rename_i hn
        split at e
        · split at e
          · cases e; exact hn
          · cases e
        · cases e
  exact ⟨fun hk => (by rw [(h.choiceK i hk).1] at hc; cases hc), hc⟩


theorem livePtr_of_normAmb {m : Mem} {x : Ptr} {b₁ b₂ i : Nat} {s : PtrSub} (e : m.norm x = .amb b₁ b₂ i s) :
    m.LivePtr (m.norm x) := by
  rw [e]; exact isAlive_iff_aliveB.mpr (norm_amb_alive e)

theorem isAlive_of_liveObject {m : Mem} {b : BlockId} (h : m.isLiveObject b) : m.isAlive b :=
  let ⟨blk, hb, ha, _⟩ := h; ⟨blk, hb, ha⟩

/-- Both operands of a relational comparison, as memory reads them, are live. -/
theorem sameObj_live {m m' : Mem} {x y : Ptr} {bk : BlockId} {o₁ o₂ : Nat}
    (h : m.SameObj (m.norm x) (m.norm y) m' bk o₁ o₂) : m.LivePtr (m.norm x) ∧ m.LivePtr (m.norm y) := by
  generalize ex : m.norm x = p at h
  generalize ey : m.norm y = q at h
  have ax : ∀ {b₁ b₂ i s}, p = .amb b₁ b₂ i s → m.LivePtr p := fun e => ex ▸ livePtr_of_normAmb (ex.trans e)
  have ay : ∀ {b₁ b₂ i s}, q = .amb b₁ b₂ i s → m.LivePtr q := fun e => ey ▸ livePtr_of_normAmb (ey.trans e)
  cases h with
  | blk hl => exact ⟨isAlive_of_liveObject hl, isAlive_of_liveObject hl⟩
  | ambFirst hl => exact ⟨ax rfl, isAlive_of_liveObject hl⟩
  | ambSecond hl => exact ⟨ax rfl, isAlive_of_liveObject hl⟩
  | firstAmb hl => exact ⟨isAlive_of_liveObject hl, ay rfl⟩
  | secondAmb hl => exact ⟨isAlive_of_liveObject hl, ay rfl⟩
  | ambSame hl => exact ⟨ax rfl, ay rfl⟩
  | ambLink => exact ⟨ax rfl, ay rfl⟩
  | ambUpLow => exact ⟨ax rfl, ay rfl⟩
  | ambLowUp => exact ⟨ax rfl, ay rfl⟩

theorem InK.commit {m : Mem} {p : Ptr} {c : Bool} {j : Nat} : InK (m.commit p c) K j ↔ InK m K j :=
  InK.congr (commit_ambRep m p c)

/-- **(v), real to view**: a real relational comparison (or difference)
of related pointers, given the view's, is the view's with the same
block and offsets, and the memories after them are related. A real
link (`SameObj.ambLink`) touching `K` is the view's commit of the other
ambiguity to its upper block (`MRel.link_K`, `MRel.link_KK`). -/
theorem MRel.sameObj_norm (h : MRel K M V) {p pv q qv : Ptr} (hp : PRel K M p pv) (hq : PRel K M q qv)
    {V₀ : Mem} {bk₀ : BlockId} {o₁₀ o₂₀ : Nat} (hv : V.SameObj (V.norm pv) (V.norm qv) V₀ bk₀ o₁₀ o₂₀)
    {M' : Mem} {bk : BlockId} {o₁ o₂ : Nat} (hr : M.SameObj (M.norm p) (M.norm q) M' bk o₁ o₂) :
    ∃ V', V.SameObj (V.norm pv) (V.norm qv) V' bk o₁ o₂ ∧ MRel K M' V' := by
  have np := h.norm_rel hp (sameObj_live hv).1
  have nq := h.norm_rel hq (sameObj_live hv).2
  have vp := fun {b₁ b₂ i s} (e : V.norm pv = .amb b₁ b₂ i s) => h.vnorm_amb e
  have vq := fun {b₁ b₂ i s} (e : V.norm qv = .amb b₁ b₂ i s) => h.vnorm_amb e
  generalize V.norm pv = Pv at np hv vp ⊢
  generalize V.norm qv = Qv at nq hv vq ⊢
  generalize M.norm p = P at np hr
  generalize M.norm q = Q at nq hr
  have hbs := h.blockSize
  cases hr with
  | blk hl =>
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
      · exact ⟨V, .blk ((h.isLiveObject _).mpr hl), h⟩
      · cases hc
    · cases hc
  | @ambFirst b₁ b₂ i o s₁ s₂ hl =>
    rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
    · rcases np with ⟨rfl, hnk, -⟩ | ⟨_, _, _, _, hc, rfl, hk, hadj, -⟩
      · refine ⟨_, ?_, h.commit_out (hnk _ _ _ _ rfl) false⟩
        rw [← hbs]; exact .ambFirst ((h.isLiveObject _).mpr hl)
      · cases hc; cases hv; exact absurd rfl hadj.1
    · cases hc
  | @ambSecond b₁ b₂ i o s₁ s₂ hl =>
    rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
    · rcases np with ⟨rfl, hnk, -⟩ | ⟨_, _, _, _, hc, rfl, hk, hadj, -⟩
      · exact ⟨_, .ambSecond ((h.isLiveObject _).mpr hl), h.commit_out (hnk _ _ _ _ rfl) true⟩
      · cases hc; exact ⟨V, .blk ((h.isLiveObject _).mpr hl), h.commit_K hk⟩
    · cases hc
  | @firstAmb b₁ b₂ i o s₁ s₂ hl =>
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
    · rcases nq with ⟨rfl, hnk, -⟩ | ⟨_, _, _, _, hc, rfl, hk, hadj, -⟩
      · refine ⟨_, ?_, h.commit_out (hnk _ _ _ _ rfl) false⟩
        rw [← hbs]; exact .firstAmb ((h.isLiveObject _).mpr hl)
      · cases hc; cases hv; exact absurd rfl hadj.1
    · cases hc
  | @secondAmb b₁ b₂ i o s₁ s₂ hl =>
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, -⟩
    · rcases nq with ⟨rfl, hnk, -⟩ | ⟨_, _, _, _, hc, rfl, hk, hadj, -⟩
      · exact ⟨_, .secondAmb ((h.isLiveObject _).mpr hl), h.commit_out (hnk _ _ _ _ rfl) true⟩
      · cases hc; exact ⟨V, .blk ((h.isLiveObject _).mpr hl), h.commit_K hk⟩
    · cases hc
  | @ambSame b₁ b₂ i s₁ s₂ hl =>
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, hc, rfl, hkp, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, hc, rfl, hkq, -⟩
      · exact ⟨V, .ambSame ((h.isLiveObject _).mpr hl), h⟩
      · cases hc; exact absurd hkq (hnp _ _ _ _ rfl)
    · cases hc
      rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, hc, rfl, -⟩
      · exact absurd hkp (hnq _ _ _ _ rfl)
      · cases hc; exact ⟨V, .blk ((h.isLiveObject _).mpr hl), h⟩
  | @ambLink b₁ b₂ i j s₁ s₂ hij hci hcj hl =>
    rcases np with ⟨rfl, hnp, hpp⟩ | ⟨_, _, _, _, hc, rfl, hkp, hadjp, -, -, -, hpp⟩
    · obtain ⟨hil, hpi, -⟩ := hpp _ _ _ _ rfl
      have hni := hnp _ _ _ _ rfl
      rcases nq with ⟨rfl, hnq, hpq⟩ | ⟨_, _, _, _, hc, rfl, hkq, hadjq, -, -, -, hpq⟩
      · obtain ⟨hjl, hpj, -⟩ := hpq _ _ _ _ rfl
        have hnj := hnq _ _ _ _ rfl
        exact ⟨_, .ambLink hij (vp rfl).2 (vq rfl).2 ((h.isLiveObject _).mpr hl),
          h.link_out hni hnj hil hjl (hpi.trans hpj.symm)⟩
      · cases hc
        obtain ⟨hjl, hpj, -⟩ := hpq _ _ _ _ rfl
        exact ⟨_, .ambSecond ((h.isLiveObject _).mpr hl),
          h.link_K (.inr ⟨hkq, rfl⟩) hni hci hil hjl (hpi.trans hpj.symm) hpi hadjq⟩
    · cases hc
      obtain ⟨hil, hpi, -⟩ := hpp _ _ _ _ rfl
      rcases nq with ⟨rfl, hnq, hpq⟩ | ⟨_, _, _, _, hc, rfl, hkq, -, -, -, -, hpq⟩
      · obtain ⟨hjl, hpj, -⟩ := hpq _ _ _ _ rfl
        have hnj := hnq _ _ _ _ rfl
        exact ⟨_, .secondAmb ((h.isLiveObject _).mpr hl),
          h.link_K (.inl ⟨hkp, rfl⟩) hnj hcj hil hjl (hpi.trans hpj.symm) hpj hadjp⟩
      · cases hc
        obtain ⟨hjl, hpj, -⟩ := hpq _ _ _ _ rfl
        exact ⟨V, .blk ((h.isLiveObject _).mpr hl), h.link_KK hkp hkq hil hjl (hpi.trans hpj.symm)⟩
  | @ambUpLow a b c i j s₁ s₂ hac hci hcj hrep hl =>
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, hc, rfl, hkp, hadjp, -⟩
    · rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, hc, rfl, hkq, hadjq, -⟩
      · refine ⟨_, ?_, (h.commit_out (hnp _ _ _ _ rfl) true).commit_out
          (fun hk => hnq _ _ _ _ rfl (InK.commit.mp hk)) false⟩
        rw [← hbs]
        exact .ambUpLow hac (vp rfl).2 (vq rfl).2 (fun e => hrep ((h.repOff i j (hnp _ _ _ _ rfl)).mpr e)) ((h.isLiveObject _).mpr hl)
      · cases hc; cases hv with
        | ambFirst => exact absurd rfl hac
        | ambSecond => exact absurd rfl hadjq.1
    · cases hc
      rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, hc, rfl, hkq, hadjq, -⟩
      · refine ⟨_, ?_, (h.commit_K hkp).commit_out (fun hk => hnq _ _ _ _ rfl (InK.commit.mp hk)) false⟩
        rw [← hbs]; exact .firstAmb ((h.isLiveObject _).mpr hl)
      · cases hc; cases hv; exact absurd rfl hadjq.1
  | @ambLowUp a b c i j s₁ s₂ hac hci hcj hrep hl =>
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, hc, rfl, hkp, hadjp, -⟩
    · rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, hc, rfl, hkq, hadjq, -⟩
      · refine ⟨_, ?_, (h.commit_out (hnp _ _ _ _ rfl) false).commit_out
          (fun hk => hnq _ _ _ _ rfl (InK.commit.mp hk)) true⟩
        rw [← hbs]
        exact .ambLowUp hac (vq rfl).2 (vp rfl).2 (fun e => hrep ((h.repOff j i (hnp _ _ _ _ rfl)).mpr e.symm).symm) ((h.isLiveObject _).mpr hl)
      · cases hc
        refine ⟨_, ?_, (h.commit_out (hnp _ _ _ _ rfl) false).commit_K (InK.commit.mpr hkq)⟩
        rw [← hbs]; exact .ambFirst ((h.isLiveObject _).mpr hl)
    · cases hc
      rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, hc, rfl, hkq, hadjq, -⟩
      · cases hv with
        | firstAmb => exact absurd rfl hac
        | secondAmb => exact absurd rfl hadjp.1
      · cases hc; cases hv; exact absurd rfl hadjp.1

/-- **(v), view to real**: given that the real comparison is defined, the
view's is a real one, with the same block and offsets, and the memories
after them are related. Premises: the real pointers' ambiguities have
distinct candidates, and a real link is of classes outside `K`. -/
theorem MRel.sameObj_norm' (h : MRel K M V) {p pv q qv : Ptr} (hp : PRel K M p pv) (hq : PRel K M q qv)
    (hdist : ∀ x b₁ b₂ i s, (x = M.norm p ∨ x = M.norm q) → x = .amb b₁ b₂ i s → b₁ ≠ b₂)
    (hlink : ∀ b₁ b₂ i j s₁ s₂, M.norm p = .amb b₁ b₂ i s₁ → M.norm q = .amb b₁ b₂ j s₂ → i ≠ j →
      ¬ InK M K i ∧ ¬ InK M K j)
    {M₀ : Mem} {bk₀ : BlockId} {o₁₀ o₂₀ : Nat} (hreal : M.SameObj (M.norm p) (M.norm q) M₀ bk₀ o₁₀ o₂₀)
    {V' : Mem} {bk : BlockId} {o₁ o₂ : Nat} (hv : V.SameObj (V.norm pv) (V.norm qv) V' bk o₁ o₂) :
    ∃ M', M.SameObj (M.norm p) (M.norm q) M' bk o₁ o₂ ∧ MRel K M' V' := by
  have np := h.norm_rel hp (sameObj_live hv).1
  have nq := h.norm_rel hq (sameObj_live hv).2
  have vp := fun {b₁ b₂ i s} (e : V.norm pv = .amb b₁ b₂ i s) => h.vnorm_amb e
  have vq := fun {b₁ b₂ i s} (e : V.norm qv = .amb b₁ b₂ i s) => h.vnorm_amb e
  have dp := fun {b₁ b₂ i s} (e : M.norm p = .amb b₁ b₂ i s) => hdist _ b₁ b₂ i s (.inl rfl) e
  have dq := fun {b₁ b₂ i s} (e : M.norm q = .amb b₁ b₂ i s) => hdist _ b₁ b₂ i s (.inr rfl) e
  generalize V.norm pv = Pv at np hv vp ⊢
  generalize V.norm qv = Qv at nq hv vq ⊢
  generalize M.norm p = P at np hreal hlink dp ⊢
  generalize M.norm q = Q at nq hreal hlink dq ⊢
  have hbs := h.blockSize
  -- an unchosen ambiguity of a class outside `K` the view reads as one: no choice in `M` either
  have hcn : ∀ {i}, ¬ InK M K i → V.choiceOf i = none → M.choiceOf i = none := fun hk hc =>
    (h.choice _ hk).symm.trans hc
  cases hv with
  | @blk b o₁ o₂ s₁ s₂ hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases np with ⟨rfl, -⟩ | ⟨b₁, _, i, _, rfl, hc, hkp, hadjp, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨b₁', _, j, _, rfl, hc', hkq, hadjq, -⟩
      · exact ⟨M, .blk hl', h⟩
      · cases hc'; exact ⟨_, .secondAmb hl', h.commit_K hkq⟩
    · cases hc
      rcases nq with ⟨rfl, -⟩ | ⟨b₁', _, j, _, rfl, hc', hkq, hadjq, -⟩
      · exact ⟨_, .ambSecond hl', h.commit_K hkp⟩
      · cases hc'
        cases hreal with
        | ambSame => exact ⟨M, .ambSame hl', h⟩
        | ambLink hij => exact absurd hkp (hlink _ _ _ _ _ _ rfl rfl hij).1
        | ambUpLow => exact absurd rfl hadjq.1
        | ambLowUp => exact absurd rfl hadjp.1
  | @ambFirst b₁ b₂ i o s₁ s₂ hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · obtain ⟨hni, hvc⟩ := vp rfl
      rcases nq with ⟨rfl, -⟩ | ⟨a, _, j, _, rfl, hc', hkq, hadjq, hcj, -⟩
      · refine ⟨_, ?_, h.commit_out hni false⟩
        rw [hbs]; exact .ambFirst hl'
      · cases hc'
        by_cases hab : a = b₂
        · subst hab
          cases hreal with
          | ambSame => exact absurd rfl (dp rfl)
          | ambLink => exact absurd rfl hadjq.1
          | ambUpLow hac => exact absurd rfl hac
          | ambLowUp hac => exact absurd rfl hac
        · have hrep : M.ambRep j ≠ M.ambRep i := fun e => hni (inK_of_rep hkq e.symm)
          refine ⟨(M.commit (.amb bk b₂ i s₁) false).commit (.amb a bk j s₂) true, ?_, ?_⟩
          · rw [hbs]; exact .ambLowUp hab hcj (hcn hni hvc) hrep hl'
          · exact (h.commit_out hni false).commit_K (InK.commit.mpr hkq)
    · cases hc
  | @ambSecond b₁ b₂ i o s₁ s₂ hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · obtain ⟨hni, hvc⟩ := vp rfl
      rcases nq with ⟨rfl, -⟩ | ⟨a, _, j, _, rfl, hc', hkq, hadjq, hcj, -⟩
      · exact ⟨_, .ambSecond hl', h.commit_out hni true⟩
      · cases hc'
        cases hreal with
        | ambSame => exact absurd hkq (hnp _ _ _ _ rfl)
        | ambLink hij => exact absurd hkq (hlink _ _ _ _ _ _ rfl rfl hij).2
        | ambUpLow => exact absurd rfl hadjq.1
        | ambLowUp => exact absurd rfl (dp rfl)
    · cases hc
  | @firstAmb b₁ b₂ i o s₁ s₂ hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · obtain ⟨hni, hvc⟩ := vq rfl
      rcases np with ⟨rfl, -⟩ | ⟨a, _, j, _, rfl, hc', hkp, hadjp, hcj, -⟩
      · refine ⟨_, ?_, h.commit_out hni false⟩
        rw [hbs]; exact .firstAmb hl'
      · cases hc'
        by_cases hab : a = b₂
        · subst hab
          cases hreal with
          | ambSame => exact absurd rfl (dq rfl)
          | ambLink => exact absurd rfl hadjp.1
          | ambUpLow hac => exact absurd rfl hac
          | ambLowUp hac => exact absurd rfl hac
        · have hrep : M.ambRep j ≠ M.ambRep i := fun e => hni (inK_of_rep hkp e.symm)
          refine ⟨(M.commit (.amb a bk j s₁) true).commit (.amb bk b₂ i s₂) false, ?_, ?_⟩
          · rw [hbs]; exact .ambUpLow hab hcj (hcn hni hvc) hrep hl'
          · exact (h.commit_K hkp).commit_out (fun hk => hni (InK.commit.mp hk)) false
    · cases hc
  | @secondAmb b₁ b₂ i o s₁ s₂ hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · obtain ⟨hni, hvc⟩ := vq rfl
      rcases np with ⟨rfl, -⟩ | ⟨a, _, j, _, rfl, hc', hkp, hadjp, hcj, -⟩
      · exact ⟨_, .secondAmb hl', h.commit_out hni true⟩
      · cases hc'
        cases hreal with
        | ambSame => exact absurd hkp (hnq _ _ _ _ rfl)
        | ambLink hij => exact absurd hkp (hlink _ _ _ _ _ _ rfl rfl hij).1
        | ambUpLow => exact absurd rfl (dq rfl)
        | ambLowUp => exact absurd rfl hadjp.1
    · cases hc
  | @ambSame b₁ b₂ i s₁ s₂ hl =>
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, hc, -⟩
      · exact ⟨M, .ambSame ((h.isLiveObject _).mp hl), h⟩
      · cases hc
    · cases hc
  | @ambLink b₁ b₂ i j s₁ s₂ hij hci hcj hl =>
    rcases np with ⟨rfl, hnp, hpp⟩ | ⟨_, _, _, _, -, hc, -⟩
    · rcases nq with ⟨rfl, hnq, hpq⟩ | ⟨_, _, _, _, -, hc, -⟩
      · have hni := hnp _ _ _ _ rfl; have hnj := hnq _ _ _ _ rfl
        obtain ⟨hil, hpi, -⟩ := hpp _ _ _ _ rfl
        obtain ⟨hjl, hpj, -⟩ := hpq _ _ _ _ rfl
        exact ⟨_, .ambLink hij (hcn hni hci) (hcn hnj hcj) ((h.isLiveObject _).mp hl),
          h.link_out hni hnj hil hjl (hpi.trans hpj.symm)⟩
      · cases hc
    · cases hc
  | @ambUpLow a b c i j s₁ s₂ hac hci hcj hrep hl =>
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, -, hc, -⟩
      · have hni := hnp _ _ _ _ rfl; have hnj := hnq _ _ _ _ rfl
        refine ⟨_, ?_, (h.commit_out hni true).commit_out (fun hk => hnj (InK.commit.mp hk)) false⟩
        rw [hbs]
        exact .ambUpLow hac (hcn hni hci) (hcn hnj hcj) (fun e => hrep ((h.repOff i j hni).mp e))
          ((h.isLiveObject _).mp hl)
      · cases hc
    · cases hc
  | @ambLowUp a b c i j s₁ s₂ hac hci hcj hrep hl =>
    rcases np with ⟨rfl, hnp, -⟩ | ⟨_, _, _, _, -, hc, -⟩
    · rcases nq with ⟨rfl, hnq, -⟩ | ⟨_, _, _, _, -, hc, -⟩
      · have hnj := hnp _ _ _ _ rfl; have hni := hnq _ _ _ _ rfl
        refine ⟨_, ?_, (h.commit_out hnj false).commit_out (fun hk => hni (InK.commit.mp hk)) true⟩
        rw [hbs]
        exact .ambLowUp hac (hcn hni hci) (hcn hnj hcj) (fun e => hrep ((h.repOff i j hni).mp e))
          ((h.isLiveObject _).mp hl)
      · cases hc
    · cases hc

/-! ### (vi) `observe`, and placements -/

/-- **A recorded location of a related normalised pointer** is an
ambiguity related as a pointer would be, of any subobject. -/
theorem NRel.amb_loc {p pv : Ptr} (hn : NRel K M p pv) {b₁ b₂ i : Nat} (e : p.loc = .amb b₁ b₂ i) (s : PtrSub) :
    ∃ pv', PRel K M (.amb b₁ b₂ i s) pv' := by
  cases p with
  | blk => cases e
  | addr => cases e
  | amb c₁ c₂ x s₀ =>
    simp only [Ptr.loc, Loc.amb.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rcases hn with ⟨-, hnk, hpo⟩ | ⟨_, _, _, _, e', -, hk, ha, -, -, -, hpo⟩
    · exact ⟨_, .inl ⟨rfl, fun _ _ _ _ e'' => hnk _ _ _ s₀ (by cases e''; rfl),
        fun _ _ _ _ e'' => hpo _ _ _ s₀ (by cases e''; rfl)⟩⟩
    · cases e'
      exact ⟨_, .inr ⟨_, _, _, s, rfl, fun _ _ _ _ e'' => hpo _ _ _ s₀ (by cases e''; rfl), hk, ha, .inr rfl⟩⟩

/-- The candidates of an ambiguity related as a pointer are allocated. -/
theorem MRel.below_of_prel (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} {pv : Ptr}
    (hp : PRel K M (.amb b₁ b₂ i s) pv) : b₁ < M.next ∧ b₂ < M.next := by
  have hpo : PairOK K M (.amb b₁ b₂ i s) := by
    rcases hp with ⟨-, -, hpo⟩ | ⟨_, _, _, _, -, hpo, -⟩ <;> exact hpo
  obtain ⟨-, blk₁, blk₂, -, h₁, h₂, -⟩ := (hpo _ _ _ _ rfl).2.2
  refine ⟨Nat.lt_of_not_le fun hle => ?_, Nat.lt_of_not_le fun hle => ?_⟩
  · rw [h.bounded _ hle] at h₁; cases h₁
  · rw [h.bounded _ hle] at h₂; cases h₂

/-- **(vi), the observation**: recording related outcomes keeps the
relation. -/
theorem MRel.observe (h : MRel K M V) {p pv q qv : Ptr} (hp : NRel K M p pv) (hq : NRel K M q qv) (r : Bool) :
    MRel K (M.observe p q r) (V.observe pv qv r) where
  blocks := h.blocks
  choiceK := h.choiceK
  choice := h.choice
  cons := .cons ⟨hp.loc, hq.loc, rfl⟩ h.cons
  fresh := h.fresh
  rest := by
    have e := congrArg (fun X : Mem => ({ X with constraints := ⟨p.loc, q.loc, r⟩ :: M.constraints } : Mem)) h.rest
    simpa [Mem.observe] using e
  bounded := h.bounded
  repOff := h.repOff
  classPair := h.classPair
  repFresh := h.repFresh
  held b₁ b₂ i s ha := by
    rcases ha with ⟨c, hc, hn, hcp⟩ | he
    · rcases List.mem_cons.mp hc with rfl | hc
      · rcases hcp with e | e
        · exact hp.amb_loc e s
        · exact hq.amb_loc e s
      · exact h.held b₁ b₂ i s (.inl ⟨c, hc, hn, hcp⟩)
    · exact h.held b₁ b₂ i s (.inr he)
  consBelow c hc b₁ b₂ i hcp := by
    rcases List.mem_cons.mp hc with rfl | hc
    · rcases hcp with e | e
      · obtain ⟨pv', hp'⟩ := hp.amb_loc e .whole
        exact h.below_of_prel hp'
      · obtain ⟨pv', hp'⟩ := hq.amb_loc e .whole
        exact h.below_of_prel hp'
    · exact h.consBelow c hc b₁ b₂ i hcp

/-- **(vi), as `Red.ptrEq` records it**. -/
theorem MRel.observe_norm (h : MRel K M V) {p pv q qv : Ptr} (hp : PRel K M p pv) (hq : PRel K M q qv)
    {r' : Bool} (hv : V.PtrEq (V.norm pv) (V.norm qv) r') (r : Bool) :
    MRel K (M.observe (M.norm p) (M.norm q) r) (V.observe (V.norm pv) (V.norm qv) r) :=
  h.observe (h.norm_rel hp (ptrEq_live hv).1) (h.norm_rel hq (ptrEq_live hv).2) r

/-- **Related locations are placed alike**: `locOf` reads an ambiguity
as its upper block's start. -/
theorem LocRel.locOf_eq {l lv : Loc} (h : LocRel l lv) (pl : BlockId → Nat) : locOf pl l = locOf pl lv := by
  rcases h with rfl | ⟨b₁, b₂, i, rfl, rfl⟩
  · rfl
  · simp [Mem.locOf]

theorem ConsRel.forall_iff {cs csv : List PlaceCon} (h : ConsRel cs csv) (pl : BlockId → Nat) :
    (∀ c ∈ cs, decide (locOf pl c.p = locOf pl c.q) = c.eq) ↔
      (∀ c ∈ csv, decide (locOf pl c.p = locOf pl c.q) = c.eq) := by
  induction h with
  | nil => simp
  | cons hc _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := hc
    simp only [List.mem_cons, forall_eq_or_imp, h₁.locOf_eq, h₂.locOf_eq, h₃]
    exact and_congr Iff.rfl ih

theorem MRel.consistent_iff (h : MRel K M V) (pl : BlockId → Nat) : Consistent M pl ↔ Consistent V pl := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b blkv hb => ?_, fun b b' blkv blkv' hne hb hb' ho ho' => ?_, (h.cons.forall_iff pl).mp h3⟩
    · obtain ⟨blk, cs, hb₁, rfl, -⟩ := h.blocks_some' hb; exact h1 b blk hb₁
    · obtain ⟨blk, cs, hb₁, rfl, -⟩ := h.blocks_some' hb
      obtain ⟨blk', cs', hb₂, rfl, -⟩ := h.blocks_some' hb'
      exact h2 b b' blk blk' hne hb₁ hb₂ ho ho'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' ho ho' => ?_, (h.cons.forall_iff pl).mpr h3⟩
    · obtain ⟨cs, hv, -⟩ := h.blocks_some hb; have := h1 b _ hv; exact this
    · obtain ⟨cs, hv, -⟩ := h.blocks_some hb
      obtain ⟨cs', hv', -⟩ := h.blocks_some hb'
      have := h2 b b' _ _ hne hv hv' ho ho'; exact this

theorem MRel.bounded_iff (h : MRel K M V) (pl : BlockId → Nat) : Bounded M pl ↔ Bounded V pl := by
  constructor
  · intro hb b blkv hv
    obtain ⟨blk, cs, hb₁, rfl, -⟩ := h.blocks_some' hv; exact hb b blk hb₁
  · intro hb b blk hm
    obtain ⟨cs, hv, -⟩ := h.blocks_some hm; have := hb b _ hv; exact this

/-- **Placements of a real memory are its view's** (the premise `hpl` of
the access and comparison lemmas). -/
theorem MRel.placement_iff (h : MRel K M V) (pl : BlockId → Nat) : Placement M pl ↔ Placement V pl := by
  unfold Mem.Placement
  simp only [h.consistent_iff, h.bounded_iff]

/-- A commit leaves placements as they were: no constraint reads a
choice, so none stands in the way of committing a class of `K`. -/
theorem consistent_commit (m : Mem) (p : Ptr) (c : Bool) (pl : BlockId → Nat) :
    Consistent (m.commit p c) pl ↔ Consistent m pl := by
  obtain ⟨f, e⟩ := commit_eta m p c
  rw [e]; rfl


/-- Related memories have the same placements, for any `K`. -/
theorem plIff (K : KG) : PlIff K := fun _ _ h pl => h.placement_iff pl

end

end VerifiedCC.Logic.VCG
