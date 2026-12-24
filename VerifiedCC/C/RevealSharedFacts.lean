import VerifiedCCSpec.C.Step

/-!
# Facts about resolving shared dead fragments

`Mem.RevealShared` (part C2b of the indeterminate-read fix,
docs/design/CHOICE-ORACLE.md, section 10) at a memory that is already
resolved (`Mem.SharedResolved`) leaves it unchanged, and a memory with no
shared fragment, or no shared block, is resolved. The semantics tests
use these to give the handovers' resolutions. Not trusted.
-/

namespace VerifiedCC.C.Mem

/-- No address chosen leaves the memory as it is (`Mem.withAddrs`, #1132). -/
@[simp] theorem withAddrs_none (m : Mem) : m.withAddrs (fun _ => none) = m := by
  have h : (fun b => (m.blocks b).map fun blk => { blk with addr := blk.addr <|> none }) = m.blocks := by
    funext b; cases m.blocks b <;> simp
  simp only [Mem.withAddrs, h]

/-- No address chosen could be a placement wherever the memory has a
consistent one (`Mem.ShapeAddrs`, #1132). -/
theorem shapeAddrs_none {m : Mem} (h : ∃ pl, m.Consistent pl) : m.ShapeAddrs (fun _ => none) := by
  obtain ⟨pl, hc⟩ := h
  exact ⟨pl, hc, fun _ _ h => by cases h⟩

/-- Whether addresses could be a placement does not depend on `extCalls`. -/
@[simp] theorem shapeAddrs_extCalls (m : Mem) (d) (f) :
    Mem.ShapeAddrs { m with extCalls := d } f ↔ m.ShapeAddrs f := Iff.rfl

/-- Choosing addresses leaves every pointer's normalisation (`Mem.norm`)
alone. -/
@[simp] theorem norm_withAddrs (m : Mem) (f) (p : Ptr) : (m.withAddrs f).norm p = m.norm p := by
  have hs : ∀ b, (m.withAddrs f).blockSize b = m.blockSize b := fun b => by
    simp only [Mem.blockSize, Mem.withAddrs]; cases m.blocks b <;> rfl
  have ha : ∀ b, (m.withAddrs f).aliveB b = m.aliveB b := fun b => by
    simp only [Mem.aliveB, Mem.withAddrs]; cases m.blocks b <;> rfl
  cases p with
  | amb b₁ b₂ i => simp only [Mem.norm, hs, ha]; rfl
  | _ => rfl

/-- Choosing addresses leaves every block's liveness alone. -/
@[simp] theorem isAlive_withAddrs (m : Mem) (f) (b : BlockId) : (m.withAddrs f).isAlive b ↔ m.isAlive b := by
  simp only [Mem.isAlive, Mem.withAddrs]
  cases m.blocks b <;> simp

/-- Choosing addresses leaves every live-pointer check alone. -/
@[simp] theorem livePtr_withAddrs (m : Mem) (f) (p : Ptr) : (m.withAddrs f).LivePtr p ↔ m.LivePtr p := by
  cases p <;> simp [Mem.LivePtr]

/-- Choosing addresses commutes with freeing: a death touches no
address. -/
theorem withAddrs_freeAll (m : Mem) (f) (bs : List BlockId) :
    (m.withAddrs f).freeAll bs = (m.freeAll bs).withAddrs f := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    simp only [Mem.freeAll]
    cases hb : m.blocks b with
    | none =>
      have : (m.withAddrs f).blocks b = none := by simp [Mem.withAddrs, hb]
      rw [this]; exact ih m
    | some blk =>
      have : (m.withAddrs f).blocks b = some { blk with addr := blk.addr <|> f b } := by simp [Mem.withAddrs, hb]
      rw [this, ← ih]
      congr 1
      simp only [Mem.free, Mem.update, Mem.withAddrs]
      congr 2
      funext b'
      by_cases h : b' = b <;> simp [h]

/-- A resolved memory resolves only to itself: no step of
`RevealShared` can place a block. -/
theorem RevealShared.eq_of_resolved {m m' : Mem} (hr : m.RevealShared m') (h : m.SharedResolved) : m' = m := by
  induction hr with
  | done => rfl
  | @step m m₁ m₂ p hf hd _ ih =>
    have e : m₁ = m := by
      generalize hq : m.norm p = q at hd
      cases hd with
      | known => rfl
      | none => rfl
      | other => rfl
      | @fresh b off sb blk a hb hal hna _ =>
        have := h p hf b off sb blk hq hb
        rw [hna] at this; cases this
    subst e; exact ih h
  | @live m m₁ m₂ p b off sb a hf hq hv _ ih =>
    have e : m₁ = m := by
      cases hv with
      | known => rfl
      | @fresh blk _ hb _ hna _ =>
        have := h p hf b off sb blk hq hb
        rw [hna] at this; cases this
    subst e; exact ih h

/-- A memory whose shared bytes hold no fragment is resolved. -/
theorem sharedResolved_of_noFrag {m : Mem} (h : ∀ p, ¬ m.SharedFrag p) : m.SharedResolved :=
  fun p hp => absurd hp (h p)

/-- A memory with no shared block is resolved. -/
theorem sharedResolved_of_noShared {m : Mem} (h : ∀ b blk, m.blocks b = some blk → blk.shared = false) :
    m.SharedResolved :=
  sharedResolved_of_noFrag fun _ ⟨_, b, blk, _, _, ⟨hb, _, _, hs, _⟩, _⟩ => by
    rw [h b blk hb] at hs; cases hs

/-- Revealing a dead block's address keeps every live block. -/
theorem RevealDead.blocks_live {m m' : Mem} {q : Ptr} (h : RevealDead m q m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) : m'.blocks b = some blk := by
  cases h with
  | @fresh b₀ _ _ blk₀ _ hb₀ hal₀ =>
    have hne : b ≠ b₀ := by rintro rfl; rw [hb] at hb₀; cases hb₀; rw [hal] at hal₀; cases hal₀
    simp only [update, if_neg hne]; exact hb
  | _ => exact hb

/-- Revealing a live block's address keeps every block that has one, and
every dead block. -/
theorem Reveal.blocks_keep {m m' : Mem} {b₀ : BlockId} {a : Nat} (h : Reveal m b₀ m' a) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.addr.isSome = true ∨ blk.alive = false) : m'.blocks b = some blk := by
  cases h with
  | known => exact hb
  | @fresh blk₀ _ hb₀ hal₀ hna₀ _ =>
    have hne : b ≠ b₀ := by
      rintro rfl; rw [hb] at hb₀; cases hb₀
      rcases hk with hk | hk
      · rw [hna₀] at hk; cases hk
      · rw [hal₀] at hk; cases hk
    simp only [update, if_neg hne]; exact hb

/-- Revealing a live block's address changes no block but in its
address. -/
theorem Reveal.blocks_addr {m m' : Mem} {b₀ : BlockId} {a : Nat} (h : Reveal m b₀ m' a) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : ∃ ad, m'.blocks b = some { blk with addr := ad } ∧
      (blk.addr.isSome = true → ad = blk.addr) := by
  cases h with
  | known => exact ⟨blk.addr, by simpa using hb, fun _ => rfl⟩
  | @fresh blk₀ _ hb₀ _ hna₀ _ =>
    by_cases hbe : b = b₀
    · subst hbe; rw [hb] at hb₀; cases hb₀
      exact ⟨some a, by simp [update], fun h => by rw [hna₀] at h; cases h⟩
    · exact ⟨blk.addr, by simp only [update, if_neg hbe]; simpa using hb, fun _ => rfl⟩

/-- Resolving the shared fragments keeps every live block that has an
address (a live one without may be placed, `RevealShared.live`), and
every dead block's liveness and contents. -/
theorem RevealShared.blocks_live {m m' : Mem} (h : m.RevealShared m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : blk.addr.isSome = true) : m'.blocks b = some blk := by
  induction h with
  | done => exact hb
  | step _ hd _ ih => exact ih (hd.blocks_live hb hal)
  | live _ _ hv _ ih => exact ih (hv.blocks_keep hb (.inl ha))

/-- Resolving the shared fragments changes no block but in its address,
and keeps an address a block has. -/
theorem RevealShared.blocks_addr {m m' : Mem} (h : m.RevealShared m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : ∃ ad, m'.blocks b = some { blk with addr := ad } ∧
      (blk.addr.isSome = true → ad = blk.addr) := by
  induction h generalizing blk with
  | done => exact ⟨blk.addr, by simpa using hb, fun _ => rfl⟩
  | @step m m₁ m₂ p _ hd _ ih =>
    have : ∃ ad, m₁.blocks b = some { blk with addr := ad } ∧ (blk.addr.isSome = true → ad = blk.addr) := by
      generalize m.norm p = q at hd
      cases hd with
      | @fresh b₀ _ _ blk₀ a₀ hb₀ _ hna₀ _ =>
        by_cases hbe : b = b₀
        · subst hbe; rw [hb] at hb₀; cases hb₀
          exact ⟨some a₀, by simp [update], fun h => by rw [hna₀] at h; cases h⟩
        · exact ⟨blk.addr, by simp only [update, if_neg hbe]; simpa using hb, fun _ => rfl⟩
      | _ => exact ⟨blk.addr, by simpa using hb, fun _ => rfl⟩
    obtain ⟨ad, h₁, hk⟩ := this
    obtain ⟨ad', h₂, hk'⟩ := ih h₁
    refine ⟨ad', by simpa using h₂, fun hs => ?_⟩
    rw [hk' (by rw [hk hs]; exact hs), hk hs]
  | live _ _ hv _ ih =>
    obtain ⟨ad, h₁, hk⟩ := hv.blocks_addr hb
    obtain ⟨ad', h₂, hk'⟩ := ih h₁
    refine ⟨ad', by simpa using h₂, fun hs => ?_⟩
    rw [hk' (by rw [hk hs]; exact hs), hk hs]

/-- The resolution of a resolved memory: itself. -/
theorem revealShared_self {m : Mem} (h : m.SharedResolved) : m.RevealShared m := .done h

end VerifiedCC.C.Mem

namespace VerifiedCC.C

/-- In a memory with a consistent placement, a preparation is its own
shape, with no address chosen (`ExtPrepShape`, #1132). -/
theorem ExtPrep.shape {L : Linked} {u : Nat} {m : Mem} {ts : List LeanCFrontend.Ast.CType} {vs : List Val}
    (hc : ∃ pl, m.Consistent pl) (h : ExtPrep L u m ts vs) : ExtPrepShape L u m ts vs := by
  obtain ⟨m₁, abis, m₂, -, h1, h2, h3, -⟩ := h
  exact ⟨fun _ => none, m₁, abis, m₂, Mem.shapeAddrs_none hc, by rwa [Mem.withAddrs_none], h2, h3⟩

/-- A conversion at `m` is one at `m` with no address chosen. -/
theorem ToAbiRet.withAddrs_none {L : Linked} {cs es} {m m₁ : Mem} {t v r}
    (h : ToAbiRet L cs es m t v m₁ r) : ToAbiRet L cs es (m.withAddrs fun _ => none) t v m₁ r := by
  rwa [Mem.withAddrs_none]

end VerifiedCC.C
