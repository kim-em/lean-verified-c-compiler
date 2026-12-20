/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Place

/-!
# Stack-slot placements

A placement `pl` of `m` whose live blocks lie below `X` (`Below`) lets
a call place its parameter at `X`: no live block overlaps it, and dead
ones never overlap a block born now (`Clocked`). Stores, frees and
these allocations keep the placement (`consistent_setMem`, `consistent_storeMem`,
`consistent_free`, `consistent_allocAt`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-- Every block that died, died before the current clock. -/
def Clocked (m : Mem) : Prop := ∀ b blk d, m.blocks b = some blk → blk.died = some d → d < m.clock

/-- The live blocks of `m` lie below `X` in `pl`. -/
def Below (m : Mem) (pl : BlockId → Nat) (X : Nat) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.died = none → pl b + blk.size ≤ X

/-- The blocks a pointer names are below `N`. -/
def PtrBelow (N : Nat) : Ptr → Prop
  | .blk b _ => b < N
  | .addr _ => True
  | .amb b₁ b₂ _ => b₁ < N ∧ b₂ < N

/-- The recorded comparisons name only blocks below `N`. -/
def ConsBelow (m : Mem) (N : Nat) : Prop := ∀ c ∈ m.constraints, PtrBelow N c.p ∧ PtrBelow N c.q

theorem PtrBelow.mono {N N' : Nat} {p : Ptr} (h : PtrBelow N p) (hle : N ≤ N') : PtrBelow N' p := by
  cases p with
  | blk b _ => exact Nat.lt_of_lt_of_le h hle
  | addr => trivial
  | amb b₁ b₂ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩

theorem ConsBelow.mono {m : Mem} {N N' : Nat} (h : ConsBelow m N) (hle : N ≤ N') : ConsBelow m N' :=
  fun c hc => ⟨(h c hc).1.mono hle, (h c hc).2.mono hle⟩

theorem locOf_upd {N nb x : Nat} {pl : BlockId → Nat} {p : Ptr} (h : PtrBelow N p) (hN : N ≤ nb) :
    locOf (fun b => if b = nb then x else pl b) p = locOf pl p := by
  cases p with
  | blk b off => simp only [PtrBelow] at h; simp [locOf, show b ≠ nb by bomega]
  | addr a => rfl
  | amb b₁ b₂ i => simp only [PtrBelow] at h; simp [locOf, show b₂ ≠ nb by bomega]

theorem consistent_update {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk blk' : Block} (hc : Consistent m pl)
    (hb : m.blocks b = some blk) (hs : blk'.size = blk.size) (ha : blk'.align = blk.align) (hd : blk'.addr = blk.addr)
    (hbo : blk'.born = blk.born) (hdi : blk'.died = blk.died) : Consistent (m.update b blk') pl := by
  have hfit : blk'.Fits ↔ blk.Fits := by simp [Block.Fits, hs, ha, hd]
  have hov : ∀ x, (lifetimesOverlap blk' x ↔ lifetimesOverlap blk x) ∧ (lifetimesOverlap x blk' ↔ lifetimesOverlap x blk) := by
    intro x; simp [lifetimesOverlap, hbo, hdi]
  refine ⟨fun b₁ blk₁ h => ?_, fun b₁ b₂ blk₁ blk₂ hne h₁ h₂ ho ho' => ?_, hc.2.2⟩
  · simp only [Mem.update] at h
    split at h
    · subst b₁; cases h; obtain ⟨h1, h2, h3, h4⟩ := hc.1 b blk hb
      exact ⟨ha ▸ h1, h2, hfit.mpr h3, fun a hx => h4 a (hd ▸ hx)⟩
    · exact hc.1 b₁ blk₁ h
  · simp only [Mem.update] at h₁ h₂
    split at h₁ <;> split at h₂
    · subst_vars; exact absurd rfl hne
    · subst b₁; cases h₁; rw [hs]
      exact hc.2.1 _ _ _ _ hne hb h₂ ((hov _).1.mp ho) ((hov _).2.mp ho')
    · subst b₂; cases h₂; rw [hs]
      exact hc.2.1 _ _ _ _ hne h₁ hb ((hov _).2.mp ho) ((hov _).1.mp ho')
    · exact hc.2.1 _ _ _ _ hne h₁ h₂ ho ho'

theorem consistent_setMem {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) (b : BlockId) (off : Nat)
    (bs : List AByte) : Consistent (setMem m b off bs) pl := by
  unfold setMem
  split
  · rename_i blk hb; exact consistent_update hc hb rfl rfl rfl rfl rfl
  · exact hc

theorem consistent_storeMem {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) (b : BlockId) (n : Nat) (v : Int) :
    Consistent (storeMem m b n v) pl := consistent_setMem hc _ _ _

theorem consistent_free {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hdn : blk.died = none) : Consistent (m.free b blk) pl := by
  have hu : Consistent (m.update b { blk with alive := false, died := some m.clock }) pl := by
    refine ⟨fun b₁ blk₁ h => ?_, fun b₁ b₂ blk₁ blk₂ hne h₁ h₂ ho ho' => ?_, hc.2.2⟩
    · simp only [Mem.update] at h
      split at h
      · subst b₁; cases h; exact hc.1 b blk hb
      · exact hc.1 b₁ blk₁ h
    · simp only [Mem.update] at h₁ h₂
      split at h₁ <;> split at h₂
      · subst_vars; exact absurd rfl hne
      · subst b₁; cases h₁
        exact hc.2.1 _ _ blk _ hne hb h₂ (by simpa [lifetimesOverlap] using ho) (by simp [lifetimesOverlap, hdn])
      · subst b₂; cases h₂
        exact hc.2.1 _ _ _ blk hne h₁ hb (by simp [lifetimesOverlap, hdn]) (by simpa [lifetimesOverlap] using ho')
      · exact hc.2.1 _ _ _ _ hne h₁ h₂ ho ho'
  exact ⟨hu.1, hu.2.1, hu.2.2⟩

/-- The placement `pl`, with the next block at `X`. -/
def plAt (m : Mem) (pl : BlockId → Nat) (X : Nat) : BlockId → Nat := fun b => if b = m.next then X else pl b

/-- **An allocation at `X`**, above the live blocks. -/
theorem consistent_allocAt {m : Mem} {pl : BlockId → Nat} {X N : Nat} {size align : Nat} {ty : DeclTy} {vr : List (Nat × Nat)}
    {k : BlockKind} {o : Owner} {rl : Bool} (hc : Consistent m pl) (hf : Mem.Fresh m) (hcl : Clocked m)
    (hbl : Below m pl X) (hcons : ConsBelow m N) (hN : N ≤ m.next) (hX : X % align = 0) (hX0 : 0 < X)
    (hfit : align + size ≤ addrBound) :
    Consistent (m.alloc size align ty vr k o rl).1 (plAt m pl X) ∧ Below (m.alloc size align ty vr k o rl).1 (plAt m pl X) (X + size) := by
  refine ⟨TrackerTheorems.Place.alloc_consistent_at hc hf hX hX0 hfit (fun b blk hb ho => ?_) (fun c hcm x => ?_), ?_⟩
  · rcases ho with hd | ⟨d, hd, hlt⟩
    · exact .inr (hbl b blk hb hd)
    · exact absurd (hcl b blk d hb hd) (Nat.lt_asymm hlt)
  · exact ⟨locOf_upd (hcons c hcm).1 hN, locOf_upd (hcons c hcm).2 hN⟩
  · intro b blk hb hd
    simp only [Mem.alloc, Mem.update] at hb
    by_cases e : b = m.next
    · subst e; simp at hb; subst hb; simp [plAt]
    · simp only [e, ↓reduceIte] at hb; simp only [plAt, e, ↓reduceIte]
      have := hbl b blk hb hd; omega

/-! ### What steps keep -/

theorem clocked_alloc {m : Mem} (h : Clocked m) {size align ty vr k o rl} :
    Clocked (m.alloc size align ty vr k o rl).1 := by
  intro b blk d hb hd
  simp only [Mem.alloc, Mem.update] at hb ⊢
  split at hb
  · cases hb; cases hd
  · have := h b blk d hb hd; omega

theorem clocked_setMem {m : Mem} (h : Clocked m) (b : BlockId) (off : Nat) (bs : List AByte) :
    Clocked (setMem m b off bs) := by
  intro b' blk d hb hd
  unfold setMem at hb ⊢
  split at hb
  · rename_i blk₀ hb₀
    simp only [Mem.update] at hb ⊢
    split at hb
    · subst b'; cases hb; exact h b blk₀ d hb₀ hd
    · exact h b' blk d hb hd
  · exact h b' blk d hb hd

theorem clocked_storeMem {m : Mem} (h : Clocked m) (b : BlockId) (n : Nat) (v : Int) : Clocked (storeMem m b n v) :=
  clocked_setMem h _ _ _

theorem clocked_free {m : Mem} (h : Clocked m) {b : BlockId} {blk : Block} : Clocked (m.free b blk) := by
  intro b' blk' d hb hd
  simp only [Mem.free, Mem.update] at hb ⊢
  split at hb
  · cases hb; cases hd; omega
  · have := h b' blk' d hb hd; omega

theorem fresh_alloc {m : Mem} (h : Mem.Fresh m) {size align ty vr k o rl} : Mem.Fresh (m.alloc size align ty vr k o rl).1 := by
  intro b hb
  simp only [Mem.alloc, Mem.update] at hb ⊢
  rw [ite_eq_right_iff.mpr (fun e => absurd e (by bomega))]; exact h b (by bomega)

theorem storeMem_blocks_eq (m : Mem) (b : BlockId) (n : Nat) (v : Int) {b' : BlockId} (hb : m.blocks b' = none) :
    (storeMem m b n v).blocks b' = none := setMem_none hb

theorem fresh_setMem {m : Mem} (h : Mem.Fresh m) (b : BlockId) (off : Nat) (bs : List AByte) :
    Mem.Fresh (setMem m b off bs) := by
  intro b' hb
  rw [setMem_next] at hb
  exact setMem_none (h b' hb)

theorem fresh_storeMem {m : Mem} (h : Mem.Fresh m) (b : BlockId) (n : Nat) (v : Int) : Mem.Fresh (storeMem m b n v) :=
  fresh_setMem h _ _ _

theorem consBelow_alloc {m : Mem} {N : Nat} (h : ConsBelow m N) {size align ty vr k o rl} :
    ConsBelow (m.alloc size align ty vr k o rl).1 N := fun c hc => h c (by simpa [Mem.alloc, Mem.update] using hc)

theorem consBelow_setMem {m : Mem} {N : Nat} (h : ConsBelow m N) (b : BlockId) (off : Nat) (bs : List AByte) :
    ConsBelow (setMem m b off bs) N := fun c hc => h c (by simpa using hc)

theorem consBelow_storeMem {m : Mem} {N : Nat} (h : ConsBelow m N) (b : BlockId) (n : Nat) (v : Int) :
    ConsBelow (storeMem m b n v) N := consBelow_setMem h _ _ _

theorem consBelow_free {m : Mem} {N : Nat} (h : ConsBelow m N) {b : BlockId} {blk : Block} :
    ConsBelow (m.free b blk) N := fun c hc => h c (by simpa [Mem.free, Mem.update] using hc)

theorem below_mono {m : Mem} {pl : BlockId → Nat} {X Y : Nat} (h : Below m pl X) (hle : X ≤ Y) : Below m pl Y :=
  fun b blk hb hd => Nat.le_trans (h b blk hb hd) hle

theorem below_setMem {m : Mem} {pl : BlockId → Nat} {X : Nat} (h : Below m pl X) (b : BlockId) (off : Nat)
    (bs : List AByte) : Below (setMem m b off bs) pl X := by
  intro b' blk hb hd
  unfold setMem at hb; split at hb
  · rename_i blk₀ hb₀
    simp only [Mem.update] at hb
    split at hb
    · subst b'; cases hb; exact h b blk₀ hb₀ hd
    · exact h b' blk hb hd
  · exact h b' blk hb hd

theorem below_storeMem {m : Mem} {pl : BlockId → Nat} {X : Nat} (h : Below m pl X) (b : BlockId) (n : Nat) (v : Int) :
    Below (storeMem m b n v) pl X := below_setMem h _ _ _

theorem Keeps.clocked {m m₂ : Mem} (hk : Keeps m m₂) (h : Clocked m) : Clocked m₂ := by
  intro b blk d hb hd
  by_cases hlt : b < m.next
  · rw [hk.old b hlt] at hb; have := h b blk d hb hd; have := hk.clock_le; omega
  · obtain ⟨-, d', hd', hlt'⟩ := hk.dead b blk (by bomega) hb
    rw [hd] at hd'; cases hd'; exact hlt'

theorem Keeps.consBelow {m m₂ : Mem} {N : Nat} (hk : Keeps m m₂) (h : ConsBelow m N) : ConsBelow m₂ N := by
  intro c hc; rw [hk.constraints] at hc; exact h c hc

/-- The live blocks after a call are the caller's. -/
theorem Keeps.below {m m₂ : Mem} {pl pl₂ : BlockId → Nat} {X : Nat} (hk : Keeps m m₂) (h : Below m pl X)
    (hpl : ∀ b, b < m.next → pl₂ b = pl b) : Below m₂ pl₂ X := by
  intro b blk hb hd
  by_cases hlt : b < m.next
  · rw [hk.old b hlt] at hb; rw [hpl b hlt]; exact h b blk hb hd
  · obtain ⟨-, d', hd', -⟩ := hk.dead b blk (by bomega) hb
    rw [hd] at hd'; cases hd'

/-- The callee's parameter block dies at the return, keeping a consistent
placement. -/
theorem Keeps.call_consistent {m m₂ : Mem} {size align : Nat} {ty : DeclTy} {vr : List (Nat × Nat)} {kd : BlockKind} {n : Nat}
    {x : Int} {pl : BlockId → Nat} (h : Keeps (storeMem (m.alloc size align ty vr kd .unit false).1 m.next n x) m₂)
    (hc : Consistent m₂ pl) : Consistent (m₂.freeAll [m.next]) pl := by
  have hn₁ : (storeMem (m.alloc size align ty vr kd .unit false).1 m.next n x).next = m.next + 1 := by
    simp [storeMem, Mem.alloc, Mem.update]
  obtain ⟨blk, hblk, hdn⟩ : ∃ blk, (storeMem (m.alloc size align ty vr kd .unit false).1 m.next n x).blocks m.next = some blk ∧
      blk.died = none := by
    simp [storeMem, Mem.alloc, Mem.update, Mem.setBytes]
  have hb₂ : m₂.blocks m.next = some blk := by rw [h.old _ (by rw [hn₁]; bomega)]; exact hblk
  have hfa : m₂.freeAll [m.next] = m₂.free m.next blk := by simp [Mem.freeAll, hb₂]
  rw [hfa]; exact consistent_free hc hb₂ hdn

end VerifiedCC.Logic
