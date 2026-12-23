/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.MemRep
import VerifiedCCSpec.C.MInv

/-!
# Memory invariants of the C semantics

Shared C-step helper lemmas (lanes A2 and A3): a memory invariant of
`C.Mem` that the operations of the C semantics keep, from states meeting
the semantics' state invariants (`freeAll_pres` needs `LiveDistinct`)
(`MInv`, stated
in `VerifiedCCSpec/C/MInv.lean`: blocks are
below `next`, live blocks have not died, and some placement is
consistent). The sharing closure need not exist: a block it reaches may
have no address left below the bound (`Step.retOutShareUB`, issue #309).
Ported from the milestone-2 spike
(`VerifiedCC/Spike/Progress.lean`, `Mem.WF`, `Mem.Pres`), with the
per-block alignment, kinds and owners of `C.Mem`.

`Pres m m'`: if `m` satisfies the invariant, so does `m'`, and every
block of `m` is still in `m'` with its size and owner, alive if it was
alive and is not one the environment allocated (`Keep`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem
open LeanCFrontend LeanCFrontend.Ast

/-! ### `update`, `alloc` and `free` -/

@[simp] theorem update_blocks (m : Mem) (b : BlockId) (blk : Block) (b' : BlockId) :
    (m.update b blk).blocks b' = if b' = b then some blk else m.blocks b' := rfl

@[simp] theorem update_next (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).next = m.next := rfl

theorem update_self (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).blocks b = some blk := by simp

theorem update_ne (m : Mem) {b b' : BlockId} (blk : Block) (h : b' ≠ b) : (m.update b blk).blocks b' = m.blocks b' := by
  simp [h]

/-- The block `alloc` creates. -/
def newBlock (m : Mem) (size align : Nat) (ty : DeclTy) (kind : BlockKind) (owner : Owner)
    (regLike : Bool := false) : Block :=
  { size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := m.clock,
    died := none, kind, owner, ty, eff := fun _ => none, regLike }

theorem alloc_blocks (m : Mem) (n al : Nat) {ty : DeclTy} (k : BlockKind) (o : Owner) {rl : Bool} (b : BlockId) :
    (m.alloc n al ty k o rl).1.blocks b = if b = m.next then some (newBlock m n al ty k o rl) else m.blocks b := rfl

@[simp] theorem alloc_snd (m : Mem) (n al : Nat) {ty : DeclTy} (k : BlockKind) (o : Owner) {rl : Bool} : (m.alloc n al ty k o rl).2 = m.next := rfl

@[simp] theorem alloc_next (m : Mem) (n al : Nat) {ty : DeclTy} (k : BlockKind) (o : Owner) {rl : Bool} :
    (m.alloc n al ty k o rl).1.next = m.next + 1 := rfl

theorem free_blocks (m : Mem) (b : BlockId) (blk : Block) (b' : BlockId) :
    (m.free b blk).blocks b' = if b' = b then some { blk with alive := false, died := some m.clock } else m.blocks b' :=
  rfl

@[simp] theorem free_next (m : Mem) (b : BlockId) (blk : Block) : (m.free b blk).next = m.next := rfl

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

theorem commit_next (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).next = m.next := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

theorem commitAdd_blocks (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).blocks = m.blocks := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_blocks _ _ _

theorem commitAdd_next (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).next = m.next := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_next _ _ _

/-! ### The invariant -/

/-- `MInv` (`VerifiedCCSpec/C/MInv.lean`): blocks are below `next`. -/
theorem _root_.VerifiedCC.C.MInv.lt_next {m : Mem} (hw : MInv m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    b < m.next :=
  Nat.lt_of_not_le fun h => by rw [hw.bounded b h] at hb; cases hb

/-- Every block of `m` is a block of `m'`, of the same size and owner,
alive if it was, unless the environment allocated it. -/
def Keep (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    blk'.owner = blk.owner ∧ (blk.alive = true → blk.owner ≠ .envHeap → blk'.alive = true)

theorem Keep.refl (m : Mem) : Keep m m := fun _ blk h => ⟨blk, h, rfl, rfl, fun h _ => h⟩

theorem Keep.trans {m₁ m₂ m₃ : Mem} (h₁ : Keep m₁ m₂) (h₂ : Keep m₂ m₃) : Keep m₁ m₃ := by
  intro b blk hb
  obtain ⟨blk₂, hb₂, hs₂, ho₂, ha₂⟩ := h₁ b blk hb
  obtain ⟨blk₃, hb₃, hs₃, ho₃, ha₃⟩ := h₂ b blk₂ hb₂
  exact ⟨blk₃, hb₃, hs₃.trans hs₂, ho₃.trans ho₂, fun ha hn => ha₃ (ha₂ ha hn) (ho₂ ▸ hn)⟩

/-- `m'` keeps the invariant and the blocks of `m`. -/
def Pres (m m' : Mem) : Prop := MInv m → MInv m' ∧ Keep m m'

theorem Pres.refl (m : Mem) : Pres m m := fun hw => ⟨hw, Keep.refl m⟩

theorem Pres.trans {m₁ m₂ m₃ : Mem} (h₁ : Pres m₁ m₂) (h₂ : Pres m₂ m₃) : Pres m₁ m₃ := fun hw =>
  have a := h₁ hw
  have b := h₂ a.1
  ⟨b.1, a.2.trans b.2⟩

theorem Pres.of_eq {m m' : Mem} (h : m = m') : Pres m m' := h ▸ Pres.refl m

/-! ### Consistency -/

/-- Lifetimes overlap less once a block that was alive has died. -/
theorem overlap_mono {a a' c c' : Block} (h₁ : a.born = a'.born) (h₂ : c.died = c'.died ∨ c'.died = none) :
    lifetimesOverlap a c → lifetimesOverlap a' c' := by
  rcases h₂ with h₂ | h₂
  · unfold lifetimesOverlap; rw [h₁, h₂]; exact id
  · intro; unfold lifetimesOverlap; rw [h₂]; trivial

/-- A placement stays consistent when every block of the result has a
predecessor at the same identifier with the same size, alignment and
birth, and a death time that is unchanged or was absent; its revealed
addresses agree with the placement and keep the block below the bound
(`a + size ≤ addrBound`); and the recorded comparisons agree with it. -/
theorem consistent_of {m m' : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hback : ∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧
      blk'.align = blk.align ∧ blk'.born = blk.born ∧ (blk'.died = blk.died ∨ blk.died = none))
    (haddr : ∀ b blk', m'.blocks b = some blk' → ∀ a, blk'.addr = some a → pl b = a)
    (hfit : ∀ b blk', m'.blocks b = some blk' → ∀ a, blk'.addr = some a → a + blk'.size ≤ addrBound)
    (hcons : ∀ c ∈ m'.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) : Consistent m' pl := by
  refine ⟨fun b blk' hb => ?_, fun b b' blk₁ blk₂ hne hb hb' ho ho' => ?_, hcons⟩
  · obtain ⟨blk, hb₀, hs, hal, -, -⟩ := hback b blk' hb
    obtain ⟨h1, h2, ⟨hx₀, hx₁, -⟩, -⟩ := hc.1 b blk hb₀
    exact ⟨hal ▸ h1, h2, ⟨hal ▸ hx₀, by rw [hs, hal]; exact hx₁, hfit b blk' hb⟩, haddr b blk' hb⟩
  · obtain ⟨x, hx, hs, -, hborn, hdied⟩ := hback b _ hb
    obtain ⟨y, hy, hs', -, hborn', hdied'⟩ := hback b' _ hb'
    rw [hs, hs']
    exact hc.2.1 b b' x y hne hx hy (overlap_mono hborn hdied' ho) (overlap_mono hborn' hdied ho')

/-- A revealed block of a memory with a placement lies below the bound. -/
theorem fit_of_consistent {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) {a : Nat} (ha : blk.addr = some a) : a + blk.size ≤ addrBound :=
  (hc.1 b blk hb).2.2.1.2.2 a ha

/-- An upper bound on the end of the first `n` blocks in a placement. An identifier with
no block counts as one of size 0 (`getD 0`), at its position in `pl`, so
the bound may exceed the end of every block. -/
def placedEnd (m : Mem) (pl : BlockId → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (placedEnd m pl n) (pl n + ((m.blocks n).map Block.size).getD 0)

theorem le_placedEnd {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∀ {n}, b < n → pl b + blk.size ≤ placedEnd m pl n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold placedEnd
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Nat.le_trans (le_placedEnd hb h) (Nat.le_max_left _ _)
    · simp [hb]; exact Nat.le_max_right _ _

/-- **An allocation of a block that fits the address space on its own
keeps a placement** (issue #309): given a consistent placement and every
existing block's identifier below `next`, put the new block above every
existing one. Later reveals and completed placements still need
addresses below the bound, and they can fail (restriction 1 (b)). Each
recorded comparison's operand locations must not depend on the new
block's position `pl m.next`. That holds when the comparisons refer only
to allocated blocks. -/
theorem alloc_consistent {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hb : ∀ b, m.next ≤ b → m.blocks b = none) {size align : Nat} {ty : DeclTy} {k : BlockKind}
    {o : Owner} {rl : Bool} (hal : 0 < align) (hfit : align + size ≤ addrBound)
    (hcon : ∀ c ∈ m.constraints, ∀ x, locOf (fun b => if b = m.next then x else pl b) c.p = locOf pl c.p ∧
      locOf (fun b => if b = m.next then x else pl b) c.q = locOf pl c.q) :
    ∃ pl', Consistent (m.alloc size align ty k o rl).1 pl' ∧ pl' m.next = align * (placedEnd m pl m.next + 1) ∧
      ∀ b, b ≠ m.next → pl' b = pl b := by
  let X := align * (placedEnd m pl m.next + 1)
  have hX : placedEnd m pl m.next < X :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hal)
  have hlt : ∀ b blk, m.blocks b = some blk → b < m.next := fun b blk h =>
    Nat.lt_of_not_le fun h' => by rw [hb b h'] at h; cases h
  refine ⟨fun b => if b = m.next then X else pl b, ⟨fun b blk h => ?_, fun b b' blk blk' hne h h' _ _ => ?_,
    fun c hcm => ?_⟩, by simp [X], fun b hb' => by simp [hb']⟩
  · simp only [Mem.alloc, Mem.update] at h
    by_cases e : b = m.next
    · subst e; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      simp only [↓reduceIte]
      exact ⟨Nat.mul_mod_right _ _, Nat.mul_pos hal (Nat.succ_pos _), ⟨hal, hfit, fun a ha => by cases ha⟩,
        fun a ha => by cases ha⟩
    · simp only [e, ↓reduceIte] at h ⊢; exact hc.1 b blk h
  · simp only [Mem.alloc, Mem.update] at h h'
    by_cases e : b = m.next
    · subst e
      have e' : b' ≠ m.next := fun h => hne h.symm
      simp only [e', ↓reduceIte] at h' ⊢
      exact .inr (by have := le_placedEnd (pl := pl) h' (hlt b' blk' h'); omega)
    · by_cases e' : b' = m.next
      · subst e'
        simp only [e, ↓reduceIte] at h ⊢
        exact .inl (by have := le_placedEnd (pl := pl) h (hlt b blk h); omega)
      · simp only [e, e', ↓reduceIte] at h h' ⊢
        exact hc.2.1 b b' blk blk' hne h h' ‹_› ‹_›
  · have hcm' : c ∈ m.constraints := by simpa [Mem.alloc, Mem.update] using hcm
    rw [(hcon c hcm' X).1, (hcon c hcm' X).2]
    exact hc.2.2 c hcm'

/-- Two blocks agree on everything placement and lifetime depend on. -/
def SameSkel (blk blk' : Block) : Prop :=
  blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.alive = blk.alive ∧ blk'.born = blk.born ∧
    blk'.died = blk.died ∧ blk'.owner = blk.owner

/-- `m'` has the blocks of `m`, each with the same skeleton: only
contents, flags, addresses and the ambiguity choices may differ. -/
structure Shape (m m' : Mem) : Prop where
  next : m'.next = m.next
  none_iff : ∀ b, m'.blocks b = none ↔ m.blocks b = none
  back : ∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ SameSkel blk blk'

theorem Shape.of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : Shape m m' :=
  ⟨hn, fun b => by rw [hb], fun b blk h => ⟨blk, by rw [← hb]; exact h, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Shape.update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (h : SameSkel blk blk') : Shape m (m.update b blk') where
  next := rfl
  none_iff b' := by
    by_cases hbb : b' = b
    · subst hbb; simp [hb]
    · simp [hbb]
  back b' x hx := by
    by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, h⟩
    · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Shape.keep {m m' : Mem} (h : Shape m m') : Keep m m' := by
  intro b blk hb
  cases h' : m'.blocks b with
  | none => rw [(h.none_iff b).1 h'] at hb; cases hb
  | some blk' =>
    obtain ⟨blk₀, hb₀, hs, -, hal, -, -, ho⟩ := h.back b blk' h'
    rw [hb] at hb₀; cases hb₀
    exact ⟨blk', rfl, hs, ho, fun ha _ => hal ▸ ha⟩

theorem Shape.minv {m m' : Mem} (h : Shape m m') (hw : MInv m) (hc : ∃ pl, Consistent m' pl) : MInv m' where
  bounded b hb := (h.none_iff b).2 (hw.bounded b (h.next ▸ hb))
  died b blk' hb ha := by
    obtain ⟨blk, hb₀, -, -, hal, -, hd, -⟩ := h.back b blk' hb
    rw [hd]; exact hw.died b blk hb₀ (hal ▸ ha)
  consistent := hc

/-- A shape-preserving change whose new addresses agree with every
consistent placement of the old memory, recording no comparison. -/
theorem Shape.pres {m m' : Mem} (h : Shape m m')
    (haddr : ∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr)
    (hcons : m'.constraints = m.constraints) : Pres m m' := by
  intro hw
  obtain ⟨pl, hc⟩ := hw.consistent
  refine ⟨h.minv hw ⟨pl, consistent_of hc (fun b blk' hb => ?_) (fun b blk' hb a ha => ?_)
    (fun b blk' hb a ha => ?_) ?_⟩, h.keep⟩
  · obtain ⟨blk, hb₀, h1, h2, -, h4, h5, -⟩ := h.back b blk' hb
    exact ⟨blk, hb₀, h1, h2, h4, .inl h5⟩
  · obtain ⟨blk, hb₀, he⟩ := haddr b blk' hb
    exact (hc.1 b blk hb₀).2.2.2 a (he ▸ ha)
  · obtain ⟨blk, hb₀, he⟩ := haddr b blk' hb
    obtain ⟨blk₂, hb₂, h1, -⟩ := h.back b blk' hb
    rw [hb₀] at hb₂; cases hb₂
    rw [h1]; exact fit_of_consistent hc hb₀ (he ▸ ha)
  · rw [hcons]; exact hc.2.2

/-- A change of contents and flags only. -/
theorem pres_update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (h : SameSkel blk blk') (ha : blk'.addr = blk.addr) : Pres m (m.update b blk') := by
  refine Shape.pres (Shape.update hb h) (fun b' x hx => ?_) rfl
  by_cases hbb : b' = b
  · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, ha⟩
  · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl⟩

theorem pres_of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next)
    (hcons : m'.constraints = m.constraints) : Pres m m' :=
  Shape.pres (Shape.of_blocks hb hn) (fun b blk' h => ⟨blk', by rw [← hb]; exact h, rfl⟩) hcons

theorem commit_pres (m : Mem) (p : Ptr) (s : Bool) : Pres m (m.commit p s) := by
  refine pres_of_blocks (commit_blocks m p s) (commit_next m p s) ?_
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

theorem zeroPick_pres {m m' : Mem} {ok p b} (h : Mem.ZeroPick m ok p b m') : Pres m m' := by
  rcases h.memEq with rfl | ⟨q, c, rfl⟩
  · exact Pres.refl _
  · exact commit_pres _ _ _

theorem commitAdd_pres (m : Mem) (p : Ptr) (k : Int) : Pres m (m.commitAdd p k) := by
  unfold Mem.commitAdd
  split
  · exact Pres.refl m
  · exact commit_pres m p _

theorem bumpAmb_pres (m : Mem) : Pres m m.bumpAmb := pres_of_blocks rfl rfl rfl

theorem link_pres (m : Mem) (i j : Nat) : Pres m (m.link i j) := pres_of_blocks rfl rfl rfl

theorem bindExt_pres (m : Mem) (sym : String) (h : Nat) (t : LeanCFrontend.Ast.FunType) (knr : Bool) :
    Pres m (m.bindExt sym h t knr) := pres_of_blocks rfl rfl rfl

theorem pushView_pres (m : Mem) : Pres m m.pushView := pres_of_blocks rfl rfl rfl

theorem popView_pres (m : Mem) : Pres m m.popView := pres_of_blocks rfl rfl rfl

/-! ### Revealing, exposing and sharing -/

/-- Revealing an address keeps the invariant: it is the block's address
in a consistent placement, which stays consistent. -/
theorem reveal_pres {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : Pres m m' := by
  cases h with
  | known => exact Pres.refl m
  | @fresh blk _ hb hal hna hv =>
    intro hw
    obtain ⟨-, -, hlt, -, pl, ⟨hc, -⟩, hpl⟩ := hv
    have hS : Shape m (m.update b { blk with addr := some a }) :=
      Shape.update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hS.minv hw ⟨pl, consistent_of hc (fun b' x hx => ?_) (fun b' x hx a' ha' => ?_)
      (fun b' x hx a' ha' => ?_) hc.2.2⟩, hS.keep⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, rfl, .inl rfl⟩
      · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hpl
      · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hlt
      · rw [update_ne _ _ hbb] at hx; exact fit_of_consistent hc hx ha'

/-- The overflow cursor's step (`VaOvfNext`) preserves `Pres`: a reveal
at most. -/
theorem vaOvfNext_pres {m m' : Mem} {b : BlockId} {o : Nat} {np : Ptr} (h : VaOvfNext m b o m' np) : Pres m m' := by
  cases h with
  | inBlock => exact Pres.refl _
  | past _ _ hr => exact reveal_pres hr

/-- Revealing block `b` at its position `a` in a consistent placement,
with `a + blk.size ≤ addrBound`, keeps the placement consistent. -/
theorem consistent_reveal {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {a : Nat}
    (hc : Consistent m pl) (hb : m.blocks b = some blk) (hpl : pl b = a) (hlt : a + blk.size ≤ addrBound) :
    Consistent (m.update b { blk with addr := some a }) pl := by
  refine consistent_of hc (fun b' x hx => ?_) (fun b' x hx a' ha' => ?_) (fun b' x hx a' ha' => ?_) hc.2.2
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, rfl, .inl rfl⟩
    · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hpl
    · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hlt
    · rw [update_ne _ _ hbb] at hx; exact fit_of_consistent hc hx ha'

/-- Revealing a block keeps a placement bounded: the sizes do not change. -/
theorem bounded_reveal {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {a : Nat}
    (hbd : Bounded m pl) (hb : m.blocks b = some blk) : Bounded (m.update b { blk with addr := some a }) pl := by
  intro b' x hx
  by_cases hbb : b' = b
  · subst hbb; rw [update_self] at hx; cases hx; exact hbd b' blk hb
  · rw [update_ne _ _ hbb] at hx; exact hbd b' x hx

/-- **In a memory with a bounded placement, a live block that has not
died can always be revealed** (issue #309), at its position there, and the memory keeps
that bounded placement. So restriction 1 (b), a reveal with no address
left, needs a memory with no bounded consistent placement, counting the
recorded comparisons and the retained lifetimes. The semantics never
reached such a memory before #309. -/
theorem reveal_exists_of_bounded {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block}
    (hc : Consistent m pl) (hbd : Bounded m pl) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hd : blk.died = none) :
    ∃ m' a, Reveal m b m' a ∧ Consistent m' pl ∧ Bounded m' pl := by
  cases ha : blk.addr with
  | some a => exact ⟨m, a, .known hb hal ha, hc, hbd⟩
  | none =>
    refine ⟨_, pl b, .fresh hb hal ha ⟨(hc.1 b blk hb).1, (hc.1 b blk hb).2.1, hbd b blk hb,
      fun b' blk' a' hne hb' ha' ho => ?_, pl, placement_of_bounded hc hbd, rfl⟩,
      consistent_reveal hc hb rfl (hbd b blk hb), bounded_reveal hbd hb⟩
    have ho' : lifetimesOverlap blk' blk := by simp [lifetimesOverlap, hd]
    have e := (hc.1 b' blk' hb').2.2.2 a' ha'
    rw [← e]
    exact hc.2.1 b b' blk blk' (Ne.symm hne) hb hb' ho ho'

/-- **A reveal keeps a bounded placement**, if the memory had one: the
reveal's placement counts (`Placement`), so it is bounded. -/
theorem reveal_keeps_bounded {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a)
    (hex : ∃ pl, Consistent m pl ∧ Bounded m pl) : ∃ pl, Consistent m' pl ∧ Bounded m' pl := by
  cases h with
  | known => exact hex
  | @fresh blk _ hb _ _ hv =>
    obtain ⟨-, -, hlt, -, pl, hP, hpl⟩ := hv
    have hbd := hP.2 hex
    exact ⟨pl, consistent_reveal hP.1 hb hpl hlt, bounded_reveal hbd hb⟩

theorem reveal_blocks {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) :
    ∃ blk blk', m.blocks b = some blk ∧ m'.blocks b = some blk' ∧ blk'.addr = some a ∧ SameSkel blk blk' ∧
      blk'.shared = blk.shared ∧ ∀ x, x ≠ b → m'.blocks x = m.blocks x := by
  cases h with
  | known hb _ ha => exact ⟨_, _, hb, hb, ha, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  | fresh hb _ _ _ =>
    exact ⟨_, _, hb, update_self _ _ _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ hx => update_ne _ _ hx⟩

theorem reveal_next {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : m'.next = m.next := by
  cases h <;> rfl

theorem expose_pres {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : Pres m m' := by
  cases h with
  | mk hr hb => exact (reveal_pres hr).trans (pres_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

theorem share_pres {m m' : Mem} {b : BlockId} {a : Nat} (h : Share m b m' a) : Pres m m' := by
  cases h with
  | mk hr hb => exact (reveal_pres hr).trans (pres_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

theorem ptrToInt_pres {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : PtrToInt m p m' v) : Pres m m' := by
  cases h with
  | blk _ _ he => exact expose_pres he
  | addr => exact Pres.refl m
  | amb he => exact expose_pres he

/-- Revealing a dead block's address keeps the invariant, as a live
block's reveal does (`reveal_pres`). -/
theorem revealDead_pres {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : Pres m m' := by
  cases h with
  | known => exact Pres.refl m
  | none => exact Pres.refl m
  | other => exact Pres.refl m
  | @fresh b _ _ blk a hb hal hna hv =>
    intro hw
    obtain ⟨-, -, hlt, pl, ⟨hc, -⟩, hpl⟩ := hv
    have hS : Shape m (m.update b { blk with addr := some a }) :=
      Shape.update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hS.minv hw ⟨pl, consistent_of hc (fun b' x hx => ?_) (fun b' x hx a' ha' => ?_)
      (fun b' x hx a' ha' => ?_) hc.2.2⟩, hS.keep⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, rfl, .inl rfl⟩
      · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hpl
      · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hlt
      · rw [update_ne _ _ hbb] at hx; exact fit_of_consistent hc hx ha'


theorem revealShared_pres {m m' : Mem} (h : RevealShared m m') : Pres m m' := by
  induction h with
  | done => exact Pres.refl _
  | step _ hr _ ih => exact (revealDead_pres hr).trans ih
  | live _ _ hv _ ih => exact (reveal_pres hv).trans ih

theorem exposeFrags_pres {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | fragLive _ hp _ ih => exact (ptrToInt_pres hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_pres hd).trans ih
  | other _ _ ih => exact ih

theorem revealPtr_pres {m m' : Mem} {p : Ptr} (h : RevealPtr m p m') : Pres m m' := by
  cases h with
  | blk hr => exact reveal_pres hr
  | addr => exact Pres.refl m
  | amb hr => exact reveal_pres hr

theorem revealFrags_pres {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | fragLive _ hp _ ih => exact (revealPtr_pres hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_pres hd).trans ih
  | other _ _ ih => exact ih

theorem exposeClosure_pres {roots : List Val} {m m' : Mem} (h : ExposeClosure roots m m') : Pres m m' := by
  induction h with
  | done => exact Pres.refl _
  | step hs _ ih => cases hs with | mk _ _ _ hsh => exact (share_pres hsh).trans ih

theorem decode_pres {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) :
    Pres m m' := by
  cases h with
  | ptrWhole => exact Pres.refl m
  | ptrInts _ he _ _ => exact (revealFrags_pres he).trans (bumpAmb_pres _)
  | int he _ => exact exposeFrags_pres he
  | bool he _ _ => exact exposeFrags_pres he
  | flt he _ => exact exposeFrags_pres he
  | cplx he _ => exact exposeFrags_pres he
  | indet _ _ he _ => exact exposeFrags_pres he
  | ptrIndet _ he _ => exact revealFrags_pres he
  | fnWhole _ => exact Pres.refl m
  | fnInts _ he _ _ => exact revealFrags_pres he
  | fnIndet _ he _ => exact revealFrags_pres he

theorem load_pres {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (h : Load m c al p b off m' v) : Pres m m' := by
  cases h with
  | mk _ _ hd => exact (commit_pres m p true).trans (decode_pres hd)

theorem store_pres {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat}
    (h : Store m c al p v b off m') : Pres m m' := by
  cases h with
  | @mk blk bs _ hb _ _ =>
    exact (commit_pres m p true).trans
      (pres_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

/-- `__builtin_memcpy` keeps the invariant: it commits two pointers and
rewrites the bytes of one block (`Red.memcpy`). -/
theorem copy_pres (m : Mem) (d s : Ptr) {bd : BlockId} {blkd : Block} (hb : m.blocks bd = some blkd) (od : Nat)
    (bs : List AByte) : Pres m (((m.commit d true).commit s true).update bd (setBytes blkd od bs)) :=
  ((commit_pres m d true).trans (commit_pres _ s true)).trans
    (pres_update (blk := blkd) (blk' := setBytes blkd od bs) (by rw [commit_blocks, commit_blocks]; exact hb)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

-- Varargs.
theorem setAt_pres (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : Pres m (m.setAt b off bs) := by
  unfold Mem.setAt
  split
  · next blk hb => exact pres_update (blk := blk) (blk' := setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · exact Pres.refl m

theorem setLive_pres (m : Mem) (b : BlockId) (off : Nat) (x : Bool) : Pres m (m.setLive b off x) :=
  pres_of_blocks rfl rfl rfl

theorem vaPtrField_pres {m m' : Mem} {bs : List AByte} {q : Ptr} (h : VaPtrField m bs m' q) : Pres m m' := by
  cases h with
  | dec h => exact decode_pres h
  | none _ => exact Pres.refl m

theorem vaListGet_pres {m m' : Mem} {p : Ptr} {b : BlockId} {off gp : Nat} {ovf reg : Ptr}
    (h : VaListGet m p b off m' gp ovf reg) : Pres m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact (commit_pres m p true).trans ((decode_pres h₁).trans ((vaPtrField_pres h₂).trans (vaPtrField_pres h₃)))

theorem vaListGetFp_pres {m m' : Mem} {p : Ptr} {b : BlockId} {off fo : Nat} {ovf reg : Ptr}
    (h : VaListGetFp m p b off m' fo ovf reg) : Pres m m' := by
  cases h with
  | mk _ _ h₁ h₂ h₃ =>
    exact (commit_pres m p true).trans ((decode_pres h₁).trans ((vaPtrField_pres h₂).trans (vaPtrField_pres h₃)))

/-- A bit-field read keeps the invariant: it only exposes (`Mem.BFRead`). -/
theorem bfRead_pres {m m' : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {v : Val}
    (h : BFRead m bf b o m' v) : Pres m m' := by
  cases h with
  | mk _ he => exact exposeFrags_pres he

/-- A bit-field write keeps the invariant: it exposes, then rewrites the
bytes of one block (`Mem.BFWrite`). -/
theorem bfWrite_pres {m m' : Mem} {bf : BitFieldLayout} {b : BlockId} {o : Nat} {x : Int}
    (h : BFWrite m bf b o x m') : Pres m m' := by
  cases h with
  | mk _ he hb₁ _ => exact (exposeFrags_pres he).trans (pres_update hb₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
theorem loadAgg_pres {m m' : Mem} {n al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {bs : List AByte}
    (h : LoadAgg m n al p b off m' bs) : Pres m m' := by
  cases h with
  | mk _ _ => exact commit_pres m p true

theorem storeAgg_pres {m m' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : StoreAgg m n al p bs b off m') : Pres m m' := by
  cases h with
  | @mk blk _ hb _ _ =>
    exact (commit_pres m p true).trans
      (pres_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

theorem locOf_of_ptrAddr {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) {p : Ptr} {a : Nat}
    (h : m.ptrAddr p = some a) : locOf pl p.loc = a := by
  cases p with
  | blk b off =>
    simp only [ptrAddr] at h
    split at h
    · rename_i blk hb
      split at h
      · cases ha : blk.addr with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h; cases h
          simp only [Ptr.loc, locOf]; rw [(hc.1 b blk hb).2.2.2 a' ha]
      · cases h
    · cases h
  | addr a' => simp only [ptrAddr, Option.some.injEq] at h; exact h
  | amb b₁ b₂ i =>
    simp only [ptrAddr] at h
    split at h
    · rename_i blk hb
      split at h
      · exact (hc.1 b₂ blk hb).2.2.2 a h
      · cases h
    · cases h

/-- In a memory with `MInv`, every pointer equality outcome (`PtrEq`)
is that of some placement that counts. -/
theorem ptrEq_place {m : Mem} (hw : MInv m) {p q : Ptr} {r : Bool} (h : PtrEq m p q r) :
    ∃ pl, Placement m pl ∧ decide (locOf pl p.loc = locOf pl q.loc) = r := by
  obtain ⟨pl, hc⟩ := placement_of_consistent hw.consistent
  cases h with
  | @sameBlock b o₁ o₂ _ =>
    refine ⟨pl, hc, ?_⟩
    simp only [Ptr.loc, locOf, Nat.add_left_cancel_iff]
    by_cases h : o₁ = o₂ <;> simp [h]
  | @known _ _ a₁ a₂ _ _ _ h₁ h₂ =>
    refine ⟨pl, hc, ?_⟩
    rw [locOf_of_ptrAddr hc.1 h₁, locOf_of_ptrAddr hc.1 h₂]
    by_cases h : a₁ = a₂ <;> simp [h]
  | unknownNe _ _ _ _ hna =>
    refine ⟨pl, hc, ?_⟩
    cases hd : decide (locOf pl p.loc = locOf pl q.loc)
    · rfl
    · exact absurd ⟨pl, hc, hd⟩ hna
  | unknownMay _ _ _ _ _ hpw => exact hpw

theorem observe_pres {m : Mem} {p q : Ptr} {r : Bool} (h : PtrEq m p q r) : Pres m (m.observe p q r) := by
  intro hw
  have hS : Shape m (m.observe p q r) := Shape.of_blocks rfl rfl
  obtain ⟨pl, ⟨hc, -⟩, hd⟩ := ptrEq_place hw h
  refine ⟨hS.minv hw ⟨pl, consistent_of hc (fun b blk' hb => ⟨blk', hb, rfl, rfl, rfl, .inl rfl⟩)
    (fun b blk' hb a ha => (hc.1 b blk' hb).2.2.2 a ha) (fun b blk' hb a ha => fit_of_consistent hc hb ha)
    fun c hc' => ?_⟩, hS.keep⟩
  rcases List.mem_cons.1 hc' with rfl | hc'
  · exact hd
  · exact hc.2.2 c hc'

theorem sameObj_pres {m m' : Mem} {p q : Ptr} {b : BlockId} {o₁ o₂ : Nat} (h : SameObj m p q m' b o₁ o₂) :
    Pres m m' := by
  cases h with
  | blk => exact Pres.refl m
  | ambFirst => exact commit_pres _ _ _
  | ambSecond => exact commit_pres _ _ _
  | firstAmb => exact commit_pres _ _ _
  | secondAmb => exact commit_pres _ _ _
  | ambSame => exact Pres.refl m
  | ambLink => exact link_pres _ _ _
  | ambUpLow => exact (commit_pres _ _ _).trans (commit_pres _ _ _)
  | ambLowUp => exact (commit_pres _ _ _).trans (commit_pres _ _ _)

/-! ### Allocation and deallocation -/

/-- Allocating a block keeps the invariant if the result has a consistent
placement. -/
theorem alloc_pres {m : Mem} {n al : Nat} {ty : DeclTy} {k : BlockKind} {o : Owner} {rl : Bool}
    (hc : ∃ pl, Consistent (m.alloc n al ty k o rl).1 pl) : Pres m (m.alloc n al ty k o rl).1 := by
  intro hw
  refine ⟨⟨fun b hb => ?_, fun b blk hb hal => ?_, hc⟩, fun b blk hb => ⟨blk, ?_, rfl, rfl, fun h _ => h⟩⟩
  · have hb' : m.next + 1 ≤ b := hb
    rw [alloc_blocks]; simp only [(Nat.ne_of_gt (Nat.lt_of_succ_le hb')), ↓reduceIte]
    exact hw.bounded b (Nat.le_of_succ_le hb')
  · rw [alloc_blocks] at hb
    split at hb
    · cases hb; rfl
    · exact hw.died b blk hb hal
  · rw [alloc_blocks]; simp only [(Nat.ne_of_lt (hw.lt_next hb)), ↓reduceIte]; exact hb

theorem alloc_new (m : Mem) (n al : Nat) {ty : DeclTy} (k : BlockKind) (o : Owner) {rl : Bool} :
    (m.alloc n al ty k o rl).1.blocks m.next = some (newBlock m n al ty k o rl) := by
  simp only [alloc_blocks, ↓reduceIte]

/-- Freeing a live block keeps the invariant, and every other block. -/
theorem free_pres {m : Mem} (hw : MInv m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) :
    MInv (m.free b blk) ∧ ∀ b' x, b' ≠ b → m.blocks b' = some x → (m.free b blk).blocks b' = some x := by
  have hd := hw.died b blk hb hal
  obtain ⟨pl, hc⟩ := hw.consistent
  refine ⟨⟨fun b' hb' => ?_, fun b' x hx hxa => ?_, pl, consistent_of hc (fun b' x hx => ?_)
    (fun b' x hx a ha => ?_) (fun b' x hx a ha => ?_) hc.2.2⟩, fun b' x hne hx => ?_⟩
  · have hb'' : m.next ≤ b' := hb'
    have hne : b' ≠ b := fun e => by subst e; exact absurd (hw.lt_next hb) (Nat.not_lt.2 hb'')
    rw [free_blocks]; simp only [hne, ↓reduceIte]
    exact hw.bounded b' hb''
  · rw [free_blocks] at hx
    split at hx
    · cases hx; cases hxa
    · exact hw.died b' x hx hxa
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact ⟨blk, hb, rfl, rfl, rfl, .inr hd⟩
    · exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact (hc.1 b' blk hb).2.2.2 a ha
    · exact (hc.1 b' x hx).2.2.2 a ha
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact fit_of_consistent hc hb ha
    · exact fit_of_consistent hc hx ha
  · rw [free_blocks]; simp only [hne, ↓reduceIte]; exact hx

theorem free_keep_ne {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∀ b' x, m.blocks b' = some x → ∃ x', (m.free b blk).blocks b' = some x' ∧ x'.size = x.size ∧
      x'.owner = x.owner ∧ (b' ≠ b → x' = x) := by
  intro b' x hx
  by_cases hbb : b' = b
  · subst hbb; rw [hb] at hx; cases hx
    exact ⟨{ blk with alive := false, died := some m.clock }, by simp [free_blocks], rfl, rfl,
      fun h => absurd rfl h⟩
  · exact ⟨x, by rw [free_blocks]; simp only [hbb, ↓reduceIte]; exact hx, rfl, rfl, fun _ => rfl⟩

/-- Distinct live blocks (`bs`), each alive and not owned by the
environment's heap, with the blocks `R` alive and distinct from them. -/
def LiveDistinct (m : Mem) (bs : List BlockId) : Prop := bs.Nodup ∧ ∀ b ∈ bs, m.isAlive b

/-- `freeAll` of distinct live blocks keeps the invariant, the other
blocks unchanged, and the freed ones with their sizes and owners. -/
theorem freeAll_pres : ∀ (bs : List BlockId) {m : Mem}, MInv m → LiveDistinct m bs →
    MInv (m.freeAll bs) ∧ (∀ b x, b ∉ bs → m.blocks b = some x → (m.freeAll bs).blocks b = some x) ∧
      ∀ b x, m.blocks b = some x → ∃ x', (m.freeAll bs).blocks b = some x' ∧ x'.size = x.size ∧ x'.owner = x.owner
  | [], _, hw, _ => ⟨hw, fun _ _ _ h => h, fun _ x h => ⟨x, h, rfl, rfl⟩⟩
  | b :: bs, m, hw, ⟨hnd, hal⟩ => by
    obtain ⟨blk, hb, ha⟩ := hal b (List.mem_cons_self ..)
    have hf : m.freeAll (b :: bs) = (m.free b blk).freeAll bs := by simp [Mem.freeAll, hb]
    rw [hf]
    obtain ⟨hw', hother⟩ := free_pres hw hb ha
    have hnd' := List.nodup_cons.1 hnd
    have hld : LiveDistinct (m.free b blk) bs := ⟨hnd'.2, fun x hx => by
      obtain ⟨y, hy, hya⟩ := hal x (List.mem_cons_of_mem _ hx)
      exact ⟨y, hother x y (fun e => hnd'.1 (e ▸ hx)) hy, hya⟩⟩
    obtain ⟨hw'', hrest, hkeep⟩ := freeAll_pres bs hw' hld
    refine ⟨hw'', fun x y hx hy => hrest x y (fun h => hx (List.mem_cons_of_mem _ h))
      (hother x y (fun e => hx (e ▸ List.mem_cons_self ..)) hy), fun x y hy => ?_⟩
    obtain ⟨y', hy', hs, ho, -⟩ := free_keep_ne hb x y hy
    obtain ⟨y'', hy'', hs', ho'⟩ := hkeep x y' hy'
    exact ⟨y'', hy'', hs'.trans hs, ho'.trans ho⟩

/-! ### The environment's operations -/

theorem readOK_pres {m m' : Mem} {a : Nat} {v : BitVec 8} (h : ReadOK m a v m') : Pres m m' := by
  obtain ⟨_, _, _, _, -, he, -, hc⟩ := h
  exact (exposeFrags_pres he).trans (exposeClosure_pres hc)

/-- **Revealing a block at its place in a bounded placement keeps the
bound** (`Mem.KeepsBound`), from any predecessor. -/
theorem keepsBound_reveal {m m₀ : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {a : Nat} {e s : Bool}
    (hb : m₀.blocks b = some blk) (hc : Consistent m₀ pl) (hbd : Bounded m₀ pl) (hpl : pl b = a) :
    KeepsBound m (m₀.update b { blk with addr := some a, exposed := e, shared := s }) := by
  refine keepsBound_of_bounded ⟨pl, consistent_of hc (fun b' x hx => ?_) (fun b' x hx a' ha' => ?_)
    (fun b' x hx a' ha' => ?_) hc.2.2, fun b' x hx => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, rfl, .inl rfl⟩
    · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hpl
    · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; cases ha'; rw [← hpl]; exact hbd _ blk hb
    · rw [update_ne _ _ hbb] at hx; exact fit_of_consistent hc hx ha'
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; exact hbd _ blk hb
    · rw [update_ne _ _ hbb] at hx; exact hbd _ _ hx

/-- The environment's operations keep the invariant; they free only
blocks the environment allocated. -/
theorem envOps_pres {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (h : EnvOps A m ops m') : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | read hr _ ih => exact (readOK_pres hr).trans ih
  | write hs _ _ ih =>
    exact (pres_update (blk' := setBytes _ _ _) hs.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl).trans ih
  | @alloc m _ a n _ blk _ _ hb hv _ _ ih =>
    refine Pres.trans ?_ ih
    intro hw
    obtain ⟨-, -, hlt, -, pl, ⟨hc, -⟩, hpl⟩ := hv
    have hw₁ := (alloc_pres ⟨pl, hc⟩ hw)
    have hS : Shape (m.alloc n 1 .unknown (.object true) .envHeap false).1
        ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next { blk with addr := some a, exposed := true, shared := true }) :=
      Shape.update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hS.minv hw₁.1 ⟨pl, consistent_of hc (fun b' x hx => ?_) (fun b' x hx a' ha' => ?_)
      (fun b' x hx a' ha' => ?_) hc.2.2⟩, hw₁.2.trans hS.keep⟩
    · by_cases hbb : b' = m.next
      · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, rfl, .inl rfl⟩
      · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
    · by_cases hbb : b' = m.next
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hpl
      · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'
    · by_cases hbb : b' = m.next
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hlt
      · rw [update_ne _ _ hbb] at hx; exact fit_of_consistent hc hx ha'
  | @free m _ _ _ b blk hb hal ho _ _ ih =>
    refine Pres.trans ?_ ih
    intro hw
    refine ⟨(free_pres hw hb hal).1, fun b' x hx => ?_⟩
    obtain ⟨x', hx', hs, hown, hne⟩ := free_keep_ne hb b' x hx
    refine ⟨x', hx', hs, hown, fun ha hn => ?_⟩
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at hx; cases hx; exact absurd ho hn
    · rw [hne hbb]; exact ha
  | output _ ih => exact ih
  | input _ ih => exact ih
  | loaderWrite _ hb _ _ _ _ _ ih =>
    exact (pres_update (blk' := setBytes _ _ _) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl).trans ih
  | @handoff m _ _ _ _ _ ih =>
    have h₀ : Pres m { m with handedOff := true } := fun hw => ⟨⟨hw.bounded, hw.died, hw.consistent⟩, (Pres.refl m hw).2⟩
    exact h₀.trans ih

/-! ### Values crossing the boundary -/

/-- A type that is not floating is not one without an ABI value. -/
theorem noAbiTy_false {T : Target} {t : CType} (h : isFltTy t = false) : noAbiTy T t = false := by
  cases t with
  | atomic b => exact noAbiTy_false (t := b) h
  | _ => simp_all [isFltTy, noAbiTy]

theorem toAbi_pres {T : Target} {cs es} {m m' : Mem} {t : CType} {v : Val} {a : AbiVal} (h : ToAbi T cs es m t v m' a) :
    Pres m m' := by
  induction h with
  | int | f32 | f64 => exact Pres.refl m
  | ptr _ hp => exact ptrToInt_pres hp
  | agg _ _ hx _ => exact exposeFrags_pres hx
  | enum _ _ _ ih => exact ih

theorem toAbiList_pres {T : Target} {cs es} {m m' : Mem} {vs : List (CType × Val)} {as : List AbiVal}
    (h : ToAbiList T cs es m vs m' as) : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | cons h₁ _ ih => exact (toAbi_pres h₁).trans ih

theorem ofAbi_pres {T : Target} {cs es} {m m' : Mem} {t : CType} {a : AbiVal} {v : Val} (h : OfAbi T cs es m t a m' v) :
    Pres m m' := by
  induction h with
  | int => exact Pres.refl m
  | bool => exact Pres.refl m
  | ptr => exact bumpAmb_pres m
  | funPtr | f32 | f64 => exact Pres.refl m
  | agg => exact Pres.refl m
  | enum _ _ _ ih => exact ih

theorem ofAbiList_pres {T : Target} {cs es} {m m' : Mem} {ts : List CType} {as : List AbiVal} {vs : List Val}
    (h : OfAbiList T cs es m ts as m' vs) : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | cons h₁ _ ih => exact (ofAbi_pres h₁).trans ih

theorem conv_pres {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : Mem} {k : LeanCFrontend.Ast.ConvKind} {s d : LeanCFrontend.Ast.CType}
    {v v' : Val} (h : Conv T P m k s d v m' v') : Pres m m' := by
  cases h with
  | ptrToInt _ _ _ hp => exact ptrToInt_pres hp
  | intToPtr => exact bumpAmb_pres m
  | _ => exact Pres.refl m

theorem toAbiRet_pres {L : Linked} {cs es} {m m' : Mem} {t : CType} {v : Val} {r : Option AbiVal}
    (h : ToAbiRet L cs es m t v m' r) : Pres m m' := by
  cases h with
  | void => exact Pres.refl m
  | val h => exact toAbi_pres h
  | missing | missingFlt => exact Pres.refl m
  | missingAgg | missingEnum => exact Pres.refl m

theorem ofAbiRet_pres {L : Linked} {cs es} {m m' : Mem} {t : CType} {r : Option AbiVal} {v : Val}
    (h : OfAbiRet L cs es m t r m' v) : Pres m m' := by
  cases h with
  | void => exact Pres.refl m
  | val h => exact ofAbi_pres h

/-- **Operations permitted over one area, judged over another** (#645 PR
C2): they are permitted there too, or they break the contract there (at
the first allocation that meets the other area). -/
theorem envOps_widen {A A' : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (h : m.EnvOps A ops m') :
    m.EnvOps A' ops m' ∨ m.EnvBadOps A' ops := by
  induction h with
  | nil => exact .inl .nil
  | read hr _ ih => exact ih.elim (fun h => .inl (.read hr h)) (fun h => .inr (.read hr h))
  | write hs hw _ ih => exact ih.elim (fun h => .inl (.write hs hw h)) (fun h => .inr (.write hs hw h))
  | @alloc _ _ a n _ _ hn _ hb hv hk _ ih =>
    by_cases hA : ∀ i, i < n → ¬ A' (a + i)
    · exact ih.elim (fun h => .inl (.alloc hn hA hb hv hk h)) (fun h => .inr (.alloc hn hA hb hv hk h))
    · refine .inr (.allocBad (.inr (.inl ?_)))
      exact Classical.byContradiction fun hne => hA fun i hi hA' => hne ⟨i, hi, hA'⟩
  | free hb ha ho hadr _ ih => exact ih.elim (fun h => .inl (.free hb ha ho hadr h)) (fun h => .inr (.free hb ha ho hadr h))
  | output _ ih => exact ih.elim (fun h => .inl (.output h)) (fun h => .inr (.output h))
  | input _ ih => exact ih.elim (fun h => .inl (.input h)) (fun h => .inr (.input h))
  | loaderWrite h0 hb hd ha ho hw _ ih =>
    exact ih.elim (fun h => .inl (.loaderWrite h0 hb hd ha ho hw h)) (fun h => .inr (.loaderWrite h0 hb hd ha ho hw h))
  | handoff hl h0 _ ih => exact ih.elim (fun h => .inl (.handoff hl h0 h)) (fun h => .inr (.handoff hl h0 h))

/-- Operations permitted over an area are permitted over a smaller one. -/
theorem envOps_mono {A A' : Nat → Prop} (hA : ∀ x, A x → A' x) {m m' : Mem} {ops : List EnvOp}
    (h : m.EnvOps A' ops m') : m.EnvOps A ops m' := by
  induction h with
  | nil => exact .nil
  | read hr _ ih => exact .read hr ih
  | write hs hw _ ih => exact .write hs hw ih
  | alloc hn hA' hb hv hk _ ih => exact .alloc hn (fun i hi h => hA' i hi (hA _ h)) hb hv hk ih
  | free hb ha ho hadr _ ih => exact .free hb ha ho hadr ih
  | output _ ih => exact .output ih
  | input _ ih => exact .input ih
  | loaderWrite h0 hb hd ha ho hw _ ih => exact .loaderWrite h0 hb hd ha ho hw ih
  | handoff hl h0 _ ih => exact .handoff hl h0 ih

/-- Operations with no allocation that are permitted over one area are
permitted, with the same outcome, over any other. -/
theorem envOps_noAlloc {A A' : Nat → Prop} {m m' : Mem} {ops : List EnvOp}
    (h : m.EnvOps A ops m') (hn : ∀ a n, EnvOp.alloc a n ∉ ops) : m.EnvOps A' ops m' := by
  induction h with
  | nil => exact .nil
  | read hr _ ih => exact .read hr (ih fun a n h => hn a n (by simp [h]))
  | write hs hw _ ih => exact .write hs hw (ih fun a n h => hn a n (by simp [h]))
  | alloc _ _ _ _ _ _ _ => exact absurd List.mem_cons_self (hn _ _)
  | free hb ha ho hadr _ ih => exact .free hb ha ho hadr (ih fun a n h => hn a n (by simp [h]))
  | output _ ih => exact .output (ih fun a n h => hn a n (by simp [h]))
  | input _ ih => exact .input (ih fun a n h => hn a n (by simp [h]))
  | loaderWrite h0 hb hd ha ho hw _ ih => exact .loaderWrite h0 hb hd ha ho hw (ih fun a n h => hn a n (by simp [h]))
  | handoff hl h0 _ ih => exact .handoff hl h0 (ih fun a n h => hn a n (by simp [h]))


/-- Operations that break the contract over an area break it over a
larger one. -/
theorem envBadOps_mono {A A' : Nat → Prop} (hA : ∀ x, A x → A' x) {m : Mem} {ops : List EnvOp}
    (h : m.EnvBadOps A ops) : m.EnvBadOps A' ops := by
  induction h with
  | readBad h => exact .readBad h
  | read hr _ ih => exact .read hr ih
  | writeBad h => exact .writeBad h
  | write hs hw _ ih => exact .write hs hw ih
  | allocBad h =>
    rcases h with h | ⟨i, hi, h⟩ | h
    · exact .allocBad (.inl h)
    · exact .allocBad (.inr (.inl ⟨i, hi, hA _ h⟩))
    · exact .allocBad (.inr (.inr h))
  | @alloc _ a n _ _ hn _ hb hv hk _ ih =>
    by_cases hA' : ∀ i, i < n → ¬ A' (a + i)
    · exact .alloc hn hA' hb hv hk ih
    · refine .allocBad (.inr (.inl ?_))
      exact Classical.byContradiction fun hne => hA' fun i hi h' => hne ⟨i, hi, h'⟩
  | freeBad h => exact .freeBad h
  | free hb ha ho hadr _ ih => exact .free hb ha ho hadr ih
  | output _ ih => exact .output ih
  | input _ ih => exact .input ih
  | threadStart => exact .threadStart
  | threadExit => exact .threadExit
  | loaderWriteBad h => exact .loaderWriteBad h
  | handoffBad h => exact .handoffBad h
  | loaderWrite h0 hb hd ha ho hw _ ih => exact .loaderWrite h0 hb hd ha ho hw ih
  | handoff hl h0 _ ih => exact .handoff hl h0 ih

/-- Recording a return's mask (`Mem.recordRet`, #699) keeps `MInv`: it
changes only `retMasks` and `handoffViews`, on which `MInv` does not depend. -/
theorem _root_.VerifiedCC.C.MInv.recordRet {m : Mem} (h : MInv m) : MInv m.recordRet := ⟨h.1, h.2, h.3⟩

end VerifiedCC.Proof.CStep
