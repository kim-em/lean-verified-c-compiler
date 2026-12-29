/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic

/-!
# What a call keeps

`Keeps m m₂`: the memory `m₂` after a call that started in `m` has the
blocks of `m` as they were, and every block the call allocated is dead
(died before the current clock). Every other part of the memory is as
it was. So the caller's cells survive (`Keeps.cellVal`), and the blocks
the call left behind never overlap in lifetime a block allocated later.
A scope of one block (`OneMore`: an allocation, `OneMore.alloc`, then
writes to it, `OneMore.setNew`) whose block is freed at its end keeps
the memory before it (`Keeps.scope`); a call's parameter cell is a case
(`Keeps.call`).
`KeepsE m m₂` is `Keeps` for a call that may call the environment, which
records its calls of the environment's functions (`Mem.recordExt`): the
record of the calls is set aside.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- `omega`, seeing through `BlockId`. -/
macro "bomega" : tactic => `(tactic| ((try unfold VerifiedCC.C.BlockId at *); omega))

/-- No block at or past `next`. -/
def Mem.Fresh (m : Mem) : Prop := ∀ b, m.next ≤ b → m.blocks b = none

/-- **The frame of a call** (module documentation). -/
structure Keeps (m m₂ : Mem) : Prop where
  next_le : m.next ≤ m₂.next
  old : ∀ b, b < m.next → m₂.blocks b = m.blocks b
  dead : ∀ b blk, m.next ≤ b → m₂.blocks b = some blk → blk.alive = false ∧ ∃ d, blk.died = some d ∧ d < m₂.clock
  /-- The blocks the call allocated were never shared with the environment. -/
  priv : ∀ b blk, m.next ≤ b → m₂.blocks b = some blk → blk.shared = false ∧ blk.exposed = false
  fresh : Mem.Fresh m₂
  clock_le : m.clock ≤ m₂.clock
  rest : { m₂ with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls } = m
  /-- No external call bound a definition (`Mem.recordExt`). -/
  ext : m₂.extCalls = m.extCalls

/-- **`X` is `T` with one more block, at `T.next`**, live and private
(neither shared with the environment nor its address exposed), the
clock one further on. -/
structure OneMore (T X : Mem) : Prop where
  next : X.next = T.next + 1
  clock : X.clock = T.clock + 1
  old : ∀ b, b < T.next → X.blocks b = T.blocks b
  new : ∃ blk, X.blocks T.next = some blk ∧ blk.shared = false ∧ blk.exposed = false ∧ blk.alive = true
  rest : { X with blocks := T.blocks, next := T.next, clock := T.clock, extCalls := T.extCalls } = T
  ext : X.extCalls = T.extCalls

theorem OneMore.constraints {T X : Mem} (h : OneMore T X) : X.constraints = T.constraints := by
  have e := h.rest; rw [← e]

namespace OneMore

/-- An allocation is one more block. -/
theorem alloc (T : Mem) (size align : Nat) (ty : DeclTy) (kd : BlockKind) (o : Owner)
    (rl : Bool) : OneMore T (T.alloc size align ty kd o rl).1 where
  next := by simp [Mem.alloc]
  clock := by simp [Mem.alloc]
  old b hb := by simp [Mem.alloc, Mem.update, show b ≠ T.next by bomega]
  new := by simp [Mem.alloc, Mem.update]
  rest := by cases T; simp [Mem.alloc, Mem.update]
  ext := by simp [Mem.alloc, Mem.update]

/-- A write of the new block keeps it one more. -/
theorem setNew {T X : Mem} (h : OneMore T X) (off : Nat) (bs : List AByte) :
    OneMore T (setMem X T.next off bs) where
  next := by rw [setMem_next]; exact h.next
  clock := by rw [setMem_clock]; exact h.clock
  old b hb := by rw [setMem_blocks_ne (by bomega)]; exact h.old b hb
  new := by
    obtain ⟨blk, hb, hs, he, ha⟩ := h.new
    exact ⟨_, setMem_blocks_self hb, by simpa [Mem.setBytes] using hs, by simpa [Mem.setBytes] using he,
      by simpa [Mem.setBytes] using ha⟩
  rest := by rw [setMem_eq]; exact h.rest
  ext := by rw [setMem_extCalls]; exact h.ext

end OneMore

namespace Keeps

theorem refl {m : Mem} (h : Mem.Fresh m) : Keeps m m where
  next_le := Nat.le_refl _
  old _ _ := rfl
  dead b blk hb h' := by rw [h b hb] at h'; cases h'
  priv b blk hb h' := by rw [h b hb] at h'; cases h'
  fresh := h
  clock_le := Nat.le_refl _
  rest := rfl
  ext := rfl

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : Keeps m₁ m₂) (h₂ : Keeps m₂ m₃) : Keeps m₁ m₃ where
  next_le := Nat.le_trans h₁.next_le h₂.next_le
  old b hb := by rw [h₂.old b (Nat.lt_of_lt_of_le hb h₁.next_le), h₁.old b hb]
  dead b blk hb h := by
    by_cases hb₂ : b < m₂.next
    · rw [h₂.old b hb₂] at h
      obtain ⟨ha, d, hd, hlt⟩ := h₁.dead b blk hb h
      exact ⟨ha, d, hd, Nat.lt_of_lt_of_le hlt h₂.clock_le⟩
    · exact h₂.dead b blk (Nat.le_of_not_lt hb₂) h
  priv b blk hb h := by
    by_cases hb₂ : b < m₂.next
    · rw [h₂.old b hb₂] at h; exact h₁.priv b blk hb h
    · exact h₂.priv b blk (Nat.le_of_not_lt hb₂) h
  fresh := h₂.fresh
  clock_le := Nat.le_trans h₁.clock_le h₂.clock_le
  rest := by
    have e₁ := h₁.rest; have e₂ := h₂.rest
    cases m₁; cases m₂; cases m₃
    simp only [Mem.mk.injEq] at e₁ e₂ ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11⟩ := e₁
    obtain ⟨-, -, -, g1, g2, g3, g4, -, g6, g7, g8, g9, g10, g11⟩ := e₂
    exact ⟨trivial, trivial, trivial, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, trivial, g6.trans h6,
      g7.trans h7, g8.trans h8, g9.trans h9, g10.trans h10, g11.trans h11⟩
  ext := h₂.ext.trans h₁.ext

/-- **A call reads alike**: a memory that keeps a fresh `m` has `m`'s
blocks as they were and the call's own dead, so every block live in
either is alike (`LiveEq`), and pure expressions have the same values
in both (`vals_liveEq`). -/
theorem liveEq {m m₂ : Mem} (hf : Mem.Fresh m) (h : Keeps m m₂) : LiveEq m₂ m := by
  refine ⟨?_, ChoiceT.of_eq (by rw [← h.rest]) (by rw [← h.rest])⟩
  intro b hb
  by_cases hlt : b < m.next
  · exact shapeOf_of_blocks (h.old b hlt)
  · exfalso; apply hb
    refine ⟨fun blk h' => (h.dead b blk (Nat.le_of_not_lt hlt) h').1, fun blk h' => ?_⟩
    rw [hf b (Nat.le_of_not_lt hlt)] at h'; cases h'

/-- The caller's cells survive. -/
theorem cellVal {m m₂ : Mem} (h : Keeps m m₂) {b : BlockId} (hb : b < m.next) (n : Nat) (s : Bool) (al : Nat) :
    VerifiedCC.Logic.cellVal m₂ b n s al = VerifiedCC.Logic.cellVal m b n s al := by
  simp only [VerifiedCC.Logic.cellVal, h.old b hb]

/-- The caller's blocks survive. -/
theorem blocks_of {m m₂ : Mem} (hk : Keeps m m₂) (hf : Mem.Fresh m) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : m₂.blocks b = some blk := by
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hf b h] at hb; cases hb
  rw [hk.old b hlt, hb]

theorem constraints {m m₂ : Mem} (h : Keeps m m₂) : m₂.constraints = m.constraints := by
  have e := h.rest; rw [← e]

/-- **A scope of one block**: a memory `m₂` that keeps `X`, `T` with one
more block (`OneMore`), with that block then freed, keeps `T`. -/
theorem scope {T X m₂ : Mem} (hX : OneMore T X) (h : Keeps X m₂) : Keeps T (m₂.freeAll [T.next]) := by
  have hnl := h.next_le; rw [hX.next] at hnl
  have hcl := h.clock_le; rw [hX.clock] at hcl
  obtain ⟨blk₀, hb₀, hsh₀, hex₀, -⟩ := hX.new
  obtain ⟨blk, hblk⟩ : ∃ blk, m₂.blocks T.next = some blk := ⟨blk₀, by rw [h.old _ (by rw [hX.next]; bomega), hb₀]⟩
  have hfa : m₂.freeAll [T.next] = m₂.free T.next blk := by simp [Mem.freeAll, hblk]
  have hsh : blk.shared = false ∧ blk.exposed = false := by
    rw [h.old _ (by rw [hX.next]; bomega), hb₀] at hblk
    cases hblk; exact ⟨hsh₀, hex₀⟩
  rw [hfa]
  refine ⟨?_, fun b hb => ?_, fun b blk' hb h' => ?_, fun b blk' hb h' => ?_, fun b hb => ?_, ?_, ?_, ?_⟩
  · simp [Mem.free, Mem.update]; bomega
  · have hne : b ≠ T.next := by bomega
    simp only [Mem.free, Mem.update, hne, ↓reduceIte]
    rw [h.old b (by rw [hX.next]; bomega), hX.old b hb]
  · simp only [Mem.free, Mem.update] at h'
    by_cases e : b = T.next
    · subst e; simp at h'; subst h'; exact ⟨rfl, _, rfl, Nat.lt_succ_self _⟩
    · simp only [e, ↓reduceIte] at h'
      obtain ⟨ha, d, hd, hlt⟩ := h.dead b blk' (by rw [hX.next]; bomega) h'
      exact ⟨ha, d, hd, by simp [Mem.free, Mem.update]; bomega⟩
  · simp only [Mem.free, Mem.update] at h'
    by_cases e : b = T.next
    · subst e; simp at h'; subst h'; exact hsh
    · simp only [e, ↓reduceIte] at h'
      exact h.priv b blk' (by rw [hX.next]; bomega) h'
  · have hne : b ≠ T.next := by simp [Mem.free, Mem.update] at hb; bomega
    simp only [Mem.free, Mem.update, hne, ↓reduceIte]
    exact h.fresh b (by simpa [Mem.free, Mem.update] using hb)
  · simp [Mem.free, Mem.update]; bomega
  · have e := h.rest
    have e' := hX.rest
    have hext := h.ext
    have hext' := hX.ext
    cases m₂; cases X; cases T
    simp only [Mem.free, Mem.update, Mem.mk.injEq] at e e' hext hext' ⊢
    simp_all
  · have := h.ext
    simpa [Mem.free, Mem.update, hX.ext] using this

/-- **A whole call**: the callee's parameter block, allocated and
initialised in `m`, whatever the body does in between that keeps it
(`Keeps m₁ m₂`), dies at the return: a scope of one block (`scope`). -/
theorem call {m m₂ : Mem} {size align : Nat} {ty : DeclTy} {kd : BlockKind} {n : Nat} {x : Int}
    (_hf : Mem.Fresh m)
    (h : Keeps (storeMem (m.alloc size align ty kd .unit false).1 m.next n x) m₂) :
    Keeps m (m₂.freeAll [m.next]) := by
  rw [storeMem_eq_setMem] at h
  exact scope ((OneMore.alloc m size align ty kd .unit false).setNew 0 _) h

/-- The frame with the definitions bound set to `X` on both sides. -/
theorem setExt {m m₂ : Mem} (h : Keeps m m₂) (X : String → Option (Nat × List ExtCall)) :
    Keeps { m with extCalls := X } { m₂ with extCalls := X } where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  rest := by
    have e := h.rest
    cases m; cases m₂
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7, h8⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7, h8⟩
  ext := rfl

end Keeps

theorem freeAll_setExt (X : String → Option (Nat × List ExtCall)) :
    ∀ (m : Mem) (bs : List BlockId), ({ m with extCalls := X } : Mem).freeAll bs = { m.freeAll bs with extCalls := X }
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · next blk hb =>
      have := freeAll_setExt X (m.free b blk) bs
      simp only [Mem.free, Mem.update] at this ⊢
      exact this
    · exact freeAll_setExt X m bs

/-- **The frame of a call that may call the environment** (module
documentation). -/
def KeepsE (m m₂ : Mem) : Prop := Keeps m { m₂ with extCalls := m.extCalls }

namespace KeepsE

theorem of_keeps {m m₂ : Mem} (h : Keeps m m₂) : KeepsE m m₂ := by
  unfold KeepsE; rw [← h.ext]; exact h

theorem refl {m : Mem} (h : Mem.Fresh m) : KeepsE m m := Keeps.refl h

theorem recordExt {m m₂ : Mem} (hk : KeepsE m m₂) (sym : String) (h : Nat) (c : ExtCall) :
    KeepsE m (m₂.recordExt sym h c) := hk

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : KeepsE m₁ m₂) (h₂ : KeepsE m₂ m₃) : KeepsE m₁ m₃ :=
  Keeps.trans h₁ (h₂.setExt m₁.extCalls)

theorem next_le {m m₂ : Mem} (h : KeepsE m m₂) : m.next ≤ m₂.next := by
  unfold KeepsE at h; exact h.next_le

theorem cellVal {m m₂ : Mem} (h : KeepsE m m₂) {b : BlockId} (hb : b < m.next) (n : Nat) (s : Bool) (al : Nat) :
    VerifiedCC.Logic.cellVal m₂ b n s al = VerifiedCC.Logic.cellVal m b n s al := by
  unfold KeepsE at h; exact h.cellVal hb n s al

theorem blocks_of {m m₂ : Mem} (hk : KeepsE m m₂) (hf : Mem.Fresh m) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : m₂.blocks b = some blk := by
  unfold KeepsE at hk; exact hk.blocks_of hf hb

/-- **A whole call** (`Keeps.call`). -/
theorem call {m m₂ : Mem} {size align : Nat} {ty : DeclTy} {kd : BlockKind} {n : Nat} {x : Int}
    (hf : Mem.Fresh m) (h : KeepsE (storeMem (m.alloc size align ty kd .unit false).1 m.next n x) m₂) :
    KeepsE m (m₂.freeAll [m.next]) := by
  have e : (storeMem (m.alloc size align ty kd .unit false).1 m.next n x).extCalls = m.extCalls := by
    unfold storeMem; split <;> rfl
  unfold KeepsE at h ⊢
  rw [e] at h
  have := Keeps.call hf h
  rwa [freeAll_setExt] at this

end KeepsE

/-- **A call that keeps `m` but for its placement constraints**: `m₂`
keeps `m` (`Keeps`) once its constraints are set back to `m`'s. The
relation allows any constraint list in `m₂`, one with `m`'s deleted
included: a callee that compares pointers adds constraints
(`Mem.observe`, `Observed`), and a use needing `m`'s constraints kept in
`m₂` needs that as a further premise. -/
def KeepsP (m m₂ : Mem) : Prop := Keeps m { m₂ with constraints := m.constraints }

/-- The frame with the constraints set to `cs` on both sides. -/
theorem Keeps.setCons {m m₂ : Mem} (h : Keeps m m₂) (cs : List PlaceCon) :
    Keeps { m with constraints := cs } { m₂ with constraints := cs } where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  rest := by
    have e := h.rest
    cases m; cases m₂
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, -, h5, h6, h7, h8⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, trivial, h5, h6, h7, h8⟩
  ext := h.ext

namespace KeepsP
variable {m m₂ m₃ : Mem}

theorem of_keeps (h : Keeps m m₂) : KeepsP m m₂ := by
  unfold KeepsP; rw [← h.constraints]; exact h

theorem refl (h : Mem.Fresh m) : KeepsP m m := of_keeps (Keeps.refl h)

/-- Kept, then observed (`Observed`: constraints added): kept but for
the constraints. -/
theorem of_observed (h : KeepsP m m₂) (ho : Observed m₂ m₃) : KeepsP m m₃ := by
  obtain ⟨cs, rfl, -⟩ := ho; exact h

theorem trans (h₁ : KeepsP m m₂) (h₂ : KeepsP m₂ m₃) : KeepsP m m₃ :=
  Keeps.trans h₁ (h₂.setCons m.constraints)

theorem of_keepsE (h₁ : KeepsP m m₂) (h₂ : Keeps m₂ m₃) : KeepsP m m₃ := h₁.trans (of_keeps h₂)

theorem next_le (h : KeepsP m m₂) : m.next ≤ m₂.next := (show Keeps _ _ from h).next_le

theorem old (h : KeepsP m m₂) {b : BlockId} (hb : b < m.next) : m₂.blocks b = m.blocks b := Keeps.old h b hb

theorem blocks_of (h : KeepsP m m₂) (hf : Mem.Fresh m) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : m₂.blocks b = some blk := Keeps.blocks_of h hf hb

theorem ext (h : KeepsP m m₂) : m₂.extCalls = m.extCalls := (show Keeps _ _ from h).ext

theorem cellVal (h : KeepsP m m₂) {b : BlockId} (hb : b < m.next) (n : Nat) (s : Bool) (al : Nat) :
    VerifiedCC.Logic.cellVal m₂ b n s al = VerifiedCC.Logic.cellVal m b n s al := Keeps.cellVal h hb n s al

/-- A memory kept but for its constraints reads alike (`Keeps.liveEq`). -/
theorem liveEq (hf : Mem.Fresh m) (h : KeepsP m m₂) : LiveEq m₂ m :=
  ⟨fun b hb => ((show Keeps _ _ from h).liveEq hf).1 b hb, ((show Keeps _ _ from h).liveEq hf).2⟩

end KeepsP

end VerifiedCC.Logic
