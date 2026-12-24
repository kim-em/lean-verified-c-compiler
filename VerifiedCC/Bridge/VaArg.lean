/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Instr

/-!
# The memory bridge: `va_arg`'s placement

`va_arg` reads `gp_offset` (or `fp_offset`) as an integer, and its
pointer members as pointers, in one step with the read of the argument
(`C.VaListGet`, `IR.InstrStep.vaArgReg` ...). A pointer fragment read as
an integer reveals its block, and the address revealed decides the
value, hence the rule. The IR's placed rule (`Cfg.Step.vaArgPlacedUB`,
as `C.RedUB.placed`) makes the read undefined unless it is defined for
every placement, so the bridge fixes the placement first: `fixA ta S m`
is `m` with the blocks of `S` placed at their target addresses, reached
from `m` by reveals (`revealMore_fixA`). At `fixA ta S m`, for `S` the
blocks the read reveals, the read reveals nothing new, and it is a read
from `m` that reveals those blocks at their target addresses
(`exposeFrags_back`, `revealFrags_back`, `decode_back`, ...): the same
memory, and so the same rest of the step.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {m : Mem} {f : FMem}

/-! ### Fixing addresses -/

/-- A block placed at its target address if it is in `S` and has none. -/
def fixBlk (ta : TA) (S : List BlockId) (b : BlockId) (blk : Block) : Block :=
  if b ∈ S ∧ blk.addr = none then { blk with addr := ta b } else blk

/-- `m` with the blocks of `S` that have no address placed at their
target addresses. -/
def fixA (ta : TA) (S : List BlockId) (m : Mem) : Mem :=
  { m with blocks := fun b => (m.blocks b).map (fixBlk ta S b) }

@[simp] theorem fixA_blocks (S : List BlockId) (m : Mem) (b : BlockId) :
    (fixA ta S m).blocks b = (m.blocks b).map (fixBlk ta S b) := rfl

theorem fixBlk_of_addr {S : List BlockId} {b : BlockId} {blk : Block} (h : blk.addr.isSome) :
    fixBlk ta S b blk = blk := by
  unfold fixBlk; rw [if_neg]; rintro ⟨-, h'⟩; simp [h'] at h

theorem fixBlk_of_not_mem {S : List BlockId} {b : BlockId} {blk : Block} (h : b ∉ S) :
    fixBlk ta S b blk = blk := by
  unfold fixBlk; rw [if_neg]; rintro ⟨h', -⟩; exact h h'

/-- `fixA` changes only addresses. -/
theorem fixBlk_eq (S : List BlockId) (b : BlockId) (blk : Block) :
    ∃ a, fixBlk ta S b blk = { blk with addr := a } := by
  unfold fixBlk; split
  · exact ⟨_, rfl⟩
  · exact ⟨blk.addr, rfl⟩

theorem fixBlk_addr_some {S : List BlockId} {b : BlockId} {blk : Block} {a : Nat} (h : blk.addr = some a) :
    (fixBlk ta S b blk).addr = some a := by
  rw [fixBlk_of_addr (by simp [h])]; exact h

theorem fixA_of_addressed {S : List BlockId} (h : ∀ b ∈ S, ∀ blk, m.blocks b = some blk → blk.addr.isSome) :
    fixA ta S m = m := by
  cases m with
  | mk blocks =>
    simp only [fixA, Mem.mk.injEq, and_true]
    funext b
    cases hb : blocks b with
    | none => rfl
    | some blk =>
      simp only [Option.map_some]
      unfold fixBlk; rw [if_neg]; rintro ⟨hm, hn⟩
      have := h b hm blk hb; simp [hn] at this

theorem fixA_nil (m : Mem) : fixA ta [] m = m := fixA_of_addressed (by simp)

theorem fixA_update (S : List BlockId) (m : Mem) (b : BlockId) (x : Block) :
    fixA ta S (m.update b x) = (fixA ta S m).update b (fixBlk ta S b x) := by
  simp only [fixA, Mem.update]
  congr 1; funext b'
  by_cases e : b' = b
  · subst e; simp
  · simp [e]

theorem fixA_commit (S : List BlockId) (m : Mem) (p : Ptr) (s : Bool) :
    fixA ta S (m.commit p s) = (fixA ta S m).commit p s := by
  cases p with
  | amb b₁ b₂ i sb =>
    have e : (fixA ta S m).choiceOf i = m.choiceOf i := rfl
    simp only [Mem.commit]; rw [e]
    by_cases h : m.choiceOf i = none
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]
  | _ => rfl

theorem fixA_commitAdd (S : List BlockId) (m : Mem) (p : Ptr) (k : Int) :
    fixA ta S (m.commitAdd p k) = (fixA ta S m).commitAdd p k := by
  unfold Mem.commitAdd; split
  · rfl
  · exact fixA_commit _ _ _ _

theorem fixA_bumpAmb (S : List BlockId) (m : Mem) : fixA ta S m.bumpAmb = (fixA ta S m).bumpAmb := rfl

theorem fixA_aliveB (S : List BlockId) (m : Mem) (b : BlockId) : (fixA ta S m).aliveB b = m.aliveB b := by
  simp only [Mem.aliveB, fixA_blocks]
  cases m.blocks b with
  | none => rfl
  | some blk => obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk; simp [e]

theorem fixA_blockSize (S : List BlockId) (m : Mem) (b : BlockId) : (fixA ta S m).blockSize b = m.blockSize b := by
  simp only [Mem.blockSize, fixA_blocks]
  cases m.blocks b with
  | none => rfl
  | some blk => obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk; simp [e]

theorem fixA_norm (S : List BlockId) (m : Mem) (p : Ptr) : (fixA ta S m).norm p = m.norm p := by
  cases p with
  | amb b₁ b₂ i s =>
    simp only [Mem.norm, fixA_aliveB, fixA_blockSize]; rfl
  | _ => rfl

theorem fixA_cons_skip {S : List BlockId} {b : BlockId} (h : ∀ blk, m.blocks b = some blk → blk.addr.isSome) :
    fixA ta (b :: S) m = fixA ta S m := by
  simp only [fixA]
  congr 1; funext b'
  cases hb : m.blocks b' with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases e : b' = b
    · subst e; rw [fixBlk_of_addr (h blk hb), fixBlk_of_addr (h blk hb)]
    · unfold fixBlk; simp [e]

theorem fixA_cons_fresh {S : List BlockId} {b : BlockId} {blk : Block} {a : Nat} (hb : m.blocks b = some blk)
    (hn : blk.addr = none) (ha : ta b = some a) :
    fixA ta (b :: S) m = fixA ta S (m.update b { blk with addr := some a }) := by
  simp only [fixA, Mem.update]
  congr 1; funext b'
  by_cases e : b' = b
  · subst e; simp only [hb, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [fixBlk_of_addr (S := S) (b := b') (blk := { blk with addr := some a }) (by simp)]
    unfold fixBlk; simp [hn, ha]
  · simp only [e, ↓reduceIte]
    cases m.blocks b' with
    | none => rfl
    | some blk' => simp only [Option.map_some, Option.some.injEq]; unfold fixBlk; simp [e]

namespace MemInv

/-- **Placing blocks at their target addresses** is a reveal
(`Mem.RevealMore`), keeping the invariant. -/
theorem revealMore_fixA : ∀ (S : List BlockId) {m : Mem}, MemInv ta m f →
    Mem.RevealMore m (fixA ta S m) ∧ MemInv ta (fixA ta S m) f ∧ Grow m (fixA ta S m)
  | [], m, hI => by rw [fixA_nil]; exact ⟨.refl, hI, Grow.refl m⟩
  | b :: S, m, hI => by
    cases hb : m.blocks b with
    | none =>
      rw [fixA_cons_skip (by simp [hb])]; exact revealMore_fixA S hI
    | some blk =>
      cases hn : blk.addr with
      | some a' =>
        rw [fixA_cons_skip (by simp [hb, hn])]; exact revealMore_fixA S hI
      | none =>
        obtain ⟨a, hta, -⟩ := hI.placed b blk hb
        rw [fixA_cons_fresh hb hn hta]
        by_cases hal : blk.alive = true
        · obtain ⟨a₁, m₁, hta₁, hR, hI₁, hg₁, -⟩ := hI.reveal_exists hb hal
          rw [hta] at hta₁; cases hta₁
          have e : m₁ = m.update b { blk with addr := some a } := by
            cases hR with
            | known hb' _ ha' => rw [hb] at hb'; cases hb'; rw [hn] at ha'; cases ha'
            | fresh hb' _ _ _ => rw [hb] at hb'; cases hb'; rfl
          subst e
          obtain ⟨h₁, h₂, h₃⟩ := revealMore_fixA S hI₁
          exact ⟨.step hR h₁, h₂, hg₁.trans h₃⟩
        · have hl : ¬ Mem.LivePtr m (.blk b 0 .whole) := by
            rintro ⟨blk', hb', ha'⟩; rw [hb] at hb'; cases hb'; simp [hal] at ha'
          obtain ⟨m₁, hD, hI₁, hg₁⟩ := hI.revealDead_exists hl
          have e : m₁ = m.update b { blk with addr := some a } := by
            cases hD with
            | known hb' _ ha' => rw [hb] at hb'; cases hb'; rw [hn] at ha'; cases ha'
            | @fresh _ _ _ _ a₂ hb' _ _ _ =>
              rw [hb] at hb'; cases hb'
              have := hI₁.revealed b _ a₂ (Mem.update_self _ _ _) rfl
              rw [hta] at this; cases this; rfl
            | none hb' => rw [hb] at hb'; cases hb'
            | other h => exact absurd rfl (h b 0 .whole)
          subst e
          obtain ⟨h₁, h₂, h₃⟩ := revealMore_fixA S hI₁
          exact ⟨.dead hD h₁, h₂, hg₁.trans h₃⟩

end MemInv

end VerifiedCC.Bridge
