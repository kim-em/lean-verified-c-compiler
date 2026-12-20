/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK

/-!
# Observed memories between calls

A condition that compares pointers into one live block ends in an
observed memory (`Observed`, `VerifiedCCLogic/Cond.lean`): the same
blocks, with constraints added that hold in every placement. Such a
memory keeps the invariants of a whole program (`MemOK.observed`), and
an observation made inside a call is one of the caller's memory, before
the call's frame (`Keeps.observed`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

namespace Observed

variable {m m' : Mem}

theorem fresh (ho : Observed m m') (h : Mem.Fresh m) : Mem.Fresh m' := by
  intro b hb; rw [ho.blocks]; exact h b (ho.next ▸ hb)

/-- A block alive in `m` is below `next`. -/
theorem lt_next (hf : Mem.Fresh m) {b : BlockId} (hb : m.isAlive b) : b < m.next := by
  obtain ⟨blk, hb, -⟩ := hb
  exact Nat.lt_of_not_le fun hle => by rw [hf b hle] at hb; cases hb

theorem consBelow (ho : Observed m m') (hf : Mem.Fresh m) {N : Nat} (hN : m.next ≤ N) (h : ConsBelow m N) :
    ConsBelow m' N := by
  obtain ⟨cs, hc, hcs⟩ := ho.constraints
  intro c hcm
  rw [hc] at hcm
  rcases List.mem_append.mp hcm with hcm | hcm
  · obtain ⟨b, o₁, o₂, hal, rfl⟩ := hcs c hcm
    have := Nat.lt_of_lt_of_le (lt_next hf hal) hN
    exact ⟨this, this⟩
  · exact h c hcm

theorem minv (ho : Observed m m') (h : MInv m) : MInv m' where
  bounded := ho.fresh h.bounded
  died b blk hb := h.died b blk (ho.blocks ▸ hb)
  consistent := by obtain ⟨pl, hpl⟩ := h.consistent; exact ⟨pl, (ho.consistent_iff pl).mpr hpl⟩

theorem clocked (ho : Observed m m') (h : Clocked m) : Clocked m' := by
  intro b blk d hb hd; rw [ho.clock]; exact h b blk d (ho.blocks ▸ hb) hd

end Observed

/-- **An observed memory keeps the invariants of a whole program.** -/
theorem MemOK.observed {m m' : Mem} (h : MemOK m) (ho : Observed m m') : MemOK m' where
  minv := ho.minv h.minv
  clocked := ho.clocked h.clocked
  cons := ho.next ▸ ho.consBelow h.fresh (Nat.le_refl _) h.cons
  exposed b blk hb := h.exposed b blk (ho.blocks ▸ hb)
  words b blk i p hb hs hi hp b₀ hpb := by
    obtain ⟨blk₀, hb₀, hs₀⟩ := h.words b blk i p (ho.blocks ▸ hb) hs hi hp b₀ hpb
    exact ⟨blk₀, by rw [ho.blocks]; exact hb₀, hs₀⟩

/-- **An observation inside a call is one of the caller's memory**: a
call from `m₀` that kept its frame (`Keeps`) and then observed ends in
the memory of a call that kept the frame of `m₀` observed. -/
theorem Keeps.observed {m₀ m₁ m₂ : Mem} (hk : Keeps m₀ m₁) (ho : Observed m₁ m₂) :
    ∃ m₀', Observed m₀ m₀' ∧ Keeps m₀' m₂ := by
  obtain ⟨cs, rfl, hcs⟩ := ho
  have hcon : m₁.constraints = m₀.constraints := by
    have := congrArg Mem.constraints hk.rest; simpa using this
  refine ⟨{ m₀ with constraints := cs ++ m₀.constraints }, ⟨cs, rfl, fun c hc => ?_⟩, ?_⟩
  · obtain ⟨b, o₁, o₂, ⟨blk, hb, hal⟩, rfl⟩ := hcs c hc
    refine ⟨b, o₁, o₂, ⟨blk, ?_, hal⟩, rfl⟩
    by_cases hlt : b < m₀.next
    · rw [← hk.old b hlt]; exact hb
    · rw [(hk.dead b blk (Nat.le_of_not_lt hlt) hb).1] at hal; cases hal
  · refine ⟨hk.next_le, hk.old, hk.dead, hk.priv, fun b hb => hk.fresh b hb, hk.clock_le, ?_, hk.ext⟩
    have hr := hk.rest
    rw [← hcon]
    conv => rhs; rw [← hr]

end VerifiedCC.Logic
