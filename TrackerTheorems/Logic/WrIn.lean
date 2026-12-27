/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK

/-!
# Writes into one block of the caller

`WrIn bd m m'`: `m'` is `m` with any number of writes of bytes into the
block `bd` (`setMem`, at any offsets), as a callee that fills an array
of its caller's through a pointer argument makes them (C17 6.5.2.2p4: the
callee receives the pointer's value, and writes through it to the
caller's object). Such a callee keeps the caller's memory with the
writes made (`Keeps m' M` for a `WrIn bd m m'`); the writes change only
`bd`'s bytes (`WrIn.blocks_ne`, `WrIn.flags`), and keep the counters,
the external definitions, freshness and soundness when `bd` is private
(`WrIn.memOK`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-- **`m'` is `m` with writes into block `bd`** (module documentation). -/
inductive WrIn (bd : BlockId) (m : Mem) : Mem → Prop
  | refl : WrIn bd m m
  | set {m' off bs} : WrIn bd m m' → AmbJoin m' (BytesAmb bs) → WrIn bd m (setMem m' bd off bs)

namespace WrIn

variable {bd : BlockId} {m m' : Mem}

theorem trans {m'' : Mem} (h₁ : WrIn bd m m') (h₂ : WrIn bd m' m'') : WrIn bd m m'' := by
  induction h₂ with
  | refl => exact h₁
  | set _ hj ih => exact .set ih hj

theorem next (h : WrIn bd m m') : m'.next = m.next := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_next, ih]

theorem clock (h : WrIn bd m m') : m'.clock = m.clock := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_clock, ih]

theorem extCalls (h : WrIn bd m m') : m'.extCalls = m.extCalls := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_extCalls, ih]

theorem blocks_ne (h : WrIn bd m m') {b : BlockId} (hb : b ≠ bd) : m'.blocks b = m.blocks b := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_blocks_ne hb, ih]

theorem fresh (h : WrIn bd m m') (hf : Mem.Fresh m) : Mem.Fresh m' := by
  induction h with
  | refl => exact hf
  | set _ _ ih => exact fresh_setMem ih _ _ _

/-- The writes change only `bd`'s bytes: its other fields are kept. -/
theorem flags (h : WrIn bd m m') {blk : Block} (hb : m.blocks bd = some blk) :
    ∃ blk', m'.blocks bd = some blk' ∧ { blk' with contents := blk.contents } = blk := by
  induction h with
  | refl => exact ⟨blk, hb, rfl⟩
  | @set m'' off bs _ _ ih =>
    obtain ⟨blk', hb', he⟩ := ih
    refine ⟨_, setMem_blocks_self hb', ?_⟩
    rw [← he]; rfl

theorem none_of (h : WrIn bd m m') (hm : m.blocks bd = none) : m'.blocks bd = none := by
  induction h with
  | refl => exact hm
  | set _ _ ih => exact setMem_none ih

/-- `bd` stays private. -/
theorem shared (h : WrIn bd m m') (hs : ∀ blk, m.blocks bd = some blk → blk.shared = false) :
    ∀ blk, m'.blocks bd = some blk → blk.shared = false := by
  intro blk hb
  cases hm : m.blocks bd with
  | none => rw [h.none_of hm] at hb; cases hb
  | some blk₀ =>
    obtain ⟨blk', hb', he⟩ := h.flags hm
    rw [hb] at hb'; cases hb'
    have := hs blk₀ hm
    rw [← he] at this; exact this

/-- **The writes keep soundness**, `bd` private. -/
theorem memOK (h : WrIn bd m m') (hok : MemOK m) (hs : ∀ blk, m.blocks bd = some blk → blk.shared = false) :
    MemOK m' := by
  induction h with
  | refl => exact hok
  | @set m'' off bs h' hj ih => exact ih.setMem (h'.shared hs) off bs hj

end WrIn

end VerifiedCC.Logic
