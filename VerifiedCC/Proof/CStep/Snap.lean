/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem

/-!
# The snapshot at a return to the environment exists

`C.Step.retOut` (and the `Lc` and `Cfg` rules after it) takes a snapshot
`s` with `Mem.SnapOK m s` (#36's snapshot part). Under the memory
invariant (`MInv`: live blocks are placed disjointly), one exists:
`snapOf m` maps each byte of a live shared object to its integer value
(any byte where that is undefined), and every other address to `none`.
Two live shared objects never hold one address (`sharedAt_unique`), so
the choice is the object's.

Used by the C progress proof (`SInvAt.progress`); `Lc`'s progress
takes its witness from the matching C step.
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem

/-- Two live shared objects at one address are the same block. -/
theorem sharedAt_unique {m : Mem} (hw : MInv m) {b b' : BlockId} {blk blk' : Block} {base base' : Nat}
    {x : Nat} (h : SharedAt m x b blk base) (h' : SharedAt m x b' blk' base') :
    b = b' ∧ blk = blk' ∧ base = base' := by
  obtain ⟨hb, hal, -, -, had, hlo, hhi⟩ := h
  obtain ⟨hb', hal', -, -, had', hlo', hhi'⟩ := h'
  obtain ⟨pl, hpl, hdis, -⟩ := hw.consistent
  have hp := (hpl b blk hb).2.2.2 base had
  have hp' := (hpl b' blk' hb').2.2.2 base' had'
  by_cases hbb : b = b'
  · subst hbb
    rw [hb] at hb'; cases hb'
    rw [had] at had'; cases had'
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have hd : blk.died = none := hw.died b blk hb hal
    have hd' : blk'.died = none := hw.died b' blk' hb' hal'
    have ho : lifetimesOverlap blk blk' := by simp [lifetimesOverlap, hd']
    have ho' : lifetimesOverlap blk' blk := by simp [lifetimesOverlap, hd]
    rcases hdis b b' blk blk' hbb hb hb' ho ho' with h | h <;> omega

/-- A snapshot of `m`: each byte of a live shared object, its integer
value (`0` where that is undefined); `none` elsewhere. -/
noncomputable def snapOf (m : Mem) : Snapshot := fun x => by
  classical
  exact if h : ∃ b blk base, SharedAt m x b blk base then
    some ((intByte m (h.choose_spec.choose.contents (x - h.choose_spec.choose_spec.choose))).getD 0)
  else none

/-- `snapOf m` is a snapshot of `m`. -/
theorem snapOK_snapOf {m : Mem} (hw : MInv m) : m.SnapOK (snapOf m) := by
  classical
  intro x b blk base hs
  have he : ∃ b blk base, SharedAt m x b blk base := ⟨b, blk, base, hs⟩
  refine ⟨_, by simp only [snapOf, he, ↓reduceDIte]; rfl, fun w hw' => ?_⟩
  obtain ⟨-, hblk, hbase⟩ := sharedAt_unique hw he.choose_spec.choose_spec.choose_spec hs
  have key : ∀ (X : Block) (Y : Nat), X = blk → Y = base → (intByte m (X.contents (x - Y))).getD 0 = w := by
    rintro _ _ rfl rfl; rw [hw']; rfl
  exact key _ _ hblk hbase

/-- With no live shared object, every snapshot is one. -/
theorem snapOK_of_noShared {m : Mem} (h : ∀ x b blk base, ¬ SharedAt m x b blk base) (s : Snapshot) :
    m.SnapOK s :=
  fun x b blk base hs => absurd hs (h x b blk base)

/-- A snapshot exists. -/
theorem snapOK_exists {m : Mem} (hw : MInv m) : ∃ s, m.SnapOK s := ⟨_, snapOK_snapOf hw⟩

end VerifiedCC.Proof.CStep
