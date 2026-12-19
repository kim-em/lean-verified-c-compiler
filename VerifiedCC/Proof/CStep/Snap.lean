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

/-! ### Recording a return's mask (#699)

`Mem.recordRet` changes only `retMasks` and `handoffViews`, which
`SnapOK`, `MInv` and the current shared view do not read (a user's `CImplementsFrom` invariant may, so
such a proof asks that it be kept by `recordRet`, as
`SemTestsCallSpec.h_keeps_of` does). -/

theorem snapOK_recordRet {m : Mem} {s : Snapshot} : m.recordRet.SnapOK s ↔ m.SnapOK s := Iff.rfl

/-- `snapOf m` holds only the bytes `m` shares, so their mask keeps it. -/
theorem snapOf_restrict (m : Mem) : Snapshot.restrict (snapOf m) m.sharedMask = snapOf m := by
  classical
  funext x
  by_cases h : ∃ b blk base, SharedAt m x b blk base
  · simp [Snapshot.restrict, Mem.sharedMask, h]
  · simp [Snapshot.restrict, Mem.sharedMask, h, snapOf]

/-! ### The projected history (#699)

`histViewOf` keeps every event but a return's snapshot: the shape facts
a contract that reads the trace's events, not its snapshots, needs. -/

/-- The head of a projected trace: its own event, or the return with
another snapshot. -/
theorem histViewOf_cons (ms : List (Nat → Prop)) (e : Event) (t : List Event) :
    ∃ e' ms', histViewOf ms (e :: t) = e' :: histViewOf ms' t ∧
      ∀ v, (∃ s, e = .retOut v s) ↔ (∃ s, e' = .retOut v s) := by
  cases e
  case retOut v s => cases ms <;> exact ⟨_, _, rfl, fun w => by simp⟩
  all_goals exact ⟨_, ms, by cases ms <;> rfl, fun _ => Iff.rfl⟩

theorem histViewOf_eq_nil {ms : List (Nat → Prop)} {l : List Event} : histViewOf ms l = [] ↔ l = [] := by
  cases l with
  | nil => exact ⟨fun _ => rfl, fun _ => by cases ms <;> rfl⟩
  | cons e t => obtain ⟨e', ms', h, -⟩ := histViewOf_cons ms e t; simp [h]

/-- A projected trace ending with a return of `v` is a trace ending with
one. -/
theorem histViewOf_snoc_retOut : ∀ {ms : List (Nat → Prop)} {l pre : List Event} {v : Option AbiVal} {sn : Snapshot},
    histViewOf ms l = pre ++ [.retOut v sn] → ∃ pre' sn', l = pre' ++ [.retOut v sn']
  | ms, [], pre, _, _, h => by
    rw [show histViewOf ms [] = [] by cases ms <;> rfl] at h
    cases pre <;> simp at h
  | ms, e :: t, pre, v, sn, h => by
    obtain ⟨e', ms', he, hs⟩ := histViewOf_cons ms e t
    rw [he] at h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      obtain rfl := histViewOf_eq_nil.1 ht
      obtain ⟨s, rfl⟩ := (hs v).2 ⟨sn, rfl⟩
      exact ⟨[], s, rfl⟩
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨pre', sn', rfl⟩ := histViewOf_snoc_retOut h.2
      exact ⟨e :: pre', sn', rfl⟩

end VerifiedCC.Proof.CStep
