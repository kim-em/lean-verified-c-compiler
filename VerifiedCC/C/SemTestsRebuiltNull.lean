/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# A rebuilt pointer's test against null after its block dies (issue #805)

Definitions-only tests of the memory model for a pointer that a unit
loads from foreign integer bytes (a foreign thread-local's, or a foreign
data object's, initial pointer one past a private foreign object, which
has no block). The fixture: the address is `0x2000`, where an exposed
live object `n` (block 0, 4 bytes) begins. `Mem.IntToPtr` rebuilds the
address as `n`'s start (`rebuilt_into_neighbour`). While `n` lives, the
rebuilt pointer compares unequal to null (`rebuilt_ne_null_live`). Once
`n` has died, no `Mem.PtrEq` outcome exists for it against null
(`rebuilt_null_after_death_stuck`), so `Red.ptrEq` has no step, although
in C17 the original pointer is still one past a live object, and
`p != 0` is defined and true (6.2.4p2, 6.5.6p8, 6.5.9p6):
docs/C-SEMANTICS.md, *Restrictions*, 7, and `docs/TRUST.md`'s
foreign-TLS premise.
-/

namespace VerifiedCC.C.SemTestsRebuiltNull

open VerifiedCC.C

/-- `n`, the exposed object at `0x2000`, live or dead. -/
def nBlk (alive : Bool) : Block :=
  { size := 4, align := 4, contents := fun _ => .int 0, alive := alive, addr := some 0x2000,
    exposed := true, born := 0, died := if alive then none else some 1, volatile := [] }

/-- The memory with `n` only. -/
def nm (alive : Bool) : Mem :=
  { blocks := fun b => if b = 0 then some (nBlk alive) else none,
    next := 1, clock := 2, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem n_only_cand (alive : Bool) (b : BlockId) (blk : Block) (a : Nat) :
    Mem.Cand (nm alive) 0x2000 b blk a → b = 0 := by
  rintro ⟨hb, -⟩
  by_cases h : b = 0
  · exact h
  · simp [nm, h] at hb

/-- **The address is rebuilt as `n`'s start** while `n` lives
(`Mem.IntToPtr.one`): the original object has no block, so `n` is the
only candidate. -/
theorem rebuilt_into_neighbour : (nm true).IntToPtr (BitVec.ofNat 64 0x2000) (.blk 0 0) :=
  .one (blk := nBlk true) (a := 0x2000) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    (n_only_cand true)

/-- While `n` lives, the rebuilt pointer compares unequal to null. -/
theorem rebuilt_ne_null_live : (nm true).PtrEq (.blk 0 0) (.addr 0) false := by
  have hl : Mem.LivePtr (nm true) (.blk 0 0) := ⟨nBlk true, rfl, rfl⟩
  have h := Mem.PtrEq.known (m := nm true) (p := .blk 0 0) (q := .addr 0) (a₁ := 0x2000) (a₂ := 0)
    hl trivial (fun b o₁ o₂ h => by cases h.2) rfl rfl
  simpa using h

/-- **Once `n` has died, the test against null has no outcome**: every
`Mem.PtrEq` rule needs both pointers live (`Mem.LivePtr`), so the
comparison is stuck where C17 defines it. -/
theorem rebuilt_null_after_death_stuck (r : Bool) : ¬ (nm false).PtrEq (.blk 0 0) (.addr 0) r := by
  intro h
  have hl : ¬ Mem.LivePtr (nm false) (.blk 0 0) := by
    rintro ⟨blk, hb, ha⟩
    simp [nm] at hb; subst hb; simp [nBlk] at ha
  cases h with
  | known hp => exact hl hp
  | unknownNe hp => exact hl hp
  | unknownMay hp => exact hl hp

/-- The rebuilt pointer is a block pointer, which `Mem.norm` leaves as it
is, so `Red.ptrEq` asks exactly the `Mem.PtrEq` above. -/
theorem rebuilt_norm (alive : Bool) : (nm alive).norm (.blk 0 0) = .blk 0 0 := rfl

end VerifiedCC.C.SemTestsRebuiltNull
