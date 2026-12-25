/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Init
import VerifiedCC.Bridge.Inv

/-!
# The memory bridge: tests of the startup relation

The bridge asks the loaded flat memory to map the stack, not the 16 bytes
below it: in a loaded image those bytes are the start of the guard, which
the loader leaves unmapped (`X64.Loaded.guard`, with `Open.Boundary.guard`
putting at least a page of guard below the stack). `guard_unmapped_init`
is a startup relation (`InitInv`) for a flat memory that maps exactly the
stack, and `guard_unmapped_stackMapped` the invariant's `StackMapped` for
it; with the bound `FL.stackLo - 16` both are false (the byte at
`stackLo - 16` is unmapped).
-/

namespace VerifiedCC.Bridge.InitTests

open VerifiedCC.Bridge VerifiedCC.C VerifiedCC.IR

/-- A layout with the stack at `[0x2000, 0x3000)` and no symbols. -/
def FL0 : FlatLayout where
  symAddr _ := none
  frame _ := none
  stackLo := 0x2000
  top := 0x3000
  vols := []

/-- A loaded flat memory mapping exactly the stack: the guard below it,
from `0x1000`, is unmapped. -/
def f0 : Flat.FMem := fun x => if 0x2000 ≤ x ∧ x < 0x3000 then some 0 else none

/-- The startup memory of no units: no block. -/
def m0 : Mem := { Mem.empty with clock := 1 }

theorem guard_byte_unmapped : f0 (FL0.stackLo - 16) = none := by decide

/-- **A startup relation with the guard unmapped**: no units, no blocks,
the flat memory mapping exactly the stack. -/
theorem guard_unmapped_init : InitInv (genvOf []) [] FL0 (fun _ => none) m0 f0 where
  mem := {
    alloc := fun b => by simp [m0, Mem.empty]
    placed := fun _ _ h => by simp [m0, Mem.empty] at h
    pos := fun _ _ h => by simp [m0, Mem.empty] at h
    revealed := fun _ _ _ h => by simp [m0, Mem.empty] at h
    exposed := fun _ _ h => by simp [m0, Mem.empty] at h
    disjoint := fun _ _ _ _ _ _ _ h => by simp [m0, Mem.empty] at h
    contents := fun _ _ _ _ h => by simp [m0, Mem.empty] at h
    born := fun _ _ h => by simp [m0, Mem.empty] at h
    died := fun _ _ _ h => by simp [m0, Mem.empty] at h
    aliveIff := fun _ _ h => by simp [m0, Mem.empty] at h
    cons := fun _ h => by simp [m0, Mem.empty] at h }
  sym := fun _ _ h => by simp [genvOf, Cfg.syms, dedup] at h
  onlySyms := fun _ h => by simp [m0, Mem.empty] at h
  stack := fun _ _ _ h => by simp [m0, Mem.empty] at h
  stackMapped := fun x h1 h2 => by
    simp only [FL0] at h1 h2
    simp [f0, h1, h2]
  unitOwned := fun _ _ _ h => by simp [m0, Mem.empty] at h
  unrevealedUnit := fun _ _ h => by simp [m0, Mem.empty] at h
  readOnly := fun _ _ _ _ h => by simp [m0, Mem.empty] at h
  funcs := fun _ _ _ _ h => by simp [m0, Mem.empty] at h
  symSize := fun _ _ h => by simp [m0, Mem.empty] at h
  notHeap := fun _ _ h => by simp [m0, Mem.empty] at h
  writableW := fun _ _ _ h => by simp [m0, Mem.empty] at h
  vol := fun _ _ _ _ h => by simp [m0, Mem.empty] at h
  cover := fun _ _ _ _ _ h => by simp [m0, Mem.empty] at h

/-- The invariant's `StackMapped` holds of the same memory. -/
theorem guard_unmapped_stackMapped : StackMapped FL0 f0 := fun x h1 h2 => by
  simp only [FL0] at h1 h2
  simp [f0, h1, h2]

end VerifiedCC.Bridge.InitTests
