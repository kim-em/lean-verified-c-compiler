/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: the loader's writes (ledger 195 T a)

A dynamic loader that runs before the program writes the units' hidden
data objects that `Linked.loaderObjs` lists (`EnvOp.loaderWrite`,
`Block.loaderData`) until it hands control to the program
(`EnvOp.handoff`, `Mem.handedOff`; docs/C-SEMANTICS.md, *Linking*).
Tests of the definitions only; `scripts/mutation_check.py` checks that
they reject their mutations.

* before the handoff, a write of a listed object is a permitted
  operation, and the byte is there afterwards (`loader_write_before`);
* after the handoff the same write is not permitted, and is the
  environment's violation (`loader_write_after_handoff`);
* a second handoff is a violation too (`second_handoff_bad`);
* a write of an object the loader does not list is not permitted, and is
  a violation (`loader_write_unlisted`).
-/

namespace VerifiedCC.C.SemTestsLoader

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

/-- A private `int` of the units, the loader's data object `obj`. -/
def objBlk : Block := { blk0 fxInt 4 4 (.object true) .unit none false with loaderData := some "obj" }

/-- The memory with only `objBlk`, before the handoff. -/
def mL : Mem := mem1 objBlk

/-- **Before the handoff** the loader may write `obj`'s first byte, though
the block is private, and the byte is 5 afterwards. -/
theorem loader_write_before :
    Mem.EnvOps EnvSpec.any.imageArea mL [.loaderWrite "obj" 0 5] (mL.update 0 (Mem.setBytes objBlk 0 [.int 5])) ∧
      ((mL.update 0 (Mem.setBytes objBlk 0 [.int 5])).blocks 0).map (·.contents 0) = some (.int 5) := by
  refine ⟨.loaderWrite rfl rfl rfl rfl (by decide) (by writable_bytes) .nil, ?_⟩
  simp [mL, mem1, Mem.update, Mem.setBytes]

/-- **After the handoff** the same write is not permitted, and is the
environment's violation. -/
theorem loader_write_after_handoff :
    (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea mL [.handoff, .loaderWrite "obj" 0 5] m') ∧
      Mem.EnvBadOps EnvSpec.any.imageArea mL [.handoff, .loaderWrite "obj" 0 5] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .handoff rfl (.loaderWriteBad (.inl rfl))⟩
  cases h with
  | handoff _ h =>
    cases h with
    | loaderWrite h0 => exact absurd h0 (by decide)

/-- **A second handoff** is the environment's violation. -/
theorem second_handoff_bad : (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea mL [.handoff, .handoff] m') ∧
    Mem.EnvBadOps EnvSpec.any.imageArea mL [.handoff, .handoff] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .handoff rfl (.handoffBad rfl)⟩
  cases h with
  | handoff _ h =>
    cases h with
    | handoff h0 => exact absurd h0 (by decide)

/-- **An object the loader does not list** (`loaderData = none`) may not
be written, before the handoff too. -/
theorem loader_write_unlisted :
    (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea (mem1 (blk0 fxInt 4 4 (.object true) .unit none false))
      [.loaderWrite "obj" 0 5] m') ∧
    Mem.EnvBadOps EnvSpec.any.imageArea (mem1 (blk0 fxInt 4 4 (.object true) .unit none false)) [.loaderWrite "obj" 0 5] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .loaderWriteBad (.inr fun b blk hb hd _ => ?_)⟩
  · cases h with
    | loaderWrite _ hb hd =>
      simp only [mem1] at hb
      split at hb
      · cases hb; cases hd
      · cases hb
  · simp only [mem1] at hb
    split at hb
    · cases hb; cases hd
    · cases hb

end VerifiedCC.C.SemTestsLoader
