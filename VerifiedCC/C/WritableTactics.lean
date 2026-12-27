/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableFacts

/-!
# Tactics closing writability goals of concrete test blocks

`writable_bytes`, `env_writable`, `zero_dst` and `bf_writable`, over the lemmas of
`VerifiedCC/C/WritableFacts.lean`. They live apart from those lemmas so
that `WritableFacts` holds no syntax quotation and can name a mutation's
killing lemma (docs/design/MUTATIONS.md).
-/

/-- Closes `blk.WritableBytes off n` for a concrete block of writable
storage with no `const` part (`Block.writableBytes_of_constFree`). -/
macro "writable_bytes" : tactic =>
  `(tactic| exact VerifiedCC.C.Block.writableBytes_of_constFree (by decide) (by decide +kernel) _ _)

/-- Closes `blk.EnvWritable off`, the environment's write check, for a
concrete block of writable storage with no `const` part that is no
returned call out's result buffer (`Block.envNoWrite`). -/
macro "env_writable" : tactic =>
  `(tactic| exact ⟨VerifiedCC.C.Block.writableBytes_of_constFree (by decide) (by decide +kernel) _ _, rfl⟩)

/-- Closes `Mem.ZeroDst`'s block check for a concrete block of writable
storage with no `const` part (`Block.zeroDst_of_constFree`). -/
macro "zero_dst" : tactic =>
  `(tactic| exact VerifiedCC.C.Block.zeroDst_of_constFree (by decide) (by decide +kernel))

/-- Closes `blk.BFWritable bf o` for a concrete block of writable storage
with no `const` part (`Block.writableAt_of_constFree`). -/
macro "bf_writable" : tactic =>
  `(tactic| exact VerifiedCC.C.Block.writableAt_of_constFree (by decide) (by decide +kernel) _ _ _)
