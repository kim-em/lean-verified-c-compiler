/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import VerifiedCC.Proof.CStep.ConstCover

/-!
# The memory bridge: the blocks a program store may write

A store, a copy and an environment write ask `Block.WritableAt` of the
bytes they write (C17 6.7.3p6, per bit, docs/design/C17-PROFILE.md
section 4.4). The bridge's invariants that keep read-only bytes away from
the blocks a store may write (`Avoids`, `HeapInv.homeW`, `InitInv`) select
those blocks by `wSel`: of a writable kind (`kindWritable`), and not
`const` at every bit by the declared type (`Block.allConstB`, the check
the lowering asks before it places an object read-only), so that a block
the lowering placed in `.rodata` is never selected and a store's
`Block.WritableBytes` selects its block (`wSel_of_writableBytes`).
-/

namespace VerifiedCC.Bridge

open C

/-- Whether objects of kind `k` are writable (`Block.isWritable`). -/
def kindWritable : BlockKind → Bool
  | .object w => w
  | .function _ _ => false

theorem isWritable_eq (blk : Block) : blk.isWritable = kindWritable blk.kind := by
  unfold Block.isWritable kindWritable; rfl

/-- The blocks a program store may write: of a writable kind, and not
every bit `const` by the declared type (`Block.allConstB`: an object the
lowering may place read-only). A store's `Block.WritableBytes` gives it
(`wSel_of_writableBytes`). -/
def wSel (blk : Block) : Bool := kindWritable blk.kind && !blk.allConstB

theorem wSel_of_writableBytes {blk : Block} {off n : Nat} (h : blk.WritableBytes off n) (hn : 0 < n)
    (hoff : off + n ≤ blk.size) : wSel blk = true := by
  simp only [wSel, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨by rw [← isWritable_eq]; exact h.1, Proof.CStep.Block.allConstB_false h hn (by omega)⟩

/-- A selector of blocks that depends only on their kind, declared type
and size, which the bridge's memory relations keep (`Keeps`,
`Persist`). -/
def SelOK (sel : Block → Bool) : Prop :=
  ∀ blk blk' : Block, blk'.kind = blk.kind → blk'.ty = blk.ty → blk'.size = blk.size → sel blk' = sel blk

theorem selOK_const (c : Bool) : SelOK fun _ => c := fun _ _ _ _ _ => rfl

theorem selOK_wSel : SelOK wSel := fun blk blk' hk ht hs => by
  simp only [wSel, Block.allConstB, hk, ht, hs]

end VerifiedCC.Bridge
