/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Access
import VerifiedCC.IR.Cfg.Flat

/-!
# The memory bridge: initial memories

`Bridge.InitRel genv gs FL m₀ f₀` relates a startup block memory `m₀`
(`C.InitMem`) to the loaded flat memory `f₀` (`docs/design/COMPILER-ARCH.md`,
*The memory bridge*, *Statement*): there is a target placement `ta`
putting each symbol's block at the symbol's address in the layout, under
which the memory invariant holds; no block meets the stack (or the 16
bytes below it), which is mapped; the units' blocks lie in the memory the
units own (`Owned`), and every block whose address the source has not
revealed is the units'. `genv` is the block of each symbol in the block
semantics of `Cfg` (the startup memory has one block per symbol,
`C.InitMem.blocks`).

`Bridge.correct` (owed) is to state, for `FL.WF gs`,
`InitRel genv gs FL m₀ f₀ → Refines (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)
(Cfg.lts gs E) (.wait [] m₀)`, and `Bridge.init` (owed) that a loaded
image of the emitted units has such an `m₀`; both wait for `Cfg.lts`
(lane B) and `Emit.data` (lane E).
-/

namespace VerifiedCC.Bridge

open C Flat IR.Cfg

/-- The relation between startup memories, for a given target placement. -/
structure InitInv (genv : C.Sym → Option BlockId) (gs : List IR.Cfg.Unit) (FL : FlatLayout) (ta : TA)
    (m₀ : Mem) (f₀ : FMem) : Prop where
  mem : MemInv ta m₀ f₀
  /-- Each symbol's block is at the symbol's address. -/
  sym : ∀ s b, genv s = some b → (m₀.blocks b).isSome ∧ ta b = FL.symAddr s
  /-- Every block is a symbol's. -/
  onlySyms : ∀ b, (m₀.blocks b).isSome → ∃ s, genv s = some b
  /-- The stack, and the 16 bytes below it, are free of blocks and mapped. -/
  stack : Clear ta m₀ (FL.stackLo - 16) FL.top
  stackMapped : ∀ x, FL.stackLo - 16 ≤ x → x < FL.top → (f₀ x).isSome
  /-- The units' blocks are in the memory the units own. -/
  unitOwned : ∀ b blk a, m₀.blocks b = some blk → blk.owner = .unit → ta b = some a →
    ∀ i, i < blk.size → Owned gs FL (a + i)
  /-- Unrevealed blocks are the units'. -/
  unrevealedUnit : ∀ b blk, m₀.blocks b = some blk → blk.addr = none → blk.owner = .unit
  /-- No writable object meets a read-only byte (the read-only objects'
  blocks are not writable). -/
  readOnly : ∀ b blk a i, m₀.blocks b = some blk → blk.alive = true → blk.isObject = true →
    blk.isWritable = true → ta b = some a → i < blk.size → IR.Cfg.readOnlyB gs FL (a + i) = false

/-- The relation between startup memories. -/
def InitRel (genv : C.Sym → Option BlockId) (gs : List IR.Cfg.Unit) (FL : FlatLayout) (m₀ : Mem)
    (f₀ : FMem) : Prop :=
  ∃ ta, InitInv genv gs FL ta m₀ f₀

/-- Live blocks not yet revealed are the units', and the units' blocks
are in the memory they own: the environment's allocations, which avoid
that memory, avoid the unrevealed blocks (`MemInv.envOps`). -/
theorem covered_of_owned {ta : TA} {m : Mem} {O : Nat → Prop}
    (hown : ∀ b blk a, m.blocks b = some blk → blk.owner = .unit → ta b = some a → ∀ i, i < blk.size → O (a + i))
    (hunr : ∀ b blk, m.blocks b = some blk → blk.addr = none → blk.owner = .unit) : Covered ta m O :=
  fun b blk a hb _ hadd hta i hi => hown b blk a hb (hunr b blk hb hadd) hta i hi

theorem InitInv.covered {genv : C.Sym → Option BlockId} {gs : List IR.Cfg.Unit} {FL : FlatLayout} {ta : TA}
    {m₀ : Mem} {f₀ : FMem} (h : InitInv genv gs FL ta m₀ f₀) : Covered ta m₀ (Owned gs FL) :=
  covered_of_owned h.unitOwned h.unrevealedUnit

end VerifiedCC.Bridge
