/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Access
import VerifiedCC.Bridge.WSel
import VerifiedCC.IR.Cfg.Flat

/-!
# The memory bridge: initial memories

`Bridge.InitRel genv gs FL m₀ f₀` relates a startup block memory `m₀`
(`C.InitMem`) to the loaded flat memory `f₀` (`docs/design/COMPILER-ARCH.md`,
*The memory bridge*, *Statement*): there is a target placement `ta`
putting each symbol's block at the symbol's address in the layout, under
which the memory invariant holds; no live block meets the stack (or the
profile's exclusion below it, `FlatProfile.excl`), and the stack is
mapped; the units' blocks lie in the memory the
units own (`Owned`), and every block whose address the source has not
revealed is the units'. `genv` is the block of each symbol in the block
semantics of `Cfg` (the startup memory has one block per symbol,
`C.InitMem.blocks`).

`Bridge.Correct` (`Bridge/Correct.lean`) is stated from `InitRel`, and
`Bridge.init` (`Bridge/Start.lean`) establishes it from a startup memory
of the units' shape and the loaded data image.
-/

namespace VerifiedCC.Bridge

open C Flat IR.Cfg

/-- The block of each symbol: its index among the units' symbols (the
blocks `Cfg.resolve` names). -/
def genvOf (gs : List IR.Cfg.Unit) (s : C.Sym) : Option BlockId :=
  if s ∈ IR.Cfg.syms gs then some ((IR.Cfg.syms gs).idxOf s) else none

theorem resolve_eq_genvOf (gs : List IR.Cfg.Unit) (u : Nat) (r : IR.SymRef) :
    IR.Cfg.resolve gs u r = genvOf gs (IR.Cfg.symOfRef u r) := rfl

/-- What a function block says about its symbol: defined by unit `u` as
`fn` (`some u`), or the environment's (`none`). -/
def FunKindOK (gs : List IR.Cfg.Unit) (s : C.Sym) : Option Nat → String → Prop
  | some u, x => ∃ fn, findDef gs s = some (u, fn) ∧ funcIn gs u x = some fn
  | none, x => findDef gs s = none ∧ s.unit = none ∧ s.name = x

/-- Function blocks are the blocks (`genv`) of the units' function
symbols, alive, not the environment's allocations, at their symbols'
addresses, and say whether a unit defines the function. -/
def FunInv (genv : C.Sym → Option BlockId) (gs : List IR.Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) : Prop :=
  ∀ b blk uo x, m.blocks b = some blk → blk.kind = .function uo x →
    blk.alive = true ∧ blk.owner ≠ .envHeap ∧ ∃ s, genv s = some b ∧ ta b = FL.symAddr s ∧
      isFuncSym gs s = true ∧ FunKindOK gs s uo x

/-- Every byte of `V` inside a live object is a byte of that object with
a volatile bit (`Block.VolBits`, of its declared type): of the layout's
volatile bytes (`FlatLayout.volB`), which the flat machine's ordinary
accesses refuse (`Cfg.ordReserved`; volatile part (c), c-1c-ii-b). -/
def VolAt (ta : TA) (m : Mem) (V : Nat → Bool) : Prop :=
  ∀ b blk a i, m.blocks b = some blk → blk.alive = true → blk.isObject = true → ta b = some a →
    i < blk.size → V (a + i) = true → blk.VolBits i 1 (fun _ => 255)

/-- **The other direction of `VolAt`**: every volatile bit of a live
object (`Block.VolatileAt`) lies at a byte of `V`. With `VolAt`, an
atomic access whose span is in bounds of a live object, at the address
`ta` gives it, hits a volatile bit of the object (`¬ IR.NoVolHit`)
exactly when its flat bytes touch `V` (`FAct.atomHit`, the address its
pointer expression evaluates to; docs/design/ATOMICS.md, A5-1c-iii): an
ordinary block step of it has no flat hit (`instr_atomHit`), and a hit
step has one (`atomVol_atomHit`). At startup it holds of the layout's
static volatile bytes (`FlatLayout.volB`; `InitInv.cover`): a static
object's volatile bits, an object the environment supplies included
(`C.InitBlock.objEnv`), are in its symbol's volatile range
(`StartBlock.cover`, `Main.vols_cover`). While the program runs it holds
of the static and the live frames' volatile bytes (`Cfg.volAllB`), as
the bridge derives from `VolCoverStk` and the stack's shape
(`Bridge/FrameVol.lean`). -/
def VolCover (ta : TA) (m : Mem) (V : Nat → Bool) : Prop :=
  ∀ b blk a j k, m.blocks b = some blk → blk.alive = true → blk.isObject = true → ta b = some a →
    blk.VolatileAt j k → V (a + j) = true

/-- **Where the volatile bits of the live objects are**, as the frame
invariant keeps it (`FrameInv.cover`): at a byte of the layout's static
volatile ranges (`FlatLayout.volB`), or at a stack byte of a block that
is no allocation of the environment (the third volatile flip: a slot's
declared type may have volatile bits). The predicate alone does not
make such a block a slot instance; with the stack's shape (`StackOwn`,
`ActRel`) `run_volCover` shows it is one, and so gives `VolCover` of
the static and the live frames' volatile bytes (`Cfg.volAllB`;
`Bridge/FrameVol.lean`), with no premise that the units' slots have no
volatile bits. The environment's new blocks have no declared type, a
variadic area and a function block have none either. -/
def VolCoverStk (FL : FlatLayout) (ta : TA) (m : Mem) : Prop :=
  ∀ b blk a j k, m.blocks b = some blk → blk.alive = true → blk.isObject = true → ta b = some a →
    blk.VolatileAt j k → FL.volB (a + j) = true ∨ (blk.owner ≠ .envHeap ∧ FL.stackLo ≤ a + j ∧ a + j < FL.top)

/-- A volatile bit is in its block. -/
theorem volatileAt_lt_size {blk : C.Block} {j k : Nat} (h : blk.VolatileAt j k) : j < blk.size := by
  unfold C.Block.VolatileAt at h
  split at h
  · exact h.1
  · exact h.elim
  · exact h.elim

/-- `VolCover` of the static volatile bytes gives `VolCoverStk`. -/
theorem VolCover.stk {FL : FlatLayout} {ta : TA} {m : Mem} (h : VolCover ta m FL.volB) : VolCoverStk FL ta m :=
  fun b blk a j k hb hal ho hta hv => .inl (h b blk a j k hb hal ho hta hv)

/-- A block's volatile bits are its declared type's, over its size: two
blocks of the same declared type and size have the same. -/
theorem volBits_congr {blk blk' : C.Block} (ht : blk'.ty = blk.ty) (hs : blk'.size = blk.size)
    {off n : Nat} {mask : Nat → BitVec 8} : blk'.VolBits off n mask ↔ blk.VolBits off n mask := by
  unfold C.Block.VolBits C.Block.VolatileAt
  rw [ht, hs]

/-- So are its volatile bits, one by one. -/
theorem volatileAt_congr {blk blk' : C.Block} (ht : blk'.ty = blk.ty) (hs : blk'.size = blk.size)
    {j k : Nat} : blk'.VolatileAt j k ↔ blk.VolatileAt j k := by
  unfold C.Block.VolatileAt
  rw [ht, hs]

/-- A block of no known type, or none, has no volatile bit. -/
theorem not_volatileAt_of_ty {blk : C.Block} (h : blk.ty = .unknown ∨ blk.ty = .untyped) {j k : Nat} :
    ¬ blk.VolatileAt j k := by
  unfold C.Block.VolatileAt
  rcases h with h | h <;> rw [h] <;> exact id

/-- The relation between startup memories, for a given target placement. -/
structure InitInv (genv : C.Sym → Option BlockId) (gs : List IR.Cfg.Unit) (FL : FlatLayout) (ta : TA)
    (m₀ : Mem) (f₀ : FMem) : Prop where
  mem : MemInv ta m₀ f₀
  /-- Each symbol's block is at the symbol's address. -/
  sym : ∀ s b, genv s = some b → (m₀.blocks b).isSome ∧ ta b = FL.symAddr s
  /-- Every block is a symbol's. -/
  onlySyms : ∀ b, (m₀.blocks b).isSome → ∃ s, genv s = some b
  /-- No live block meets the stack or the profile's exclusion below it
  (`Clear`); the stack's mapping is the next field, `stackMapped`. That
  the exclusion is unmapped, in the guard, is the machine loader's fact
  (x86-64: `X64.Loaded.guard`), not this relation's. -/
  stack : Clear ta m₀ (FL.stackLo - FL.prof.excl) FL.top
  stackMapped : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome
  /-- The units' blocks are in the memory the units own. -/
  unitOwned : ∀ b blk a, m₀.blocks b = some blk → blk.owner = .unit → ta b = some a →
    ∀ i, i < blk.size → Owned gs FL (a + i)
  /-- Unrevealed blocks are the units'. -/
  unrevealedUnit : ∀ b blk, m₀.blocks b = some blk → blk.addr = none → blk.owner = .unit
  /-- No writable object meets a read-only byte (the read-only objects'
  blocks are read-only storage or `const` at every bit, `wSel`). -/
  readOnly : ∀ b blk a i, m₀.blocks b = some blk → blk.alive = true → blk.isObject = true →
    wSel blk = true → ta b = some a → i < blk.size → IR.Cfg.readOnlyB gs FL (a + i) = false
  /-- Function blocks are the units' function symbols' blocks. -/
  funcs : FunInv genv gs FL ta m₀
  /-- Every block is of its symbol's size in the layout's list (so it lies
  in the symbol's extent, which is not private to the environment). -/
  symSize : ∀ b blk, m₀.blocks b = some blk → ∃ s, genv s = some b ∧ (s, blk.size) ∈ symsOf gs
  /-- No block is an allocation of the environment yet. -/
  notHeap : ∀ b blk, m₀.blocks b = some blk → blk.owner ≠ .envHeap
  /-- A writable object (`wSel`) is writable in the flat machine (a
  writable object of the units). -/
  writableW : ∀ b blk a, m₀.blocks b = some blk → blk.alive = true → blk.isObject = true →
    wSel blk = true → ta b = some a → ∀ i, i < blk.size → IR.Cfg.writableB gs FL [] (a + i) = true
  /-- The layout's volatile bytes inside an object are its volatile bytes. -/
  vol : VolAt ta m₀ FL.volB
  /-- An object's volatile bits are in the layout's volatile bytes. -/
  cover : VolCover ta m₀ FL.volB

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
