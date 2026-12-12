/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Flat

/-!
# The memory bridge, for the spike

Running a spike program over flat memory refines running it over the
provenance memory model. The simulation maps each block to the target
address where the flat machine keeps it (`TA`). The source reveals an
address only when the program observes it, and then chooses exactly the
target's address; the invariants below are what make that choice valid.

What the spike exercises, and where:
* returning an exposed `uintptr_t`: `ptrToInt` then `ret`/`retOut`;
* copying a pointer through bytes: `load .u8` of pointer fragments and
  `load .ptr` of integer bytes (`Mem.Decode`);
* reusing a dead stack slot: `scope` reuses stack addresses of dead
  objects; only lifetimes that overlap must be disjoint;
* re-entering the unit through a callback: `callIn` while an `ext` call is
  pending;
* observable NaN bits: `fop` results are chosen within `FloatModel.Permitted`
  on both sides.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

/-- Target addresses of blocks. -/
abbrev TA := BlockId → Option Nat

/-- The lifetimes of two blocks overlap. -/
def Overlap (b₁ b₂ : Block) : Prop :=
  (match b₂.died with | none => True | some d => b₁.born < d) ∧
  (match b₁.died with | none => True | some d => b₂.born < d)

/-- Block `b` of the initial memory `m₀` is reachable from an exported
global: it is one, or a pointer stored whole in a reachable block (its
eight fragments in order at consecutive bytes, as in `Mem.Reachable`)
points into it. -/
inductive ExportReach (P : Prog) (genv : String → Option BlockId) (m₀ : Mem) : BlockId → Prop
  | root {g b} : g ∈ P.globals → g.exported = true → genv g.name = some b → ExportReach P genv m₀ b
  | frag {b' blk' i p b} : ExportReach P genv m₀ b' → m₀.blocks b' = some blk' → i + 8 ≤ blk'.size →
      Mem.wholePtr (Mem.getBytes blk' i 8) = some p → Mem.PtrBlock (m₀.norm p) b → ExportReach P genv m₀ b

/-- The conditions on initial states, before any step.

`m₀` holds the objects with static storage duration (all alive): exactly
the globals of `P`, initialised and, if exported, exposed. `f₀` is the
loaded image and the stack; `ta` says where the loader put each object. -/
structure InitRel (P : Prog) (genv : String → Option BlockId) (L : Layout)
    (m₀ : Mem) (f₀ : FMem) (sp₀ : Nat) (ta : TA) : Prop where
  /-- Identifiers below `next` are allocated, the others not. -/
  fresh : ∀ b, m₀.next ≤ b → m₀.blocks b = none
  allocated : ∀ b, b < m₀.next → (m₀.blocks b).isSome
  /-- Every object is alive, born before the current clock, not yet dead. -/
  alive : ∀ b blk, m₀.blocks b = some blk → blk.alive ∧ blk.died = none ∧ blk.born < m₀.clock
  /-- Every object has a target address: aligned, nonzero, not wrapping. -/
  placed : ∀ b blk, m₀.blocks b = some blk →
    ∃ a, ta b = some a ∧ a % VerifiedCC.Spike.blockAlign = 0 ∧ 0 < a ∧ a + blk.size < 2 ^ 64
  /-- Revealed addresses are the target addresses; exposed objects are revealed. -/
  revealed : ∀ b blk a, m₀.blocks b = some blk → blk.addr = some a → ta b = some a
  exposed : ∀ b blk, m₀.blocks b = some blk → blk.exposed → blk.addr.isSome
  /-- Distinct objects do not overlap in the target. -/
  disjoint : ∀ b b' blk blk' a a', b ≠ b' → m₀.blocks b = some blk → m₀.blocks b' = some blk' →
    ta b = some a → ta b' = some a' → a + blk.size ≤ a' ∨ a' + blk'.size ≤ a
  /-- Each object's bytes are mapped and hold its initial value. Initial
  contents are integer bytes, indeterminate bytes, or fragments of pointers
  to objects, in bounds or one past the end (a pointer to an object that does
  not exist yet, or far out of bounds, would let the flat and provenance
  semantics disagree on its address or on comparisons). -/
  contents : ∀ b blk a i, m₀.blocks b = some blk → ta b = some a → i < blk.size →
    ∃ w, f₀ (a + i) = some w ∧ match blk.contents i with
      | .undef => True
      | .int v => v = w
      | .frag (.blk b' off) j => j < 8 ∧ ∃ blk' a', m₀.blocks b' = some blk' ∧ off ≤ blk'.size ∧
          ta b' = some a' ∧ (Mem.bytesOf (BitVec.ofNat 64 (a' + off)))[j]? = some w
      | .frag _ _ => False
  /-- Globals are where the layout says. -/
  globals : ∀ g, (∀ b, genv g = some b → ∃ a, ta b = some a ∧ L.globalAddr g = some a) ∧
    (genv g = none → L.globalAddr g = none)
  globalsAllocated : ∀ g b, genv g = some b → (m₀.blocks b).isSome
  /-- The initial memory is the program's globals. Each declared global has
  a block of exactly its size whose bytes are its initializer, padded with
  zero bytes up to the size (C11 6.7.9p10: what is not explicitly
  initialised in static storage is zero; initializer bytes beyond the size
  are ignored). A pointer in an initializer names its target by symbol and
  is resolved through `genv` (`InitByte.resolve`), so the image points to
  the block `genv` gives that symbol, whatever identifiers the loader
  assigned. The flat bytes at its layout address match, by `globals`
  and `contents`. An exported global is shared with the environment and
  exposed, at its layout address (PLAN.md: memory is exposed to the
  environment through exported symbols), and so is everything reachable
  from it (`closed`). -/
  declared : ∀ g ∈ P.globals, ∃ b blk, genv g.name = some b ∧ m₀.blocks b = some blk ∧
    blk.size = g.size ∧ (∀ i, i < g.size → (g.init.getD i (.int 0)).resolve genv = some (blk.contents i)) ∧
    (g.exported = true → blk.shared = true ∧ blk.exposed = true ∧ blk.addr = L.globalAddr g.name)
  /-- Every global has a positive size. A zero-sized global could share its
  address with the start of another exposed global and so become a third
  candidate for an integer-to-pointer cast (`Mem.IntToPtr.two` resolves only
  between an object ending and an object starting at the address). -/
  positive : ∀ g ∈ P.globals, 0 < g.size
  /-- Nothing else: `genv` names declared globals only, distinct names name
  distinct blocks, and every block is a global's. -/
  onlyDeclared : ∀ name b, genv name = some b → ∃ g ∈ P.globals, g.name = name
  injective : ∀ n₁ n₂ b, genv n₁ = some b → genv n₂ = some b → n₁ = n₂
  onlyGlobals : ∀ b, (m₀.blocks b).isSome → ∃ name, genv name = some b
  /-- The stack `[stackLo, sp₀)` is mapped, aligned, above address 0, and
  holds no object; nor do the 16 bytes below it (they are part of the
  guard: a pending external call's pad and return address may reach into
  them). -/
  stackMapped : ∀ a, L.stackLo ≤ a → a < sp₀ → (f₀ a).isSome
  stackAligned : sp₀ % VerifiedCC.Spike.blockAlign = 0 ∧ L.stackLo % VerifiedCC.Spike.blockAlign = 0
  stackPos : 0 < L.stackLo ∧ L.stackLo ≤ sp₀ ∧ sp₀ < 2 ^ 64
  stackFree : ∀ b blk a, m₀.blocks b = some blk → ta b = some a →
    a + blk.size + 16 ≤ L.stackLo ∨ sp₀ ≤ a
  /-- Frame overheads are whole words, so the stack stays word-aligned. -/
  overheadAligned : ∀ g, L.overhead g % VerifiedCC.Spike.blockAlign = 0
  /-- The initial memory is closed under sharing: every block reachable
  from shared memory through pointers stored whole, transitively, is shared
  (and so is every exposed block, which `sharedExposed` already gives)
  (PLAN.md: memory reachable from exported symbols is exposed to the
  environment before the unit runs). This is the fixed point the semantics
  reaches at every transfer of control to the environment
  (`Mem.ExposeClosure.done`, with no roots), and by `sharedExposed`,
  `exposed` and `revealed` every such block is revealed at its loader
  address. Without
  it, an exported pointer initialised to a private object would let the
  environment legitimately read the object while the source classed the
  read as a contract violation. -/
  closed : ∀ b blk, Mem.Reachable m₀ [] b → m₀.blocks b = some blk → blk.shared = true
  /-- Initially, exposure is sharing: the unit has not run, so the only
  exposed blocks are those the environment can reach. -/
  sharedExposed : ∀ b blk, m₀.blocks b = some blk → blk.exposed = blk.shared
  /-- And nothing more is exposed: the initial exposure is the least closed
  set containing the exported globals. A private global that no exported
  global reaches starts unexposed, so an integer-to-pointer cast cannot find
  it before the unit has run. -/
  least : ∀ b blk, m₀.blocks b = some blk → blk.exposed = true → ExportReach P genv m₀ b
  /-- No pointer comparison has been made yet. -/
  unobserved : m₀.constraints = []
  /-- No ambiguity identifier still to be allocated (`ambNext` and above)
  has a pick recorded: an integer-to-pointer cast that yields an ambiguous
  pointer starts unresolved (a preselected pick would let the source
  choose, before any use, which block the cast's first use tells apart). -/
  ambFresh : ∀ i, m₀.ambNext ≤ i → m₀.ambChoice i = none

-- `bridge` and `initRel_example` are stated and proved in `VerifiedCC.Spike.Bridge.Proof`.

end VerifiedCC.Spike.Bridge
