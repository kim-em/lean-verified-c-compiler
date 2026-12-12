/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the MIT licence; see LICENSE.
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

/-- The conditions on initial states, before any step.

`m₀` holds the objects with static storage duration (all alive), `f₀` the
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
  /-- The stack `[stackLo, sp₀)` is mapped, aligned, above address 0, and
  holds no object. -/
  stackMapped : ∀ a, L.stackLo ≤ a → a < sp₀ → (f₀ a).isSome
  stackAligned : sp₀ % VerifiedCC.Spike.blockAlign = 0 ∧ L.stackLo % VerifiedCC.Spike.blockAlign = 0
  stackPos : 0 < L.stackLo ∧ sp₀ < 2 ^ 64
  stackFree : ∀ b blk a, m₀.blocks b = some blk → ta b = some a →
    a + blk.size ≤ L.stackLo ∨ sp₀ ≤ a

/-- **The spike's memory bridge.** Running a program over flat memory
refines running it over the provenance model, from related initial states
in which the environment has control. Stack exhaustion is a permitted
target fault after a trace the source can also produce. -/
theorem bridge (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (L : Layout)
    (m₀ : Mem) (f₀ : FMem) (sp₀ : Nat) (ta : TA) (h : InitRel P genv L m₀ f₀ sp₀ ta) :
    Refines (Flat.lts fm P L) (.wait [] f₀ sp₀) (lts fm P genv) (.wait [] m₀) := by
  sorry

/-- The initial conditions are satisfiable (so `bridge` is not vacuous):
no globals, a 4 KiB stack. -/
theorem initRel_example (P : Prog) :
    InitRel P (fun _ => none) { stackLo := 4096, globalAddr := fun _ => none } Mem.empty
      (fun a => if 4096 ≤ a ∧ a < 8192 then some 0 else none) 8192 (fun _ => none) := by
  sorry

end VerifiedCC.Spike.Bridge
