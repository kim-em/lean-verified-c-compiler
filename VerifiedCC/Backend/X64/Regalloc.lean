/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Live
import VerifiedCC.Backend.Mach.Regalloc

/-!
# The register allocator of `Mx`: interference, colouring, renaming

docs/design/SSA.md, section 5: the machine-language allocator
(`Backend/Mach/Regalloc.lean`, docs/design/AARCH64.md, R5-ii) at `Mx`
(`Mx.lang`), whose copies (`Lang.copy`) are the 64-bit register moves
`mov .b64 d (.reg s)`.

The names other modules use keep their statements: `IG`, `funcIG`,
`colourAll`, `prefOf`, `adjKeys`, `domOrder`, `colouring`, `colour`,
`func`, `func_eq`, `unit`, `Respects` and `respects`. `Respects` is
restated over `Mx`'s own syntax (`b.term`, `i.copy`) and `respects`
proved from the machine-language one; `unit` is x86-64's own. The
helpers and lemmas the allocator is built from (`instrPairs`, `nbrs`,
`colour_sep` and the rest) are `Mach.Regalloc`'s only.

The pass runs in `prepare` (`Backend/X64/Prepare.lean`), inside the
back end's emission (`Backend.x64.emit`), followed by destruction, which
removes the self-moves coalescing leaves; emission then places the
colours with `place` (`Backend/X64/Place.lean`: the heaviest in the
callee-saved registers, the rest in spill slots), an injective
assignment (`place_valid`). Emitting allocated code directly, without
destruction, would perform those self-moves, through the edge buffer
for an edge. `Proof/Alloc/` proves that the renaming by a colouring
with `Respects` refines the input (`Alloc.correct`);
`Destruct.prepare_correct` composes it with destruction's correctness,
and `Main.Chain.refines` places that between emission's and selection's
correctness, emission's lemmas being stated for the prepared units, the
ones emission consumes (`Proof/Alloc/Keep.lean`: allocation keeps
`Mx.Ok`, emission's checks and the units' symbols, as
`Proof/Destruct/Keep.lean` does for destruction).
-/

namespace VerifiedCC.Backend.X64.Regalloc

open VerifiedCC.IR VerifiedCC.Backend.X64.Mx

theorem VReg.eq_of_id {a b : VReg} (h : a.id = b.id) : a = b := Mach.Regalloc.regEq (L := lang) h

/-- An interference graph over `Mx`'s registers (`Mach.Regalloc.IG`). -/
abbrev IG : Type := Mach.Regalloc.IG lang

/-- The function's interference graph, over its blocks, with `bk` the
lookup of each terminator's successors (`Mach.Regalloc.funcIG`). -/
abbrev funcIG (f : Func) (bk : Mx.Blocks) (L : IR.Label → List VReg) : IG :=
  Mach.Regalloc.funcIG (L := lang) f bk L

/-- Greedy colouring in `order` (`Mach.Regalloc.colourAll`). -/
abbrev colourAll (adj pref : Std.HashMap Nat (List VReg)) (order : List VReg) : Std.HashMap Nat Nat :=
  Mach.Regalloc.colourAll (L := lang) adj pref order

/-- Copy-related registers (`Mach.Regalloc.prefOf`). -/
abbrev prefOf (f : Func) (bk : Mx.Blocks) : Std.HashMap Nat (List VReg) := Mach.Regalloc.prefOf (L := lang) f bk

/-- The registers with an entry in an adjacency (`Mach.Regalloc.adjKeys`). -/
abbrev adjKeys (adj : Std.HashMap Nat (List VReg)) : List VReg := Mach.Regalloc.adjKeys (L := lang) adj

/-- The registers in dominance order (`Mach.Regalloc.domOrder`). -/
abbrev domOrder (f : Func) (ix : Std.HashMap IR.Label Block)
    (hall : ∀ {l b}, ix[l]? = some b → l ∈ f.blocks.map (·.1)) : List VReg :=
  Mach.Regalloc.domOrder (L := lang) f ix hall

/-- The colouring: each register's id to its colour. -/
def colouring (f : Func) : Std.HashMap Nat Nat := Mach.Regalloc.colouring (L := lang) f

/-- The colour of every register: register `v` becomes register `σ v`. -/
def colour (f : Func) : VReg → VReg := Mach.Regalloc.colour (L := lang) f

/-- **The allocator** for one function: its renaming by the colouring. -/
def func (f : Func) : Func := Mach.Regalloc.func (L := lang) f

theorem func_eq (f : Func) : func f = f.rename (colour f) := rfl

/-- The allocator for a unit. -/
def unit (m : Mx.Unit) : Mx.Unit := { m with funcs := m.funcs.map func }

/-- What the renaming's proof needs of `σ` (docs/design/SSA.md, 5.5): a
definition differs from what is live after it and from what the same
instruction defines (except a 64-bit copy's source), a block parameter
from the other parameters and from what is live at the start of the
block's body, a function parameter from the other parameters. It is
`Mach.Regalloc.Respects` at `Mx.lang`, over `Mx`'s own syntax. -/
structure Respects (f : Func) (L : IR.Label → List VReg) (σ : VReg → VReg) : Prop where
  defs : ∀ l b, f.block l = some b → ∀ pre i post, b.body = pre ++ i :: post →
    ∀ d ∈ i.defs, ∀ v, (v ∈ liveBefore f L post b.term ∨ v ∈ i.defs) → v ≠ d → i.copy ≠ some (d, v) →
      σ d ≠ σ v
  params : ∀ l b, f.block l = some b → ∀ p ∈ b.params, ∀ v ∈ b.params ++ L l, v ≠ p → σ p ≠ σ v
  fparams : ∀ p ∈ f.params.map (·.2), ∀ v ∈ f.params.map (·.2), v ≠ p → σ p ≠ σ v

/-- **The colouring separates every pair** the renaming's proof needs. -/
theorem respects (f : Func) : Respects f (liveIn f) (colour f) :=
  have h := Mach.Regalloc.respects (L := lang) f
  ⟨h.defs, h.params, h.fparams⟩

end VerifiedCC.Backend.X64.Regalloc
