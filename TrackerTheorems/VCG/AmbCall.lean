/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbKc
import TrackerTheorems.VCG.LeafFrag

/-!
# The simulation at the entry of a leaf, from a caller's facts

`entry_simR_of_call`: at the entry statement of a leaf `s` of a unit `P`
(its body, in the continuation a call starts a body with,
`.endBlock bs .stop`), the real state and its view are related by
`SimR`, from the facts a caller has:
* the progress invariants of the state (`SInvAt`, `PInv`);
* the memory's ambiguity invariants (`EAmbFresh`, `EAdj`: `MemOK.ambFresh`
  and `MemOK.ambAdj`) and no empty live block (`NoEmptyLive`);
* the leaf's kernel-decided fragment check (`LeafOK`, LeafFrag.lean) on
  x86-64;
* for each class the view commits, a cell holding a pointer of it whole
  (a parameter's slot holding the argument), not committed to its lower
  block, whose candidates are an exposed lower block of some bytes and
  a live exposed block of the environment's heap (`UpperOK`: a `malloc`ed
  block just past the lower one).
The scopes (`ScopeOK`) and the memory invariant at no frame (`MemOK`)
are `SInvAt`'s; the continuation's checks hold of `.endBlock bs .stop`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Proof.Progress LeanCFrontend LeanCFrontend.Ast

/-- The candidates of an ambiguity at entry: an exposed lower block of
some bytes, and a live exposed block of the environment's heap. -/
def UpperOK (m : Mem) (b₁ b₂ : BlockId) : Prop :=
  ∀ blk₁ blk₂, m.blocks b₁ = some blk₁ → m.blocks b₂ = some blk₂ →
    blk₁.exposed = true ∧ blk₂.exposed = true ∧ blk₂.alive = true ∧ blk₂.owner = .envHeap ∧ 0 < blk₁.size

/-- **`SimR` at a leaf's entry** (module documentation). -/
theorem entry_simR_of_call {F : Flags} {L : Linked} {P : Program} {s : String} {body : FunctionBody}
    {Kc : List Nat} {bs : List BlockId} {a : Act} {stk : List Frame} {m : Mem} {log : List Event}
    (hT : L.target = Target.x86_64_linux) (hu : L.units[a.unit]? = some P) (hb : defBody? P s = some body)
    (ha : a.body = body) (hleaf : LeafOK P s = true)
    (hS : SInvAt F L (.stmt body.body (.endBlock bs .stop) a stk m))
    (hP : PInv F (.stmt body.body (.endBlock bs .stop) a stk m))
    (hne : NoEmptyLive m) (hf : EAmbFresh m) (hadj : EAdj m)
    (hcells : ∀ i ∈ Kc, ∃ b off al b₁ b₂ j sb, ptrCellAt m b off al = some (.amb b₁ b₂ j sb) ∧
      m.ambRep j = m.ambRep i ∧ m.choiceOf j ≠ some false ∧ UpperOK m b₁ b₂) :
    SimR F L (.stmt body.body (.endBlock bs .stop) a stk m, log)
      (viewAt Kc (.stmt body.body (.endBlock bs .stop) a stk m, log)) := by
  have hS' := hS
  obtain ⟨⟨hmi, ⟨hnd, hsc⟩, -⟩, -⟩ := hS
  have hmem : VerifiedCC.Proof.Progress.MemOK L m (Cont.endBlock bs .stop).scopes [] := by
    refine ⟨hmi, ⟨?_, fun x hx => hsc x (List.mem_append_left _ (by simpa [stkScopes] using hx))⟩, by simp⟩
    simpa [stkScopes] using hnd.sublist (List.sublist_append_left _ _)
  have hscope : ScopeOK m (.endBlock bs .stop) := by
    intro x hx
    obtain ⟨blk, hx', -, ho⟩ := hsc x (List.mem_append_left _ hx)
    refine ⟨Nat.lt_of_not_le fun hle => ?_, blk, hx', by rw [ho]; simp⟩
    rw [hmi.bounded x hle] at hx'; cases hx'
  have hamb : ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j ∧ m.choiceOf j ≠ some false ∧
      UpperOK m b₁ b₂ := by
    intro i hi
    obtain ⟨b, off, al, b₁, b₂, j, sb, hc, hr, hch, hup⟩ := hcells i hi
    exact ⟨b₁, b₂, j, hr, eAmbAt_of_ptrCell hc, hch, hup⟩
  refine entry_simR (Kc := Kc) hS' (sfragOK_leaf hb hleaf) (contOK_entry bs) hscope trivial
    (actTy_leaf hT hu hb ha hleaf) hmem hne hf hadj ?_ ?_ ?_ hP
  · intro i hi
    obtain ⟨b₁, b₂, j, hr, he, -, -⟩ := hamb i hi
    exact ⟨b₁, b₂, j, hr, he⟩
  · intro i hi
    obtain ⟨b₁, b₂, j, hr, -, hch, -⟩ := hamb i hi
    simpa [Mem.choiceOf, hr] using hch
  · intro i hi
    obtain ⟨b₁, b₂, j, hr, he, -, hup⟩ := hamb i hi
    rw [entryPair_rep hr.symm, entryPair_eq hf he]
    obtain ⟨hne₁₂, blk₁, blk₂, x, h₁, h₂, hx₁, hx₂⟩ := hadj b₁ b₂ j he
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hup blk₁ blk₂ h₁ h₂
    exact ⟨hne₁₂, blk₁, blk₂, x, h₁, h₂, hx₁, e₁, hx₂, e₂, e₃, e₄, e₅⟩

end VerifiedCC.Logic.VCG
