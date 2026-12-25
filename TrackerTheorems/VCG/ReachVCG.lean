/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.VCG.ReachCond

/-!
# The Reach rules over the symbolic frame, and their tags

The rules of `TrackerTheorems/VCG/Rules.lean` for `Reach` under an
invariant `I` kept by the changes of memory that keep the protected
blocks `K` (`IKeep`). A frame's slots are blocks pushed after the entry
memory `m₀` (`Fr.slot_ge`), so they are not protected when every
protected block is below `m₀.next` (`hK`, which `c_side` finds by
assumption, as it does `hIK` and the continuation's `hI`): `Fr.notK`.

* `reach_vcg_init`, `reach_vcg_loop`.
* The tags: `Reach` is a continuation (`@[c_cont]`), the rules are
  `@[c_stmt]`, the loop heads `@[c_enter_rule]`, the cut `@[c_loop_rule]`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- A frame's slot is a block pushed after the entry memory. -/
theorem Fr.slot_ge (hF : Fr L m₀ A S M) {s : Slot} (hs : s ∈ flat S) : m₀.next ≤ s.b := by
  obtain ⟨c, k, hck, h1, -⟩ := hF.base.live s hs
  have := (hF.base.chain.bounds c k hck).1
  bomega

/-- **A frame's slot is not protected** when every protected block is
below the entry memory's `next`. -/
theorem Fr.notK {K : BlockId → Prop} (hF : Fr L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {x : String} {s : Slot}
    (hl : look S x = some s) : ¬ K s.b := fun h => by
  have := hF.slot_ge (lookL_mem hl).1
  have := hK _ h
  bomega
end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`T x = e;`** for an integer slot `x` (`vcg_init`). -/
theorem reach_vcg_init (hIK : IKeep I K) (hF : Fr L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) (hd : IntDecl L A x n sg al)
    {e : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M e = some v) {v' : Int} (hw : wrapInt sg n v = v')
    (hI : I (.stmt (.init x #[.store #[] e]) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  obtain ⟨lv, hlv, hc, hbf, hacc, hvol, -⟩ := hd.lv
  have hcell : CellAt M s.b n al := by
    have := (hF.base.slots s (by simpa [flat] using hs)).val; rw [hlay] at this; exact this.cellAt
  exact reach_init hIK (hF.base.slots s (by simpa [flat] using hs)).loc hlv hc hbf hacc hvol hcell hv hnk hI
    (h _ (hw ▸ hF.store hl hlay v))

/-- **A loop cut at the statement `s`** (`vcg_loop`): an invariant `Inv`
of ghost values `a`, the activation and the memory, and a measure `μ` of
the ghost values; each pass from the invariant, with `I`, reaches `s`
again with a smaller measure (`ih`, which asks for `I` there), or
leaves. `I` at the start is found by assumption. -/
theorem reach_vcg_loop {α : Type} {s : Stmt} (Inv : α → Act → Mem → Prop) (μ : α → Nat)
    (h : ∀ a A M, Inv a A M → I (.stmt s k A stk M, log) →
      (∀ a' A' M', Inv a' A' M' → μ a' < μ a → I (.stmt s k A' stk M', log) →
        Reach (openLTS L E) I W Q (.stmt s k A' stk M', log)) →
      Reach (openLTS L E) I W Q (.stmt s k A stk M, log))
    (a : α) (A : Act) (M : Mem) (hInv : Inv a A M) (hI : I (.stmt s k A stk M, log) := by assumption) :
    Reach (openLTS L E) I W Q (.stmt s k A stk M, log) := by
  induction hn : μ a using Nat.strongRecOn generalizing a A M with
  | ind n ih =>
    exact h a A M hInv hI fun a' A' M' hInv' hlt hI' => ih (μ a') (hn ▸ hlt) a' A' M' hInv' hI' rfl
end

attribute [c_cont] TrackerTheorems.Run.Reach

attribute [c_enter_rule] reach_while reach_for

attribute [c_loop_rule] reach_vcg_loop

attribute [c_stmt] reach_vcg_init reach_label

end VerifiedCC.Logic.VCG
