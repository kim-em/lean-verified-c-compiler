/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte

/-!
# A real memory against its view

The real memory `M` of a run and the memory `V` of its view, for the
cells `E` (`HCell`: offset `so` of block `sb` holds `q`, which points to
offset `off` of `b`). `V` is `M` with:
* each cell holding the literal `.blk b off .whole` (`wblk`);
* each cell's class committed to its block;
* every placement constraint the same up to the cells' locations
  (`LocRel`).

`locOf` reads a location `.amb b₁ b₂ i` as `b₂`'s placement, whatever
the choice, and HCells has `off < size b`, so the real location and the
view's literal are placed alike (`LocRel.locOf_eq`). A constraint
observed on the real side holds exactly when its view twin does, and no
constraint stands in the way of committing a cell's class to its block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- A real location against the view's: the same, or a cell's pointer's
location where the view has its literal's. -/
def LocRel (E : List HCell) (l lv : Loc) : Prop := l = lv ∨ ∃ c ∈ E, l = c.q.loc ∧ lv = c.lit.loc

/-- A real placement constraint against the view's. -/
def ConRel (E : List HCell) (c cv : PlaceCon) : Prop :=
  LocRel E c.p cv.p ∧ LocRel E c.q cv.q ∧ c.eq = cv.eq

/-- Real constraints against the view's, one by one. -/
inductive ConsRel (E : List HCell) : List PlaceCon → List PlaceCon → Prop
  | nil : ConsRel E [] []
  | cons {c cv cs csv} : ConRel E c cv → ConsRel E cs csv → ConsRel E (c :: cs) (cv :: csv)

/-- `j` is in the class of one of the identifiers `K`. -/
def InK (M : Mem) (K : List Nat) (j : Nat) : Prop := ∃ i ∈ K, M.ambRep j = M.ambRep i

/-- **A real memory against its view** (module documentation), the view
having committed the classes `K` to their upper blocks: every cell's
ambiguity is of one of them, and `M` chose no other way for them. -/
structure MRel (E : List HCell) (K : List Nat) (M V : Mem) : Prop where
  cells : HCells M E
  cellsK : ∀ c ∈ E, ∀ b₁ b₂ i s, c.q = .amb b₁ b₂ i s → InK M K i
  blocks : ∀ x, V.blocks x = (M.blocks x).map (wblk E x)
  choiceK : ∀ j, InK M K j → V.choiceOf j = some true ∧ M.choiceOf j ≠ some false
  choice : ∀ j, ¬ InK M K j → V.choiceOf j = M.choiceOf j
  cons : ConsRel E M.constraints V.constraints
  rest : { V with blocks := M.blocks, ambChoice := M.ambChoice, constraints := M.constraints } = M

section
variable {E : List HCell} {K : List Nat} {M V : Mem}

/-- A cell's pointer, as memory reads it (`PtrTo.norm_live`): the
literal, or an unchosen ambiguity between two live blocks. -/
theorem MRel.norm_cell (h : MRel E K M V) {c : HCell} (hc : c ∈ E) :
    M.norm c.q = c.lit ∨
      (c.off = 0 ∧ ∃ b₁ i, b₁ ≠ c.b ∧ c.q = .amb b₁ c.b i .whole ∧ M.choiceOf i = none ∧ M.aliveB b₁ = true ∧
        M.norm c.q = c.q) := by
  obtain ⟨-, hpt, hal, -⟩ := h.cells c hc
  exact hpt.norm_live hal

theorem MRel.ambRep (h : MRel E K M V) : V.ambRep = M.ambRep := by
  have e := congrArg Mem.ambRep h.rest; simpa using e

theorem MRel.next (h : MRel E K M V) : V.next = M.next := by
  have e := congrArg Mem.next h.rest; simpa using e

theorem MRel.clock (h : MRel E K M V) : V.clock = M.clock := by
  have e := congrArg Mem.clock h.rest; simpa using e

theorem MRel.ambNext (h : MRel E K M V) : V.ambNext = M.ambNext := by
  have e := congrArg Mem.ambNext h.rest; simpa using e

end

end VerifiedCC.Logic.VCG
