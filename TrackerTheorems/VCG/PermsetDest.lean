/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.VCG.HeapWrap
import TrackerTheorems.VCG.HeapDest

/-!
# `*--p = R;` into a destination block, the other blocks kept

`reach_vcg_asgPIncLtK` stores through a pointer step only into a block
below the frame's entry memory's `next`. nauty's `EMPTYSET` bodies
`*--es_ = 0` into the sets `nauty()` allocates (nauty.c:429 and :442 over
`active`, :477 over `fixedpts`) store into a block of the environment's
heap, which may be at or past it. (`ADDELEMENT`, nauty.c:430, is a `|=`
compound assignment: `reach_vcg_compoundHeap`'s, not this rule's.)
`reach_vcg_asgPIncDestK` takes the block as a `HeapDest` instead (a heap
block, or one below `next`), as `reach_vcg_assignHDestInt` does for a
plain integer store, and gives the continuation the same frame and
`KeptOut` as `reach_vcg_asgPIncLtK`.

* `PAS.keptOut`: the two stores keep every other block.
* `FrB.asgPIncDest`: the frame after both stores.
* `reach_vcg_asgPIncDestK`.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-- **The two stores of `*I = R;` keep every block but the pointer slot's
and the target's.** -/
theorem _root_.VerifiedCC.Logic.PAS.keptOut (P : PAS) (M : Mem) {sb : BlockId} (hbx : P.bx = sb) :
    KeptOut [sb, P.bo] M (setMem (P.mS M) P.bo P.off P.bs) := by
  have h₁ : KeptOut [P.bx] M (setMem M P.bx 0 (ptrFrags P.q')) := keptOut_setMem M P.bx 0 (ptrFrags P.q')
  have h₂ := h₁.trans (keptOut_setMem (setMem M P.bx 0 (ptrFrags P.q')) P.bo P.off P.bs)
    (Nat.le_of_eq setMem_next.symm)
  simpa only [PAS.mS, storePtrMem, hbx, List.singleton_append] using h₂

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame after `*I = R;`'s two stores into a destination block**:
the pointer slot `x` holds the moved pointer, and `setMem` writes the
element's bytes into both the memory and the entry memory (a no-op on the
entry memory when the block is not in it, as for a block allocated after
the frame's entry). -/
theorem FrB.asgPIncDest (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (hlay : s.lay = .ptr) {P : PAS} (hS : P.OK L A M) (hbx : P.bx = s.b) (hd : HeapDest m₀ M P.bo)
    (hst : StoreOK (P.mS M) P.bo P.bs) :
    FrB heap L (VerifiedCC.Logic.setMem m₀ P.bo P.off P.bs) A (upd S x (.ptr P.q'))
      (VerifiedCC.Logic.setMem (P.mS M) P.bo P.off P.bs) := by
  have hF₁ : FrB heap L m₀ A (upd S x (.ptr P.q')) (P.mS M) := by
    simpa [PAS.mS, hbx] using hF.storePtr hl hlay P.q' hS.ambJoin_q'
  rcases hd with hh | hb
  · exact hF₁.setMemAt hst (hF₁.heap_notSlot (hh.setMem_ne hS.ne 0 _)) P.off (hS.ambJoin hF₁.base.ok)
  · exact hF₁.setMemS_lt hb hst P.off (hS.ambJoin hF₁.base.ok)

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {k : Cont} {stk : List Frame}

/-- **`*--p = R;` into a destination block** (`HeapDest`: a block of the
environment's heap, or one below the frame's entry memory's `next`), for
a pointer slot `p`: `reach_vcg_asgPIncLtK` with `HeapDest` for its bound.
The continuation gets the frame after both stores (`FrB.asgPIncDest`)
and `KeptOut [s.b, P.bo] M M'` (`PAS.keptOut`). The `EMPTYSET` bodies
`*--es_ = 0`: nauty.c:429 and :442 into `active`, :477 into `fixedpts`. -/
theorem reach_vcg_asgPIncDestK {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {P : PAS}
    (hS : P.OK L A M) (hbx : P.bx = s.b) (hd : HeapDest m₀ M P.bo)
    (hst : StoreOK (P.mS M) P.bo P.bs) (hK : ∀ b, K b → b < m₀.next) (ho : ¬ K P.bo)
    (hI : I (.stmt (.expr P.A) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ P.bo P.off P.bs) A (upd S x (.ptr P.q')) M' → KeptOut [s.b, P.bo] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr P.A) k A stk M, log) :=
  reach_asgPIncStmtH hIK hS (hbx ▸ hF.notK hK hl) ho hI
    (h _ (hF.asgPIncDest hl hlay hS hbx hd hst) (P.keptOut M hbx))

end

end VerifiedCC.Logic.VCG
