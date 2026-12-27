/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PermsetDest
import TrackerTheorems.VCG.Examples.HeapAct

/-!
# `*--es_ = 0;` into a set `nauty()` allocated, the other blocks kept

For `VCG/PermsetDest.lean`, on `Examples/HeapAct.lean`'s concrete
activation: `p` (block 5) one past `workset` (block 1), a block of the
environment's heap; `g`'s row (block 0) holds the words 6 and 5. The
store patterned on nauty.c:477's `EMPTYSET` body `*--es_ = 0`
(`fixedpts` is `malloc`'d by `nauty()`): the step and the right operand
are `S`'s, an 8-byte integer element in `workset`.

* `destGrow`: the growth frame, `workset` at the entry memory's `next`
  (`act_grow`), which `reach_vcg_asgPIncLtK`'s bound excludes
  (`grow_not_lt`); the
  destination is `workset`'s heap block (`HeapDest`'s first arm).
* `destReuse`: the reuse frame, `workset` below the entry memory's
  `next`, the destination by the bound (`HeapDest`'s second arm).

In both the continuation gets the frame after both stores and `g`'s
second word still 5 (from `KeptOut`, `g` neither the slot's block nor
the target).
-/

namespace VerifiedCC.Logic.VCG.Examples.PermsetDestEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.HeapAct

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {d : FunctionDecl} {k : Cont} {stk : List Frame}

/-- `g`'s second word is 5 in any memory keeping block 0 of `aM L`. -/
theorem g1_kept (hT : L.target = .x86_64_linux) {M' : Mem} (hk : KeptOut [5, 1] (aM L) M') :
    cellValAt M' 0 8 8 false 8 = some 5 := by
  have e : M'.blocks 0 = (aM L).blocks 0 := hk.blocks 0 (by rw [aM_next hT]; decide) (by decide)
  simp only [cellValAt, e, aM_blocks hT (show 0 < 2 by decide)]; decide

/-- **The growth frame is beyond `reach_vcg_asgPIncLtK`**: `workset` is
not below `gM`'s `next`. -/
theorem grow_not_lt : ¬ 1 < gM.next := by decide

/-- **`*--es_ = 0;` into `workset` at the entry memory's `next`** (the
growth frame, `gM`): `reach_vcg_asgPIncDestK` with `workset` a heap
block. -/
theorem destGrow (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 1) (hc : S.c = .int 8 false) (hKo : ¬ K 1)
    (hK : ∀ b, K b → b < gM.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem gM 1 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      cellValAt M' 0 8 8 false 8 = some 5 →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  refine reach_vcg_asgPIncDestK hIK (grow_frame hT) look_p rfl hS hbx (.inl (hbo ▸ aM_heap hT))
    (storeOK_int hc hS.val hS.enc _) hK (hbo ▸ hKo) hI fun M' hF' hk hI' => ?_
  rw [hbo] at hF' hk
  exact h M' hF' (g1_kept hT hk) hI'

/-- **`*--es_ = 0;` into `workset` below the entry memory's `next`**
(the reuse frame, `wM`): `reach_vcg_asgPIncDestK` with the destination
by the bound. -/
theorem destReuse (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 1) (hc : S.c = .int 8 false) (hKo : ¬ K 1)
    (hK : ∀ b, K b → b < wM.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem wM 1 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      cellValAt M' 0 8 8 false 8 = some 5 →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  refine reach_vcg_asgPIncDestK hIK (reuse_frame hT) look_p rfl hS hbx (.inr (hbo ▸ (act_reuse (d := d) hT).2.2))
    (storeOK_int hc hS.val hS.enc _) hK (hbo ▸ hKo) hI fun M' hF' hk hI' => ?_
  rw [hbo] at hF' hk
  exact h M' hF' (g1_kept hT hk) hI'

end

end VerifiedCC.Logic.VCG.Examples.PermsetDestEx
