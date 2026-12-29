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
environment's heap; `g`'s row (block 0), a private caller object, holds
the words 6 and 5. Each store is a pointer-step store patterned on
nauty.c:477's `EMPTYSET` body `*--es_ = 0` (`fixedpts` is `malloc`'d by
`nauty()`): the step and the right operand are `S`'s, an 8-byte integer
element.

* `destGrow`: the growth frame, `workset` at the entry memory's `next`
  (`act_grow`), which `reach_vcg_asgPIncLtK`'s bound excludes
  (`grow_not_lt`); the destination is `workset`'s heap block
  (`HeapDest`'s first arm).
* `destReuse`: the reuse frame, `workset` below the entry memory's
  `next`, the destination by the bound (`HeapDest`'s second arm).
* `destPriv`: the reuse frame, the element in `g`'s row, a block below
  the entry memory's `next` that is not a heap block (`g_not_heap`), by
  the bound.
* `ltkReuse`: the same store as `destReuse` by `reach_vcg_asgPIncLtK`.

The continuations get the frame after both stores and what `KeptOut`
gives: the untouched blocks' contents (`kept_w`, `kept_g`: `g`'s second
word still 5, `workset`'s still 3, block 2 as it was) and the rest of the
memory (`stepRest`).
-/

namespace VerifiedCC.Logic.VCG.Examples.PermsetDestEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.HeapAct

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {d : FunctionDecl} {k : Cont} {stk : List Frame}

/-- **What `KeptOut [5, 1]` gives on the activation**: `g`'s second word
still 5, block 2 (`set1`'s slot) as it was, and the rest of the memory. -/
theorem kept_w (hT : L.target = .x86_64_linux) {M' : Mem} (hk : KeptOut [5, 1] (aM L) M') :
    cellValAt M' 0 8 8 false 8 = some 5 ∧ M'.blocks 2 = (aM L).blocks 2 ∧ stepRest M' = stepRest (aM L) := by
  have e : M'.blocks 0 = (aM L).blocks 0 := hk.blocks 0 (by rw [aM_next hT]; decide) (by decide)
  refine ⟨?_, hk.blocks 2 (by rw [aM_next hT]; decide) (by decide), hk.rest⟩
  simp only [cellValAt, e, aM_blocks hT (show 0 < 2 by decide)]; decide

/-- **What `KeptOut [5, 0]` gives on the activation**: `workset`'s second
word still 3, block 2 as it was, and the rest of the memory. -/
theorem kept_g (hT : L.target = .x86_64_linux) {M' : Mem} (hk : KeptOut [5, 0] (aM L) M') :
    cellValAt M' 1 8 8 false 8 = some 3 ∧ M'.blocks 2 = (aM L).blocks 2 ∧ stepRest M' = stepRest (aM L) := by
  have e : M'.blocks 1 = (aM L).blocks 1 := hk.blocks 1 (by rw [aM_next hT]; decide) (by decide)
  refine ⟨?_, hk.blocks 2 (by rw [aM_next hT]; decide) (by decide), hk.rest⟩
  simp only [cellValAt, e, aM_blocks hT (show 1 < 2 by decide)]; decide

/-- **The growth frame is beyond `reach_vcg_asgPIncLtK`**: `workset` is
not below `gM`'s `next`. -/
theorem grow_not_lt : ¬ 1 < gM.next := by decide

/-- **`g`'s row is not a heap block**: the bound arm's destination in
`destPriv` is a private caller object. -/
theorem g_not_heap (hT : L.target = .x86_64_linux) : ¬ HeapBlock (aM L) 0 := by
  rintro ⟨blk, hb, hk, -⟩
  rw [aM_blocks hT (show 0 < 2 by decide)] at hb
  simp only [wM, wBlocks, ite_true, Option.some.injEq] at hb
  subst hb; cases hk

/-- **`*--es_ = 0;` into `workset` at the entry memory's `next`** (the
growth frame, `gM`; a pointer-step store patterned on it, the right
operand `S`'s): `reach_vcg_asgPIncDestK` with `workset` a heap block. -/
theorem destGrow (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 1) (hc : S.c = .int 8 false) (hKo : ¬ K 1)
    (hK : ∀ b, K b → b < gM.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem gM 1 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      cellValAt M' 0 8 8 false 8 = some 5 ∧ M'.blocks 2 = (aM L).blocks 2 ∧ stepRest M' = stepRest (aM L) →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  refine reach_vcg_asgPIncDestK hIK (grow_frame hT) look_p rfl hS hbx (.inl (hbo ▸ aM_heap hT))
    (storeOK_int hc hS.val hS.enc _) hK (hbo ▸ hKo) hI fun M' hF' hk hI' => ?_
  rw [hbo] at hF' hk
  exact h M' hF' (kept_w hT hk) hI'

/-- **`*--es_ = 0;` into `workset` below the entry memory's `next`**
(the reuse frame, `wM`; a pointer-step store patterned on it):
`reach_vcg_asgPIncDestK` with the destination by the bound. -/
theorem destReuse (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 1) (hc : S.c = .int 8 false) (hKo : ¬ K 1)
    (hK : ∀ b, K b → b < wM.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem wM 1 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      cellValAt M' 0 8 8 false 8 = some 5 ∧ M'.blocks 2 = (aM L).blocks 2 ∧ stepRest M' = stepRest (aM L) →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  refine reach_vcg_asgPIncDestK hIK (reuse_frame hT) look_p rfl hS hbx (.inr (hbo ▸ (act_reuse (d := d) hT).2.2))
    (storeOK_int hc hS.val hS.enc _) hK (hbo ▸ hKo) hI fun M' hF' hk hI' => ?_
  rw [hbo] at hF' hk
  exact h M' hF' (kept_w hT hk) hI'

/-- **A pointer-step store into `g`'s row** (block 0, a private caller
object below the reuse frame's entry `next`, not a heap block:
`g_not_heap`): `reach_vcg_asgPIncDestK` by the bound, `workset` kept. -/
theorem destPriv (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 0) (hc : S.c = .int 8 false) (hKo : ¬ K 0)
    (hK : ∀ b, K b → b < wM.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem wM 0 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      cellValAt M' 1 8 8 false 8 = some 3 ∧ M'.blocks 2 = (aM L).blocks 2 ∧ stepRest M' = stepRest (aM L) →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  refine reach_vcg_asgPIncDestK hIK (reuse_frame hT) look_p rfl hS hbx (.inr (by rw [hbo]; decide))
    (storeOK_int hc hS.val hS.enc _) hK (hbo ▸ hKo) hI fun M' hF' hk hI' => ?_
  rw [hbo] at hF' hk
  exact h M' hF' (kept_g hT hk) hI'

/-- An integer assignment's bytes hold no fragment, so they join any
memory. -/
theorem ambJoin_int {X : Ctx} {m M : Mem} {lhs rhs : Ast.Expr} {c : Chunk} {w : Val} {bs : List AByte} {n : Nat}
    {sg : Bool} (hc : c = .int n sg) (hv : AsgVal X m lhs rhs c w) (he : Mem.encode c w = some bs) :
    AmbJoin M (BytesAmb bs) := by
  rcases hv with ⟨n', sg', v, hc', hw, -, -⟩ | ⟨q, hc', -, -, -⟩
  · rw [hc', hw] at he; simp only [Mem.encode, Option.some.injEq] at he; rw [← he]
    exact AmbJoin.noFrag (by simp)
  · rw [hc] at hc'; rcases hc' with h | h <;> cases h

/-- **`destReuse`'s store by `reach_vcg_asgPIncLtK`** (`workset` below
`wM`'s `next`), its `KeptOut` consumed. -/
theorem ltkReuse (hT : L.target = .x86_64_linux) (hIK : IKeep I K) {S : PAS}
    (hS : S.OK L (act d) (aM L)) (hbx : S.bx = 5) (hbo : S.bo = 1) (hc : S.c = .int 8 false) (hKo : ¬ K 1)
    (hK : ∀ b, K b → b < wM.next) (hI : I (.stmt (.expr S.A) k (act d) stk (aM L), log))
    (h : ∀ M', FrB true L (VerifiedCC.Logic.setMem wM 1 S.off S.bs) (act d) (upd sc "p" (.ptr S.q')) M' →
      cellValAt M' 0 8 8 false 8 = some 5 ∧ M'.blocks 2 = (aM L).blocks 2 ∧ stepRest M' = stepRest (aM L) →
      I (.stmt .null k (act d) stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k (act d) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k (act d) stk (aM L), log) := by
  refine reach_vcg_asgPIncLtK hIK (reuse_frame hT) look_p rfl hS hbx (by rw [hbo]; decide)
    (storeOK_int hc hS.val hS.enc _) hK (hbo ▸ hKo) hI (fun M' hF' hk hI' => ?_) hS.ambJoin_q'
    (ambJoin_int hc hS.val hS.enc)
  rw [hbo] at hF' hk
  exact h M' hF' (kept_w hT hk) hI'

end

end VerifiedCC.Logic.VCG.Examples.PermsetDestEx
