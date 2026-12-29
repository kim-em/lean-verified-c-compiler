/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallNest
import TrackerTheorems.VCG.HeapAssign

/-!
# Operands that read through heap pointers

`reach_andG` and `reach_orG` (`CallNest.lean`) run each operand under a
wrapper (`OpReach`): the operand's tree is plugged into the operator's
node, `w.plug (.src A)`. `OpReach.pure` gives one for an operand with a
value in the real memory (`pureVal`). A read through a heap pointer can
have none there: an indexed read through a raw ambiguous pointer
(`.amb`, `HeapView.lean`) whose class has no choice yet, for example,
since the addition has no pointer. The view covers the reads for which
`pureVal` has no result. Here an operand of the fragment (`HFrag`)
reading through the pointer
cells `E` (`code == firstcode[level]`, `ISELEMENT(active,cell1)`) runs to
the value the pure layer gives it in the view (`hview M E`), as
`reach_heap_pureI` runs a whole expression, here under the wrapper.

* `reach_heap_w`: the run of a related tree (`RRel`) under a wrapper
  free of pending stores (`Wrap.PendFree`) and an expression continuation
  that is not an `asm` operand's (`NotAsm c`), to the view's value, in a
  memory `HInv` allows: the entry memory with at most choices of `E`'s
  classes recorded, each `true` (a bound on what the run changes, not
  the exact memories it reaches). The wrapper needs nothing else.
* `OpReach.heap`: the operand, for a fixed list of cells `E` that are
  heap pointer cells (`HCells`) in every memory of `Pre`, with a value in
  the view there. The trace is unchanged; the memory after is `HInv`
  from a memory of `Pre` (the bound above).
* `OpReach.vcg_heap`: the same over the frame (`FrB`), which holds at
  the value (`FrB.heapInv`), as `reach_vcg_andG` and `reach_vcg_orG` ask:
  with the same scopes and a base memory with the recorded choices, the
  conclusion stating it existentially.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {log : List Event}

/-- **A related tree under a wrapper runs to the view's value**: from
`w.plug r`, `r` related to a partly evaluated tree `rv` of `A` in the
view (`PE`, `RRel`), in a real memory `m` of the run from `M₀`
(`HInv`), every run reaches `w.plug (.val (.int z) fp)`, `z` the view's
value of `A`, the footprint reads only, in a memory `HInv` allows from
`M₀` (a bound on the changes, the choices of `E`'s classes). The
wrapper has no pending store (`Wrap.PendFree`) and the continuation is
not an `asm` operand's (`NotAsm c`). -/
theorem reach_heap_w (hIK : IKeep I K) {A : Ast.Expr} {M₀ : Mem} {E : List HCell} (hE : HCells M₀ E)
    {z : Int} (hz : pureVal ⟨L, a⟩ (hview M₀ E) A = some z) {w : Wrap} {c : ExprCont} {k : Cont}
    {stk : List Frame} (hw : w.PendFree) (hc : NotAsm c)
    (h : ∀ M' fp, HInv M₀ E M' → Reads fp → I (.expr (w.plug (.val (.int z) fp)) c k a stk M', log) →
      Reach (openLTS L E') I W Q (.expr (w.plug (.val (.int z) fp)) c k a stk M', log)) :
    ∀ r rv m, HInv M₀ E m → PE ⟨L, a⟩ (hview M₀ E) A rv → RRel E r rv →
      I (.expr (w.plug r) c k a stk m, log) → Reach (openLTS L E') I W Q (.expr (w.plug r) c k a stk m, log) := by
  intro r rv
  induction hμ : VerifiedCC.Logic.W rv using Nat.strongRecOn generalizing r rv with
  | _ n ih =>
    intro m hI hpe hrel hI'
    cases hd : r.done with
    | some fp =>
      have hdv : rv.done = some fp := by rw [← hrel.done_eq]; exact hd
      obtain ⟨v, fp', hv, hfp, rfl⟩ := hpe.done_val (by simp [hdv]) (by simp [hz])
      rw [hz] at hv; cases hv
      cases hrel with
      | val _ => exact h m _ hI hfp hI'
    | none =>
      refine reach_wsteps hw hc hd (fun st e he => hrel.not_pend he)
        (fun r₀ x r' hp => hrel.inert_at hE hI hpe hp) (fun r₀ x r' hp => hrel.inert_ret hE hI hpe hp)
        (hrel.not_exprConflict hpe) (hrel.exists_red hE hI hpe hd) hI' fun r₀ x r' m' hp hr => ?_
      obtain ⟨rv', hpe', hrel', hlt, hI''⟩ := hrel.step hE hI hpe hp hr
      exact ih _ (hμ ▸ hlt) r' rv' rfl m' hI'' hpe' hrel'
        (hIK _ _ _ m m' rfl rfl
          (Kept.of_blocks (by rw [hI''.blocks, hI.blocks]) (by rw [hI''.next, hI.next]; exact Nat.le_refl _)) hI'
          (HeapSame.of_blocks (by rw [hI''.blocks, hI.blocks])).ok)

/-- **An operand reading through heap pointer cells** (module
documentation): for the cells `E`, heap pointer cells in every memory of
`Pre` with a value of `A` in the view there, `A` runs to that value, the
trace unchanged, in a memory `HInv` allows from the memory of `Pre`. -/
theorem OpReach.heap (hIK : IKeep I K) {A : Ast.Expr} {E : List HCell} (hf : HFrag A)
    {Pre : Mem → List Event → Prop}
    (hv : ∀ M log, Pre M log → HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E) A).isSome) :
    OpReach L E' I W Q a A Pre fun z ps M' log' => ps = [] ∧
      ∃ M, Pre M log' ∧ HInv M E M' ∧ pureVal ⟨L, a⟩ (hview M E) A = some z := by
  intro w c k stk M log hc _ hw hpre hI hcont
  obtain ⟨hE, hs⟩ := hv M log hpre
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  refine reach_heap_w hIK hE hz hw hc (fun M' fp hI' _ hI'' => ?_) _ _ M (.refl M E)
    (.src (.inl (by simp [hz]))) (.src hf) hI
  exact hcont w [] w (.inl rfl) (.nil w) z fp M' log ⟨rfl, M, hpre, hI', hz⟩ hI''

/-- **An operand reading through heap pointer cells, over the frame**: the
frame, in `Pre`, holds at the value, with the same scopes and a base
memory with the recorded choices (`FrB.heapInv`); the conclusion states
it existentially. -/
theorem OpReach.vcg_heap (hIK : IKeep I K) {heap : Bool} {A : Ast.Expr} {E : List HCell} (hf : HFrag A)
    {Pre : Mem → List Event → Prop}
    (hv : ∀ M log, Pre M log → HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E) A).isSome) :
    OpReach L E' I W Q a A (fun M log => (∃ m₀' S', FrB heap L m₀' a S' M) ∧ Pre M log)
      fun z ps M' log' => ps = [] ∧ (∃ m₀' S', FrB heap L m₀' a S' M') ∧
        ∃ M, Pre M log' ∧ HInv M E M' ∧ pureVal ⟨L, a⟩ (hview M E) A = some z := by
  refine (OpReach.heap hIK hf fun M log h => hv M log h.2).mono ?_
  rintro z ps M' log' ⟨rfl, M, ⟨⟨m₀', S', hF⟩, hp⟩, hI, hz⟩
  obtain ⟨m₀'', hF', -⟩ := hF.heapInv hI
  exact ⟨rfl, ⟨m₀'', S', hF'⟩, M, hp, hI, hz⟩

end

end VerifiedCC.Logic.VCG
