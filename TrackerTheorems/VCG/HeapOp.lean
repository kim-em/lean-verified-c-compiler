/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallNest
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.CallComma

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
* `heapForms`: the partial evaluations of an operand of the fragment
  reading through the cells `E` of `m₁`, related to the view's, as
  `Forms` (`peForms`'s heap twin), in memories `HInv` allows from `m₁`.
* `OpReach.commaHeap`, `OpReach.asgCommaH`: `A, B` and `(lhs = R, B)` as
  operands with `B` of the fragment reading through heap pointer cells
  (naugraph.c:206's `(split1 = hint, ISELEMENT(active,split1))` with
  `active` ambiguous). Use them instead of `OpReach.commaPure` and
  `OpReach.asgComma` when `pureVal` of `B` is `none` in the real memory
  after `A` (an indexed read through an ambiguity whose class has no
  choice yet: `ptrVal` of the addition is `none`); their post is
  a memory `HInv` allows from the memory after `A`, not that memory
  itself, so use the pure ones whenever `B` is pure there.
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
          (Kept.of_blocks (by rw [hI''.blocks, hI.blocks]) (by rw [hI''.next, hI.next]; exact Nat.le_refl _)) hI')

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

/-- **The partial evaluations of an operand of the fragment** reading
through the cells `E` of `m₁` are `Forms` (`peForms`'s heap twin): the
real tree related to a partly evaluated tree of the view, in a memory
`HInv` allows from `m₁`. -/
theorem heapForms {m₁ : Mem} {E : List HCell} (hE : HCells m₁ E) {B : Ast.Expr} :
    Forms L a (fun r M => HInv m₁ E M ∧ ∃ rv, PE ⟨L, a⟩ (hview m₁ E) B rv ∧ RRel E r rv)
      VerifiedCC.Logic.W where
  nc := by rintro r M ⟨-, rv, hpe, hrel⟩ -; exact hrel.not_exprConflict hpe
  inert := by rintro r M ⟨hI, rv, hpe, hrel⟩ - r₀ x r' hp; exact hrel.inert_at hE hI hpe hp
  inertRet := by rintro r M ⟨hI, rv, hpe, hrel⟩ - r₀ x r' hp; exact hrel.inert_ret hE hI hpe hp
  step := by
    rintro r M ⟨hI, rv, hpe, hrel⟩ - r₀ x r' M' hp hr
    obtain ⟨rv', hpe', hrel', hlt, hI'⟩ := hrel.step hE hI hpe hp hr
    exact ⟨⟨hI', rv', hpe', hrel'⟩, by rw [hrel.W_eq, hrel'.W_eq]; exact hlt⟩
  ex := by
    rintro r M ⟨hI, rv, hpe, hrel⟩ hd
    obtain ⟨r₀, x, r', M', hp, hb, hr⟩ := hrel.exists_red hE hI hpe hd
    exact ⟨r₀, x, r', M', hp, hr, hb⟩

/-- **`A, B` is an operand with `B` reading through heap pointer cells**
(`OpReach.commaPure`'s heap twin; module documentation for when to use
which): `A` any evaluation over `Forms` from `m₀` whose done forms are
values at `m₁`, each of its memories and `m₁` keeping `K` of `m₀` (`hkept`, `hK₁`), and `B` of
the fragment with value `z` in the view of
`m₁` through the cells `E`. Its value is `z`, with no pending store, at a
memory `HInv` allows from `m₁`. -/
theorem OpReach.commaHeap (hIK : IKeep I K) {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {FA : RExpr → Mem → Prop} {μA : RExpr → Nat} {m₀ m₁ : Mem} {log₀ : List Event} {z : Int}
    (hA : Forms L a FA μA) (h0 : FA (.src A) m₀)
    (hAd : ∀ r M, FA r M → r.done.isSome → M = m₁ ∧ ∃ v fp, r = .val v fp)
    (hkept : ∀ r M, FA r M → Kept K m₀ M) (hK₁ : Kept K m₀ m₁)
    {E : List HCell} (hE : HCells m₁ E) (hf : HFrag B) (hBv : pureVal ⟨L, a⟩ (hview m₁ E) B = some z) :
    OpReach L E' I W Q a (.mk (.comma A B) ty cat loc) (fun M log => M = m₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ HInv m₁ E M' ∧ log' = log₀ ∧ r = z := by
  intro w c kk stk M log hc _ hw ⟨hM, hl⟩ hI hcont
  subst M log
  have hF := commaForms (A := A) (ty := ty) (cat := cat) (loc := loc) hA (heapForms (L := L) (a := a) hE (B := B))
    (fun h hd => (hAd _ _ h hd).2)
    (fun h hd => by
      obtain ⟨rfl, -⟩ := hAd _ _ h hd
      exact ⟨.refl _ E, .src B, .src (.inl (by simp [hBv])), .src hf⟩)
    (fun h hd => by
      obtain ⟨-, rv, hpe, hrel⟩ := h
      obtain ⟨z', fp, -, -, rfl⟩ := hpe.done_val (hrel.done_of hd) (by rw [hBv]; rfl)
      cases hrel
      exact ⟨_, _, rfl⟩)
    (fun h => (h.2.choose_spec.2.not_pend rfl).elim)
  refine reach_wForms hIK hF rfl hI hw hc ?_ (CmF.kept hkept fun _ _ h =>
    Kept.blocks_congr h.1.blocks (by rw [h.1.next]) hK₁) ?_ _ _ (.src h0)
  · intro r M h hd st e he
    subst he
    cases h with
    | lift h => exact h.2.choose_spec.2.not_pend rfl
    | pval h => exact h.2.choose_spec.2.not_pend rfl
  · intro r M h hd hI'
    obtain ⟨v, fp, fp', g, rfl, hI₁, rv, hpe, hrel⟩ := h.done_inv hd
    obtain ⟨z', fp'', hz', -, rfl⟩ := hpe.done_val (hrel.done_of rfl) (by rw [hBv]; rfl)
    rw [hBv] at hz'; cases hz'
    cases hrel with
    | val _ => exact hcont w [] w (.inl rfl) (.nil w) z _ M log₀ ⟨rfl, hI₁, rfl, rfl⟩ hI'

/-- **`(lhs = R, B)` is an operand with `B` reading through heap pointer
cells** (`OpReach.asgComma`'s heap twin): the assignment through an
lvalue (`AsgL`, at `m₀`) into a block not protected, then `B` of the
fragment with value `z` in the view of the memory after the store. -/
theorem OpReach.asgCommaH (hIK : IKeep I K) {lhs R B : Ast.Expr} {ty tya : QualType} {cat cata : ValueCat}
    {loc la : SrcPos} {m₀ : Mem} {b off : Nat} {ch : Chunk} {al : Nat} {v : Val} {bs : List AByte}
    {log₀ : List Event} {z : Int} (ha : AsgL ⟨L, a⟩ m₀ lhs R b off ch al v bs) (hK : ¬ K b)
    {E : List HCell} (hE : HCells (setMem m₀ b off bs) E) (hf : HFrag B)
    (hBv : pureVal ⟨L, a⟩ (hview (setMem m₀ b off bs) E) B = some z) :
    OpReach L E' I W Q a (.mk (.comma (.mk (.assign lhs R) tya cata la) B) ty cat loc)
      (fun M log => M = m₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ HInv (setMem m₀ b off bs) E M' ∧ log' = log₀ ∧ r = z :=
  OpReach.commaHeap hIK (ha.forms (ty := tya) (cat := cata) (loc := la)) .src
    (fun _ _ h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact ⟨rfl, _, _, rfl⟩)
    (fun _ _ h => h.kept hK) (Kept.setMem hK _ _) hE hf hBv

end

end VerifiedCC.Logic.VCG
