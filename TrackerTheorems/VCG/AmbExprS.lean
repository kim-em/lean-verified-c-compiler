import TrackerTheorems.VCG.AmbExprInv
import TrackerTheorems.VCG.AmbDispatch
import TrackerTheorems.VCG.AmbHeld
open Lean Elab Tactic in
elab "show_tag" : tactic => do
  let g ← getMainGoal
  logInfo m!"TAG {← g.getTag}"

namespace VerifiedCC.Logic.VCG
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### The reduct of a fragment redex is of the fragment -/

theorem exprOK_mk (n ty cat loc) : ExprOK (.mk n ty cat loc) = NodeOK' n := by
  simp only [ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, NodeOK', Bool.not_or, Bool.not_not]

theorem nodeOK'_kids {n : ExprNode} (hn : NodeOK' n = true) : VerifiedCC.Frontend.Slice.ExprNode.anyKid (fun n => !NodeOK n) n = false := by
  simp only [NodeOK', Bool.and_eq_true, Bool.not_eq_true'] at hn; exact hn.2

theorem kidsOf_frag {n : ExprNode} {es : List Ast.Expr} (hk : kidsOf n = some es) (hn : NodeOK' n = true) :
    rfragList (es.map .src) = true := by
  have ha := nodeOK'_kids hn
  have hn₁ : NodeOK n = true := by simp only [NodeOK', Bool.and_eq_true] at hn; exact hn.1
  cases n <;> (try simp [NodeOK] at hn₁) <;> (clear hn hn₁; simp_all [kidsOf, VerifiedCC.Frontend.Slice.ExprNode.anyKid, rfragList, rfragOK, ExprOK])

theorem nodeOK_of_vmStride {n : ExprNode} {sz} (h : vmStride n = some sz) : NodeOK n = false := by
  cases n <;> simp_all [vmStride, NodeOK]

set_option maxHeartbeats 4000000 in
theorem Red.frag {X : Ctx} {r m r' m'} (h : Red X r m r' m') (hf : rfragOK r = true) : rfragOK r' = true := by
  cases h
  all_goals (try (simp_all [rfragOK, rfragList]; done))
  all_goals (try (have := nodeOK_of_frag hf; simp [NodeOK] at this; done))
  all_goals (try (simp [rfragOK, ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid, NodeOK] at hf; done))
  all_goals (try (split <;> simp_all [rfragOK, rfragList, NodeOK', ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid]; done))
  all_goals (try (simp_all [rfragOK, rfragList, NodeOK', ExprOK, VerifiedCC.Frontend.Slice.Expr.anyNode, VerifiedCC.Frontend.Slice.ExprNode.anyKid]; done))
  case unfold =>
    rw [rfragOK, exprOK_mk] at hf
    simp only [rfragOK, hf, Bool.true_and]
    exact kidsOf_frag ‹_› hf
  case vmUnfold =>
    rw [rfragOK, exprOK_mk] at hf
    have := nodeOK_of_vmKids ‹_›
    simp [NodeOK', this] at hf
  case vmStride =>
    have := nodeOK_of_frag hf
    rw [nodeOK_of_vmStride ‹_›] at this; cases this
  case pendLift =>
    simp only [rfragOK, Bool.and_eq_true] at hf ⊢
    have hk := rfragList_get ‹_› hf.2
    simp only [rfragOK] at hk
    exact ⟨hf.1, rfragList_set hf.2 hk⟩
  all_goals
    have hn := nodeOK'_of_op hf
    have hk := nodeOK'_kids hn
    simp only [VerifiedCC.Frontend.Slice.ExprNode.anyKid, Bool.or_eq_false_iff] at hk
    (try split) <;> simp [rfragOK, hn, ExprOK, hk]

/-- Close a goal whose step needs a redex outside the fragment. -/
macro "frag_vac " h:term : tactic =>
  `(tactic| (exfalso; first
    | exact plug_builtin ‹_› $h
    | exact plugRet_builtin ‹_› $h
    | exact plug_call ‹_› $h
    | exact callStep_frag ‹_› $h
    | exact plug_stmtExpr ‹_› $h
    | exact plug_volStep ‹_› ‹_› $h
    | exact plug_volRedex ‹_› ‹_› $h
    | exact plugRet_atomicStep ‹_› ‹_› $h
    | exact plugRet_atomicVolStep ‹_› ‹_› $h
    | exact plug_atomicRedex ‹_› ‹_› $h
    | exact plug_atomicUBSome ‹_› ‹_› $h
    | exact plug2_volRMW ‹_› ‹_› $h
    | exact plug_volRMWRedex ‹_› ‹_› $h))

set_option maxHeartbeats 1000000 in
theorem expr_sim {K : KG} {L : Linked} {E : EnvSpec} {log : List Event} {e ev : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk stkv : List Frame} {m mv : Mem} (h : MRel K m mv) (he : ERel K m e ev)
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true)
    (hsc : ScopeOK m k) (hty : ContTy (TyOK L a.unit) k) (hc : ECTy c)
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hnub : ∀ l sv', Step L E log (.expr ev c k a stkv mv) l sv' → sv' ≠ .wrong) :
    ∃ sv', Step L E log (.expr ev c k a stkv mv) l sv' ∧ StRel K s' sv' ∧ SFragS s' := by
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  case discardV =>
    obtain ⟨vv, rfl, -⟩ := erel_val_inv he
    exact ⟨_, Step.discardV, StRel.stmt h, by simp_all [SFragS, sfragOK]⟩
  case discardL =>
    cases he
    exact ⟨_, Step.discardL, StRel.stmt h, by simp_all [SFragS, sfragOK]⟩
  case forStepV =>
    obtain ⟨vv, rfl, -⟩ := erel_val_inv he
    exact ⟨_, Step.forStepV, StRel.stmt h, by simp_all [SFragS, sfragOK, ECOK]⟩
  case iteV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.iteV (ht.trans ‹_›), StRel.stmt h, ?_⟩
    simp only [SFragS, ECOK, Bool.and_eq_true] at hf ⊢; split <;> simp_all [sfragOK]
  case whileV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.whileV (ht.trans ‹_›), ?_, ?_⟩ <;> split
    all_goals first | exact StRel.stmt h | simp_all [SFragS, ECOK, sfragOK, ContOK]
  case doV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.doV (ht.trans ‹_›), ?_, ?_⟩ <;> split
    all_goals first | exact StRel.stmt h | simp_all [SFragS, ECOK, ContOK, sfragOK]
  case forV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    refine ⟨_, Step.forV (ht.trans ‹_›), ?_, ?_⟩ <;> split
    all_goals first | exact StRel.stmt h | simp_all [SFragS, ECOK, ContOK, sfragOK]
  case condUB =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have ht := truth_rv h (erel_val_rv hr)
    exact absurd rfl (hnub _ _ (Step.condUB ‹_› (ht.trans ‹_›)))
  case retV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hv := erel_val_rv hr
    exact ⟨_, Step.retV (fun e => ‹_ → _› (hv.void.mp e)), StRel.ret h hv, by simp_all [SFragS]⟩
  case retMissingUB =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hv := erel_val_rv hr
    have := hv.void.mpr rfl; subst this
    exact absurd rfl (hnub _ _ (Step.retMissingUB ‹_›))
  case initV =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hacc := ‹accessOf _ _ _ = some _›
    have hi := ‹m.Initialise _ _ _ _ _ _ _›
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ _ = some bs := by cases hi with | mk _ _ he' => exact ⟨_, he'⟩
    have hv := (erel_val_rv hr).vrel hen
    obtain ⟨mv', hi', h'⟩ := h.initialise (plIff K) hv hi
    exact ⟨_, Step.initV hacc hc.1 hi', StRel.stmt h', by simp_all [SFragS, sfragOK]⟩
  case initUB =>
    obtain ⟨vv, rfl, hr⟩ := erel_val_inv he
    have hacc := ‹accessOf _ _ _ = some _›
    have hno := ‹¬ ∃ m', m.Initialise _ _ _ _ _ _ m'›
    refine absurd rfl (hnub _ _ (Step.initUB hacc fun ⟨mv', hi'⟩ => hno ?_))
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ vv = some bs := by cases hi' with | mk _ _ he' => exact ⟨_, he'⟩
    have hv := (erel_val_rv hr).vrel' hen
    exact h.initialise' (plIff K) hv hi'
  case initVol => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolCplxUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initAggV => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initAggUB => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initNullptr => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  case initNullptrUB => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  all_goals (show_tag; sorry)
set_option maxHeartbeats 1000000 in
theorem expr_prog {K : KG} {L : Linked} {E : EnvSpec} {log : List Event} {e ev : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk stkv : List Frame} {m mv : Mem} (h : MRel K m mv) (he : ERel K m e ev)
    (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true) (hc : ECTy c)
    {l : Option Event} {sv' : State} (hs : Step L E log (.expr ev c k a stkv mv) l sv') :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  have hfv : rfragOK ev = true := he.frag ▸ hf.1
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hfv; done))
  case discardV =>
    obtain ⟨v, rfl, -⟩ := erel_val_inv' he
    exact ⟨_, _, Step.discardV⟩
  case discardL =>
    cases he
    exact ⟨_, _, Step.discardL⟩
  case forStepV =>
    obtain ⟨v, rfl, -⟩ := erel_val_inv' he
    exact ⟨_, _, Step.forStepV⟩
  case iteV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.iteV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case whileV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.whileV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case doV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.doV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case forV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.forV ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case condUB =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    exact ⟨_, _, Step.condUB ‹_› ((truth_rv h (erel_val_rv hr)).symm.trans ‹_›)⟩
  case retV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have hv := erel_val_rv hr
    exact ⟨_, _, Step.retV (fun e => ‹_ → _› (hv.void.mpr e))⟩
  case retMissingUB =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have := (erel_val_rv hr).void.mp rfl; subst this
    exact ⟨_, _, Step.retMissingUB ‹_›⟩
  case initV =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have hi := ‹mv.Initialise _ _ _ _ _ _ _›
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ _ = some bs := by cases hi with | mk _ _ he' => exact ⟨_, he'⟩
    obtain ⟨m', hm'⟩ := h.initialise' (plIff K) ((erel_val_rv hr).vrel' hen) hi
    exact ⟨_, _, Step.initV ‹_› hc.1 hm'⟩
  case initUB =>
    obtain ⟨v, rfl, hr⟩ := erel_val_inv' he
    have hno := ‹¬ ∃ m', mv.Initialise _ _ _ _ _ _ m'›
    refine ⟨_, _, Step.initUB ‹accessOf _ _ _ = some _› ?_⟩
    rintro ⟨m', hi⟩; apply hno
    obtain ⟨bs, hen⟩ : ∃ bs, Mem.encode _ _ = some bs := by cases hi with | mk _ _ he' => exact ⟨_, he'⟩
    obtain ⟨mv', hi', -⟩ := h.initialise (plIff K) ((erel_val_rv hr).vrel hen) hi
    exact ⟨mv', hi'⟩
  case initVol => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initVolCplxUB => obtain ⟨h₁, -, -⟩ := hc; simp_all
  case initAggV => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initAggUB => obtain ⟨-, h₁, -⟩ := hc; exact absurd ‹_› (h₁ _)
  case initNullptr => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  case initNullptrUB => obtain ⟨-, -, h₁⟩ := hc; exact absurd ‹_› h₁
  all_goals (show_tag; sorry)

end VerifiedCC.Logic.VCG
