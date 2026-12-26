/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachRules
import VerifiedCCLogic.AssignAgg

/-!
# Reach statement rules: structure assignment

The twins of `VerifiedCCLogic/AssignAgg.lean` (`lhs = src;` for a
structure or union without volatile parts or padding): the evaluation
passes through `AGS`, whose memories are the start's until the node's
step stores the source's bytes into a block not protected (`¬ K b`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **A structure assignment** evaluates silently to the bytes it stores,
written by `setMem` (`exec_assignAgg`). -/
theorem reach_assignAgg (hIK : IKeep I K) {a : Act} {m : Mem} {lhs src : Ast.Expr} {b off b' off' n al : Nat}
    {bs : List AByte} {cst fe : Bool} {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}
    (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) ec k a stk m,
      log))
    (hk : ∀ fp, I (.expr (.val (.agg bs) fp) ec k a stk (setMem m b off bs), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.agg bs) fp) ec k a stk (setMem m b off bs), log)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) ec k a stk m, log) := by
  refine reach_exprInv hIK
    (s₀ := .expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) ec k a stk m) rfl
    (AGS ⟨L, a⟩ m lhs src cst fe rp ty rc rl ty' cat loc b off b' off' n bs) (agsW lhs src) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_AGS_exists ha h hd
  · intro r m' h hd l st hs; exact step_AGS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A structure assignment statement** `lhs = src;` (`exec_assignAggStmt`). -/
theorem reach_assignAggStmt (hIK : IKeep I K) {a : Act} {m : Mem} {lhs src : Ast.Expr} {b off b' off' n al : Nat}
    {bs : List AByte} {cst fe : Bool} {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}
    {k : Cont} {stk : List Frame} (ha : AsgAgg ⟨L, a⟩ m lhs src b off b' off' n al bs) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem m b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem m b off bs), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignAgg hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

end

end VerifiedCC.Logic.VCG
