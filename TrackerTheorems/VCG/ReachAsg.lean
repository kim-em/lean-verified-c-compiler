/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachCond

/-!
# Reach statement rules: assignments of conditions and through lvalues

The twins of `VerifiedCCLogic/AssignC.lean` (`x = a || b;`, the condition
evaluated in observed memories) and `VerifiedCCLogic/AssignLv.lean` (an
assignment through an lvalue, its bytes written by `setMem`), each store
into a block not protected (`¬ K b`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-! ### Conditions assigned (`AssignC.lean`) -/

/-- **An assignment of a condition** evaluates silently to the elaborated
right-hand side's value `v`: the condition is evaluated in a memory `m'`
the start observes, and the final state is in `m'` after the store of
`v`'s bytes (`storeMem m' b n v`; `exec_assignC`). -/
theorem reach_assignC (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat}
    {v : Int} (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log))
    (hk : ∀ fp m', Observed m m' → I (.expr (.val (.int v) fp) c k a stk (storeMem m' b n v), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) c k a stk (storeMem m' b n v), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) c k a stk m) rfl
    (ASCnd ⟨L, a⟩ m lhs rhs ty cat loc b n v) (ascW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    cases h with
    | src => exact Kept.refl _
    | node ho => exact Observed.kept ho
    | pend ho => exact Observed.kept ho
    | done ho => exact (Observed.kept ho).trans (Kept.storeMem hK _ _)
  · intro r m' h hd; exact step_ASCnd_exists ha h hd
  · intro r m' h hd l st hs; exact step_ASCnd ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done ho => exact hk _ _ ho hI'
    | _ => simp [RExpr.done] at hd

/-- **A statement assigning a condition** (`exec_assignCStmt`). -/
theorem reach_assignCStmt (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool}
    {al : Nat} {v : Int} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame}
    (ha : AsgCnd ⟨L, a⟩ m lhs rhs b n s al v) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : ∀ m', Observed m m' → I (.stmt .null k a stk (storeMem m' b n v), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m' b n v), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignC hIK ha notAsm_discard hK hI₀ fun _ m' ho hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h m' ho)

/-! ### Assignments through an lvalue (`AssignLv.lean`) -/

/-- **An assignment through an lvalue** evaluates silently to the
elaborated right-hand side's value `w`, with its byte encoding `bs`
written (`exec_assignL`). -/
theorem reach_assignL (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk}
    {al : Nat} {w : Val} {bs : List AByte} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val w fp) ec k a stk (setMem m b off bs), log) →
      Reach (openLTS L E) I W Q (.expr (.val w fp) ec k a stk (setMem m b off bs), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs rhs) ty cat loc)) ec k a stk m) rfl
    (ASL ⟨L, a⟩ m lhs rhs ty cat loc b off w bs) (asgLW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_ASL_exists ha h hd
  · intro r m' h hd l st hs; exact step_ASL ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A statement assigning through an lvalue** (`exec_assignLStmt`). -/
theorem reach_assignLStmt (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk}
    {al : Nat} {w : Val} {bs : List AByte} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont}
    {stk : List Frame} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem m b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem m b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_assignL hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

/-- **A `for` step that is an assignment through an lvalue** (`exec_nullForAssignL`). -/
theorem reach_nullForAssignL (hIK : IKeep I K) {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk}
    {al : Nat} {w : Val} {bs : List AByte} {cnd : Option Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {body : Stmt} {i : ForInit} {k : Cont} {stk : List Frame} (ha : AsgL ⟨L, a⟩ m lhs rhs b off c al w bs)
    (hK : ¬ K b) (hI : I (.stmt .null (.loopFor cnd (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m, log))
    (h : I (.stmt (.for cnd (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk (setMem m b off bs), log) →
      Reach (openLTS L E) I W Q
        (.stmt (.for cnd (some (.mk (.assign lhs rhs) ty cat loc)) body i) k a stk (setMem m b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor cnd (some (.mk (.assign lhs rhs) ty cat loc)) body i k) a stk m,
      log) :=
  reach_nullForStep hIK hI fun hI₀ =>
    reach_assignL hIK ha notAsm_forStep hK hI₀ fun _ hI₁ => Only.reachSame hIK only_forStepV rfl rfl hI₁ h

end

end VerifiedCC.Logic.VCG
