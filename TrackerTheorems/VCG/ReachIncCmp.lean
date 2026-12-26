/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachRules
import VerifiedCCLogic.IncCmp

/-!
# Reach statement rules: `I op c` and `while (I op c)`

The twins of `VerifiedCCLogic/IncCmp.lean`: the comparison of an
increment or decrement `I` (`while (--i > 0)` too) with a constant passes through `CIS`, whose memories are
the start's and, once `I`'s store is made, `storeMem m b n w`, `b` not
protected.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- Every memory of the comparison's evaluation keeps `K` of the start's. -/
theorem CIS.kept {X : Ctx} {m : Mem} {pre inc : Bool} {lhs : Ast.Expr} {k : ArithKind} {ct : QualType} {fe : Bool}
    {tyI : QualType} {catI : ValueCat} {locI : SrcPos} {o : CmpOp} {kc : CmpKind} {C : Ast.Expr} {c : Int} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b n : Nat} {v w z : Int} (hK : ¬ K b) {e : RExpr} {M : Mem}
    (h : CIS X m pre inc lhs k ct fe tyI catI locI o kc C c fe' ty cat loc b n v w z e M) : Kept K m M := by
  cases h with
  | node hI _ =>
    cases hI with
    | done => exact Kept.storeMem hK _ _
    | _ => exact Kept.refl _
  | done => exact Kept.storeMem hK _ _
  | _ => exact Kept.refl _

/-- **`I op c` evaluates silently** to the comparison of `I`'s value with
`c`, the new value stored into a block not protected (`exec_cmpInc`). -/
theorem reach_cmpInc (hIK : IKeep I K) {a : Act} {m : Mem} {lhs : Ast.Expr} {inc pre fe fe' : Bool} {k : ArithKind}
    {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind} {o : CmpOp} {kc : CmpKind} {c : Int}
    {tyI tyC ty : QualType} {catI catC cat : ValueCat} {locI locC loc : SrcPos}
    (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) (hk : cmpIsInt kc) {ec : ExprCont} {kc' : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC)
        fe') ty cat loc)) ec kc' a stk m, log))
    (hk' : ∀ fp, I (.expr (.val (.int (cmpRes o (incVal L.target pre kl x r) c)) fp) ec kc' a stk
        (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (cmpRes o (incVal L.target pre kl x r) c)) fp) ec kc' a stk
        (storeMem m b n (convInt L.target kl r)), log)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC)
        fe') ty cat loc)) ec kc' a stk m, log) := by
  refine reach_exprInv hIK rfl
    (CIS ⟨L, a⟩ m pre inc lhs k ct fe tyI catI locI o kc (.mk (.intConst c) tyC catC locC) c fe' ty cat loc b n
      (incVal L.target pre kl x r) (convInt L.target kl r) (cmpRes o (incVal L.target pre kl x r) c))
    (cisW lhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro e M h; exact CIS.kept hK h
  · intro e M h hd; exact step_CIS_exists ha hk h hd
  · intro e M h hd l st hs; exact step_CIS ha hk h hd hc hs
  · intro e M h hd hI'
    cases h with
    | done => exact hk' _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A `while` loop's test on `I op c`**, split on its value; the loop
goes on with the new value of `I`'s variable stored, its block not
protected (`exec_whileInc`). -/
theorem reach_whileInc (hIK : IKeep I K) {a : Act} {m : Mem} {lhs : Ast.Expr} {inc pre fe fe' : Bool}
    {k : ArithKind} {ct : QualType} {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind} {o : CmpOp}
    {kc : CmpKind} {c : Int} {tyI tyC ty : QualType} {catI catC cat : ValueCat} {locI locC loc : SrcPos}
    (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) (hk : cmpIsInt kc) {body : Stmt} {kc' : Cont} {stk : List Frame}
    (hK : ¬ K b)
    (hI : I (.stmt (.while (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
      (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body) kc' a stk m, log))
    (ht : cmpRes o (incVal L.target pre kl x r) c ≠ 0 →
      I (.stmt body (.loopWhile (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body kc') a stk (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
        (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body kc') a stk (storeMem m b n (convInt L.target kl r)), log))
    (hf : cmpRes o (incVal L.target pre kl x r) c = 0 →
      I (.stmt .null kc' a stk (storeMem m b n (convInt L.target kl r)), log) →
      Reach (openLTS L E) I W Q (.stmt .null kc' a stk (storeMem m b n (convInt L.target kl r)), log)) :
    Reach (openLTS L E) I W Q (.stmt (.while (.mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI)
      (.mk (.intConst c) tyC catC locC) fe') ty cat loc) body) kc' a stk m, log) := by
  refine Only.reachSame hIK only_whileS rfl rfl hI fun hI₀ =>
    reach_cmpInc hIK ha hk notAsm_whileCond hK hI₀ fun fp hI₁ => ?_
  by_cases hx : cmpRes o (incVal L.target pre kl x r) c = 0
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := cmpRes o (incVal L.target pre kl x r) c) (fp := fp)
      (c := .mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC) fe')
        ty cat loc) (body := body) (k := kc') (a := a) (stk := stk) (m := storeMem m b n (convInt L.target kl r))
    rw [ite_eq_right (fun h => h hx)] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (hf hx)
  · have ho := only_whileV (L := L) (E := E) (log := log) (x := cmpRes o (incVal L.target pre kl x r) c) (fp := fp)
      (c := .mk (.cmp o kc (.mk (.incDec pre inc lhs k ct fe) tyI catI locI) (.mk (.intConst c) tyC catC locC) fe')
        ty cat loc) (body := body) (k := kc') (a := a) (stk := stk) (m := storeMem m b n (convInt L.target kl r))
    rw [ite_eq_left hx] at ho
    exact Only.reachSame hIK ho rfl rfl hI₁ (ht hx)

end

end VerifiedCC.Logic.VCG
