/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Changes
import TrackerTheorems.VCG.ReachAsg

/-!
# Compound assignments through an lvalue, outside the frame

`lhs op= rhs;` with `lhs` designating an integer object of a block below
the frame's entry memory's `next` (`*set2 |= bit[...]`, `set2[i] |= ...`
in nautil.c's `permset`): `exec_compoundLStmt` (`CompoundLv.lean`) with
the frame moved by `Fr.setMem_lt`, its entry memory written too.

* `vcg_compoundLt`: the `Exec` rule.
* `reach_compoundL`, `reach_compoundLStmt`: the `Reach` twins of
  `exec_compoundL` and `exec_compoundLStmt` (`ReachAsg.lean`'s pattern:
  the store is into a block not protected, `¬ K b`).
* `reach_vcg_compoundLt`: the `Reach` rule, in `reach_vcg_assignLt`'s
  premise order.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind} {b off n : Nat} {s : Bool}
  {al : Nat} {x y z : Int} {kl : IntKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **A compound assignment through an lvalue** evaluates silently to the
value it stores, its bytes written (`exec_compoundL`). -/
theorem reach_compoundL (hIK : IKeep I K) {a : Act} {m : Mem}
    (ha : CpdL ⟨L, a⟩ m lhs rhs o kd ct tc fc b off n s al x y z kl) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int (convInt L.target kl z)) fp) ec k a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl z))), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (convInt L.target kl z)) fp) ec k a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl z))), log)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) ec k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) ec k a stk m)
    rfl (CSL ⟨L, a⟩ m (.compoundAssign o kd lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n (convInt L.target kl z))
    (cpdLW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.setMem hK _ _
  · intro r m' h hd; exact step_CSL_exists ha h hd
  · intro r m' h hd l st hs; exact step_CSL ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A compound assignment statement through an lvalue** (`exec_compoundLStmt`). -/
theorem reach_compoundLStmt (hIK : IKeep I K) {a : Act} {m : Mem}
    (ha : CpdL ⟨L, a⟩ m lhs rhs o kd ct tc fc b off n s al x y z kl) {k : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem m b off (cpdLBytes n (convInt L.target kl z))), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem m b off (cpdLBytes n (convInt L.target kl z))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_compoundL hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

variable {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs op= rhs;` into a block below the frame's entry memory's
`next`**, the block unshared: the frame holds after the store, made on
both sides (`Fr.setMem_lt`). -/
theorem vcg_compoundLt (hF : Fr L m₀ A S M) (ha : CpdL ⟨L, A⟩ M lhs rhs o kd ct tc fc b off n s al x y z kl)
    (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {Q' : State → Prop}
    (h : ∀ M', Fr L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))) A S M' →
      Exec L E log Q' (.stmt .null k A stk M')) :
    Exec L E log Q' (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M) :=
  exec_compoundLStmt ha (h _ (hF.setMem_lt hb hsh _ _))

/-- **The `Reach` twin of `vcg_compoundLt`**, the block not protected
(`¬ K b`), in `reach_vcg_assignLt`'s premise order. -/
theorem reach_vcg_compoundLt (hIK : IKeep I K) (hF : Fr L m₀ A S M)
    (ha : CpdL ⟨L, A⟩ M lhs rhs o kd ct tc fc b off n s al x y z kl) (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log))
    (h : ∀ M', Fr L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log) :=
  reach_compoundLStmt hIK ha hKb hI (h _ (hF.setMem_lt hb hsh _ _) (by simpa using hK))

end

end VerifiedCC.Logic.VCG
