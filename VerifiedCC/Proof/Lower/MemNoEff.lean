/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CallFree
import VerifiedCC.Proof.CStep.SimPlug

/-!
# Runtime expressions of no effect

`NoEffR r`: every node of the runtime expression `r` is a `noEffect`
node (`Slice.ExprNode.noEffect`, with the operands its node still holds
in source form), its `.src` parts included; it has no call in progress
(`.hole`) and no pending store (`.pend`). The operands of a call returned
in memory at statement position are of no effect (`MemCallAt`), and
stay so while C evaluates them: `NoEffR.red` covers every `C.Red` rule
(the rules of a node with an effect cannot fire, their redex not being
`NoEffR`), and `NoEffR.plug`, `NoEffR.rstep`, `NoEffR.rstar` lift it to
a redex step anywhere in the expression.

`MemMRAt.op` (Quake Q5 PR C2-low-1b-iii) keeps it of its operands: a
head of their decomposition is no combined redex, no `__builtin_trap()`
and no volatile access.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C VerifiedCC.Proof.CStep

/-- A node of no effect, with every operand it holds in source form. -/
def NodeNE (n : ExprNode) : Bool :=
  Frontend.Slice.ExprNode.noEffect n && !Frontend.Slice.ExprNode.anyKid (fun n => !Frontend.Slice.ExprNode.noEffect n) n

theorem noEffect_mk_nodeNE {n : ExprNode} {ty c l} : noEffect (.mk n ty c l) = NodeNE n := noEffect_mk

/-- **A runtime expression of no effect.** -/
inductive NoEffR : C.RExpr → Prop
  | src {e} : noEffect e = true → NoEffR (.src e)
  | val {v fp} : NoEffR (.val v fp)
  | loc {p fp} : NoEffR (.loc p fp)
  | op {n ty kids} : NodeNE n = true → (∀ k ∈ kids, NoEffR k) → NoEffR (.op n ty kids)
  | seqd {n ty fp e} : NodeNE n = true → NoEffR e → NoEffR (.seqd n ty fp e)

/-- The operands `kidsOf` unfolds of a node of no effect have none. -/
theorem nodeNE_kidsOf {n : ExprNode} {es : List Ast.Expr} (hn : NodeNE n = true) (h : kidsOf n = some es) :
    ∀ e ∈ es, noEffect e = true := by
  cases n
  all_goals first
    | (simp [NodeNE, Frontend.Slice.ExprNode.noEffect] at hn; done)
    | skip
  all_goals simp only [kidsOf, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals simp_all [NodeNE, Frontend.Slice.ExprNode.noEffect, Frontend.Slice.ExprNode.anyKid, noEffect]

/-- No node of no effect has `vmKids`. -/
theorem nodeNE_vmKids {n : ExprNode} {es : List Ast.Expr} (hn : NodeNE n = true) (h : vmKids n = some es) : False := by
  cases n <;> simp_all [vmKids, NodeNE, Frontend.Slice.ExprNode.noEffect]

/-- No node of no effect stores (`storeLhs`, `compoundLhs`). -/
theorem nodeNE_storeLhs {n : ExprNode} {l : Ast.Expr} (hn : NodeNE n = true) (h : storeLhs n = some l) : False := by
  cases n <;> simp_all [storeLhs, NodeNE, Frontend.Slice.ExprNode.noEffect]

theorem nodeNE_compoundLhs {n : ExprNode} {l : Ast.Expr} (hn : NodeNE n = true) (h : compoundLhs n = some l) : False := by
  cases n <;> simp_all [compoundLhs, NodeNE, Frontend.Slice.ExprNode.noEffect]

theorem nodeNE_vmStride {n : ExprNode} {sz : Ast.Expr} (hn : NodeNE n = true) (h : vmStride n = some sz) : False := by
  cases n <;> simp_all [vmStride, NodeNE, Frontend.Slice.ExprNode.noEffect]

theorem NoEffR.srcMap {es : List Ast.Expr} (h : ∀ e ∈ es, noEffect e = true) : ∀ k ∈ es.map C.RExpr.src, NoEffR k := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact .src (h e he)

/-- The second operands of the sequenced nodes of no effect have none. -/
theorem nodeNE_logAnd {a b : Ast.Expr} (h : NodeNE (.logAnd a b) = true) : noEffect b = true := by
  simp_all [NodeNE, Frontend.Slice.ExprNode.anyKid, noEffect]

theorem nodeNE_logOr {a b : Ast.Expr} (h : NodeNE (.logOr a b) = true) : noEffect b = true := by
  simp_all [NodeNE, Frontend.Slice.ExprNode.anyKid, noEffect]

theorem nodeNE_comma {a b : Ast.Expr} (h : NodeNE (.comma a b) = true) : noEffect b = true := by
  simp_all [NodeNE, Frontend.Slice.ExprNode.anyKid, noEffect]

theorem nodeNE_cond {c t e : Ast.Expr} (h : NodeNE (.cond c t e) = true) (b : Bool) :
    noEffect (if b then t else e) = true := by
  cases b <;> simp_all [NodeNE, Frontend.Slice.ExprNode.anyKid, noEffect]

/-- **Every rule of `C.Red` keeps an expression of no effect**: the rules
of the nodes of no effect give a value, a designator, the node's
operands in source form (`unfold`) or a sequenced operand in source form
(`logAndL`, `logOrL`, `condL`, `commaL`); no other rule's redex is of no
effect. -/
theorem NoEffR.red {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m') (hn : NoEffR r) : NoEffR r' := by
  cases h with
  | unfold hk =>
    cases hn with
    | src he => exact .op (noEffect_mk_nodeNE ▸ he) (NoEffR.srcMap (nodeNE_kidsOf (noEffect_mk_nodeNE ▸ he) hk))
  | vmUnfold hk =>
    cases hn with
    | src he => exact (nodeNE_vmKids (noEffect_mk_nodeNE ▸ he) hk).elim
  | @logAndL a b _ _ _ _ t =>
    cases hn with
    | op hnd _ => cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first
        | exact .val | exact .seqd hnd (.src (nodeNE_logAnd hnd))
  | @logOrL a b _ _ _ _ t =>
    cases hn with
    | op hnd _ => cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first
        | exact .val | exact .seqd hnd (.src (nodeNE_logOr hnd))
  | @condL c t e _ _ _ _ b =>
    cases hn with
    | op hnd _ => exact .seqd hnd (.src (nodeNE_cond hnd b))
  | commaL =>
    cases hn with
    | op hnd _ => exact .seqd hnd (.src (nodeNE_comma hnd))
  | pendLift _ hk =>
    cases hn with
    | op _ hks => cases hks _ (List.mem_of_getElem? hk)
  | pendLiftSeqd =>
    cases hn with
    | seqd _ he => cases he
  | pendFire => cases hn
  | vmStride hl => cases hn with | op hnd _ => exact (nodeNE_vmStride hnd hl).elim
  | defer hl => cases hn with | op hnd _ => exact (nodeNE_storeLhs hnd hl).elim
  | compoundRead hl => cases hn with | op hnd _ => exact (nodeNE_compoundLhs hnd hl).elim
  | compoundHeld hl => cases hn with | op hnd _ => exact (nodeNE_compoundLhs hnd hl).elim
  | compoundDrop hl => cases hn with | op hnd _ => exact (nodeNE_compoundLhs hnd hl).elim
  | _ =>
    first
      | exact .val
      | exact .loc
      | (cases hn <;> simp_all [NodeNE, Frontend.Slice.ExprNode.noEffect, noEffect_mk])

/-- An expression of no effect plugged with a redex: the redex is of no
effect, and so is the expression plugged with any other of no effect. -/
theorem NoEffR.plug {x r r' x' : C.RExpr} (hp : C.Plug x r r' x') (hx : NoEffR x) :
    NoEffR r ∧ (NoEffR r' → NoEffR x') := by
  induction hp with
  | here => exact ⟨hx, id⟩
  | @kid n ty kids i k r r' k' hk _ ih =>
    cases hx with
    | op hnd hks =>
      obtain ⟨h₁, h₂⟩ := ih (hks k (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h => .op hnd fun k₂ hk₂ => ?_⟩
      rcases List.mem_or_eq_of_mem_set hk₂ with hk₂ | rfl
      · exact hks k₂ hk₂
      · exact h₂ h
  | seqd _ ih =>
    cases hx with
    | seqd hnd he =>
      obtain ⟨h₁, h₂⟩ := ih he
      exact ⟨h₁, fun h => .seqd hnd (h₂ h)⟩
  | pend _ _ => cases hx

theorem NoEffR.rstep {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStep L a x m x' m')
    (hx : NoEffR x) : NoEffR x' := by
  obtain ⟨r, r', hp, -, hr⟩ := h
  obtain ⟨h₁, h₂⟩ := hx.plug hp
  exact h₂ (h₁.red hr)

theorem NoEffR.rstar {L : C.Linked} {a : C.Act} {x x' : C.RExpr} {m m' : C.Mem} (h : RStar L a x m x' m')
    (hx : NoEffR x) : NoEffR x' := by
  induction h with
  | refl => exact hx
  | step h₁ _ ih => exact ih (hx.rstep h₁)

end VerifiedCC.Proof.Lower
