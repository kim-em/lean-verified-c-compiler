/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic

/-!
# Frame rules: `x++;` and a `for` step `++x`

The frame forms of `exec_incDecStmt` and `exec_nullForIncDec`
(`VerifiedCCLogic/Rules.lean`), for an integer slot `x`: the statement
`x++;`, `--x;`, … (`vcg_incStmt`), and the end of a pass through a `for`
body whose step is such an operation on `x`, back to the loop head
(`vcg_nullForInc`). The continuation sees the frame with `x`'s new value
(`Fr.store`). The conversions of the operand (`hzc`) and of the result
(`hrc`) are premises of their own, so `c_val` computes each in turn. Their `Reach` twins are `reach_vcg_incStmt` and
`reach_vcg_nullForInc` (`ReachIncStmt.lean`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {Q : State → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x++;`, `--x;`** for an integer slot `x`. -/
theorem vcg_incStmt (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → Exec L E log Q (.stmt .null k A stk M')) :
    Exec L E log Q
      (.stmt (.expr (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) k A stk M) := by
  subst hzc hrc
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact exec_incDecStmt ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
    (h _ hF')

/-- **The end of a pass through a `for` body whose step is `++x`, `x--`,
…** for an integer slot `x`: the step, back to the loop head. -/
theorem vcg_nullForInc (hF : Fr L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' →
      Exec L E log Q (.stmt (.for c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc))
        body i) k A stk M')) :
    Exec L E log Q
      (.stmt .null (.loopFor c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc))
        body i k) A stk M) := by
  subst hzc hrc
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact exec_nullForIncDec ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
    (h _ hF')
end

attribute [c_stmt] vcg_incStmt vcg_nullForInc

end VerifiedCC.Logic.VCG
