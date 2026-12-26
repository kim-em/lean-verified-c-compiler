/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-!
# Reach frame rules: `x++;` and a `for` step `++x`

The frame twins of `reach_incDecStmt` and `reach_nullForIncDec`
(`ReachStmt.lean`), for an integer slot `x`: the statement `x++;`, `--x;`,
… (`reach_vcg_incStmt`), and the end of a pass through a `for` body whose
step is such an operation on `x`, back to the loop head
(`reach_vcg_nullForInc`; cheapautom's `--k; ++nnt;` and
`for (...; ++i)`). The slot is in the frame and every protected block
is below the frame's entry memory's `next` (`hK`), so the slot is not
protected (`Fr.notK`); the continuation sees the frame with `x`'s new value.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x++;`, `--x;`** for an integer slot `x`: the conversions of the
operand (`hzc`) and of the result (`hrc`) are premises of their own, so
`c_val` processes them in order, before `intArith` and `wrapInt`; its
fallback may leave a conversion symbolic (`convInt L.target .uchar
(255 + 1)`, which denotes `0`). -/
theorem reach_vcg_incStmt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) k A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_incDecStmt hIK ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩
    hnk hI (h _ hF' (keptOut_storeMem _ _ _ _))

/-- **The end of a pass through a `for` body whose step is `++x`, `x--`,
…** for an integer slot `x`: the step, back to the loop head. -/
theorem reach_vcg_nullForInc (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String}
    {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType} {l : SrcPos}
    (hlo : LayOK L A t (.int n sg al)) {kl : IntKind} (hkl : t.ty = .int kl) {pre inc : Bool} {kd : ArithKind}
    {ct : QualType} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} {r : Int} (hct : ct.ty = .int kc)
    (hkd : arithIntOf kd = some (sg', w)) {z' : Int} (hzc : convInt L.target kc z = z')
    (har : intArith (if inc then .add else .sub) sg' w z' 1 = some r) {r' : Int} (hrc : convInt L.target kl r = r')
    {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc))
      body i k) A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd S x (.int v')) M' → KeptOut [s.b] M M' →
      I (.stmt (.for c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc)) body i) k A
        stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe)
        ty cat loc)) body i) k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt .null (.loopFor c (some (.mk (.incDec pre inc (.mk (.var (.local x)) t .lvalue l) kd ct fe) ty cat loc))
        body i k) A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_nullForIncDec hIK
    ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, kc, sg', w, hct, hkd, har⟩ hnk hI (h _ hF' (keptOut_storeMem _ _ _ _))
end

attribute [c_stmt] reach_vcg_incStmt reach_vcg_nullForInc

end VerifiedCC.Logic.VCG
