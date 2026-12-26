/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AsgCmpV
import TrackerTheorems.VCG.AsgCmpS

/-!
`reach_vcg_iteAsg` at the shape of nauty's
`if ((x = workset0 & g[lab[i]]) != 0)` (naugraph.c:422): `x` a `setword`
(`unsigned long`) local. The tree has the node shape of the frontend's for
that test (lean-cc's AST record), source positions abstracted to one `p`:
the assignment's node, then `0` converted by the usual arithmetic
conversions. The right operand `e` (abstracted too) and the side facts
are hypotheses; the point is that the rule's conclusion matches that
node shape, and that the branch taken is the `then` branch exactly when the
value stored is nonzero: `v` fits the `unsigned long` cell
(`wrapInt false 8 v = v`, as the frontend's right operand converted to
`unsigned long` does), so the value compared is the value stored.

`reach_vcg_iteAsgLt` at the shape of nautil.c:284's
`if ((orbits[i] = orbits[orbits[i]]) == i)`, `orbits` an `int *` local
pointing into the caller's array, `i` an `int` local (the node shape of
lean-cc's AST record, source positions abstracted to one `p`): the store
through `orbits[i]` (`asgL_int`), compared with `i`.
-/

namespace VerifiedCC.Logic.VCG.Examples.AsgCmpEx

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none

/-- `(x = e) != 0`, with the frontend's node shape. -/
abbrev cond (e : Ast.Expr) (tX : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64) (.mk (.assign (.mk (.var (.local "x")) tX .lvalue p) e) tUL .rvalue p)
    (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL .rvalue p) false) tI .rvalue p

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
    {p : SrcPos} {tX : QualType} (hF : Fr L m₀ A Sc M) {s : Slot} (hl : look Sc "x" = some s)
    (hlay : s.lay = .int 8 false 8) (hlo : LayOK L A tX (.int 8 false 8))
    {e : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M e = some v) (hwv : wrapInt false 8 v = v)
    (hR : pureVal ⟨L, A⟩ M (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL .rvalue p) =
      some 0)
    (hag : ∀ e₀, Sub e₀ (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL .rvalue p) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 8 v) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL
      .rvalue p))
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond e tX p) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd Sc "x" (.int v)) M' →
      I (.stmt (if v ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond e tX p) tS eS) k A stk M, log) := by
  refine reach_vcg_iteAsg hIK hF hl hlay hlo hv (by decide) hR hag hav hwv hK hI fun M' hF' hI' => ?_
  have e₁ : (cmpRes .ne v 0 ≠ 0) = (v ≠ 0) := by
    by_cases hz : v = 0 <;> simp [cmpRes, cmpNum, hz]
  simp only [e₁] at hI' ⊢
  exact h M' hF' hI'

/-- The value of the `int` local `x`. -/
abbrev rv (x : String) (t : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue p) false false []) t .rvalue p

/-- `o[e]`, `o` an `int *` local, as an lvalue. -/
abbrev elt (tP : QualType) (e : Ast.Expr) (p : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (rv "orbits" tP p) e 4 false) tP .rvalue p) true) tI .lvalue p

/-- `(orbits[i] = orbits[orbits[i]]) == i`. -/
abbrev orbCond (tP : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq (.signed 32) (.mk (.assign (elt tP (rv "i" tI p) p)
      (.mk (.conv .lvalue (elt tP (.mk (.conv .lvalue (elt tP (rv "i" tI p) p) false false []) tI .rvalue p) p)
        false false []) tI .rvalue p)) tI .rvalue p)
    (rv "i" tI p) false) tI .rvalue p

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
    {p : SrcPos} {tP : QualType} (hF : Fr L m₀ A Sc M) {b off : Nat}
    (hl : locVal ⟨L, A⟩ M (elt tP (rv "i" tI p) p) = some (.blk b off .whole))
    (hvf : volFree ⟨L, A⟩ (elt tP (rv "i" tI p) p) = true)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) (hs : SlotAt M b off 4 4)
    {v : Int} (hv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (elt tP (.mk (.conv .lvalue (elt tP (rv "i" tI p) p)
      false false []) tI .rvalue p) p) false false []) tI .rvalue p) = some v)
    (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    {y : Int} (hR : pureVal ⟨L, A⟩ M (rv "i" tI p) = some y)
    (hag : ∀ e₀, Sub e₀ (rv "i" tI p) →
      ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M b (rv "i" tI p)) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (orbCond tP p) tS eS) k A stk M, log))
    (h : ∀ M', Fr L (VerifiedCC.Logic.setMem m₀ b off ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) A Sc M' →
      I (.stmt (if v = y then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v = y then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (orbCond tP p) tS eS) k A stk M, log) := by
  refine reach_vcg_iteAsgLt hIK hF (asgL_int hl hvf rfl hacc hs hv) hb hsh (by decide) hR hag hav hKb hK hI
    fun M' hF' _ hI' => ?_
  have e₁ : (cmpRes .eq v y ≠ 0) = (v = y) := by
    by_cases hz : v = y <;> simp [cmpRes, cmpNum, hz]
  simp only [e₁] at hI' ⊢
  exact h M' hF' hI'

/-- **`reach_vcg_iteAsgLtS` with `orbits`'s block shared** (orbjoin's
case: its specification does not give the caller's array unshared): the
same test as above, `reach_vcg_iteAsgLt`'s unshared premise false here
(`hshd`), the integer store's `StoreOK` by `StoreOK.ints`. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
    {p : SrcPos} {tP : QualType} (hF : FrB heap L m₀ A Sc M) {b off : Nat}
    {blk : Block} (hshd : M.blocks b = some blk ∧ blk.shared = true)
    (hl : locVal ⟨L, A⟩ M (elt tP (rv "i" tI p) p) = some (.blk b off .whole))
    (hvf : volFree ⟨L, A⟩ (elt tP (rv "i" tI p) p) = true)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) (hs : SlotAt M b off 4 4)
    {v : Int} (hv : pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (elt tP (.mk (.conv .lvalue (elt tP (rv "i" tI p) p)
      false false []) tI .rvalue p) p) false false []) tI .rvalue p) = some v)
    (hb : b < m₀.next) {y : Int} (hR : pureVal ⟨L, A⟩ M (rv "i" tI p) = some y)
    (hag : ∀ e₀, Sub e₀ (rv "i" tI p) →
      ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M b (rv "i" tI p)) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (orbCond tP p) tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off ((bytesOfInt 4 v).map VerifiedCC.C.AByte.int)) A Sc M' →
      I (.stmt (if v = y then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v = y then tS else eS) k A stk M', log)) :
    ¬ (∀ blk', M.blocks b = some blk' → blk'.shared = false) ∧
      Reach (openLTS L E) I W Q (.stmt (.ite (orbCond tP p) tS eS) k A stk M, log) := by
  refine ⟨fun hu => by simpa [hshd.2] using hu _ hshd.1, ?_⟩
  refine reach_vcg_iteAsgLtS hIK hF (asgL_int hl hvf rfl hacc hs hv) hb StoreOK.ints (by decide) hR hag hav hKb hK hI
    fun M' hF' _ hI' => ?_
  have e₁ : (cmpRes .eq v y ≠ 0) = (v = y) := by
    by_cases hz : v = y <;> simp [cmpRes, cmpNum, hz]
  simp only [e₁] at hI' ⊢
  exact h M' hF' hI'

end VerifiedCC.Logic.VCG.Examples.AsgCmpEx
