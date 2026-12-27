/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AsgCmpV
import TrackerTheorems.VCG.FrameStore

/-!
# `(lv = e) op R` into a possibly shared block

`reach_vcg_iteAsgLt` asks the written block to be unshared. A store of an
integer's bytes keeps the memory sound into a shared block too
(`StoreOK.ints`), so `reach_vcg_iteAsgLtS` asks `StoreOK` instead, as
`FrB.setMemS_lt` does: nauty's orbjoin (nautil.c:284,
`if ((orbits[i] = orbits[orbits[i]]) == i)`) writes the caller's
`orbits`, of which its specification gives writability but not that it
is unshared.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if ((lv = e) op R) tb else eb`**, the comparison's left operand the
bare assignment (no conversion around it), an integer comparison
(`cmpIsInt`): a `Reach` rule for an integer lvalue `lv` designating a
slot (`AsgL`) of a block `b` below the entry memory's `next` (`hb`), the
store keeping the memory sound (`StoreOK`: the block unshared, or the
bytes shareable, as an integer's always are, `StoreOK.ints`), the block
not protected, and `R` pure of value `y`, its reads avoiding the block
(`LoadsAvoid`) and every subexpression's values agreeing across the store
(`ValsAgree`). The continuation of the branch the comparison of `v` with
`y` picks gets the frame (of either mode) after the write, made in both
the entry and the current memory, and the protected blocks' bound for
the new entry memory. -/
theorem reach_vcg_iteAsgLtS (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat}
    {c : Chunk} {al : Nat} {v : Int} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off c al (.int v) bs)
    (hb : b < m₀.next) (hst : StoreOK M b bs)
    {tyA : QualType} {catA : ValueCat} {locA : SrcPos} {o : CmpOp} {kcm : CmpKind} {R : Ast.Expr} {fe' : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {y : Int} (hkc : cmpIsInt kcm) (hR : pureVal ⟨L, A⟩ M R = some y)
    (hag : ∀ e₀, Sub e₀ R → ValsAgree ⟨L, A⟩ (VerifiedCC.Logic.setMem M b off bs) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M b R) {tS eS : Stmt} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M,
      log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) →
      I (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if cmpRes o v y ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.cmp o kcm (.mk (.assign lhs rhs) tyA catA locA) R fe') ty cat loc) tS eS) k A stk M, log) := by
  let J : ACmp := ⟨lhs, rhs, tyA, catA, locA, o, kcm, R, fe', ty, cat, loc, b, asgLPend b off bs,
    VerifiedCC.Logic.setMem M b off bs, v, y⟩
  have hS : J.OK L A M := { asg := AsgL.asgOK ha, kc := hkc, rv := hR, agR := hag, avR := hav }
  exact reach_iteAsgV (S := J) hIK hS hKb hI
    (h _ (hF.setMemS_lt hb hst off (ha.ambJoin hF.base.ok)) (by simpa using hK))

end

end VerifiedCC.Logic.VCG
