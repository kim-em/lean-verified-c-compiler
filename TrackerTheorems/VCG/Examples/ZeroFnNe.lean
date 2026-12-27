/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroFnTruth
import TrackerTheorems.VCG.Examples.ZeroPtr

/-!
# `if (dispatch.cleanup != NULL)` over zero bytes (nauty.c:530)

nauty's `OPTCALL(dispatch.cleanup)` at nauty.c:530 is
`if (dispatch.cleanup != NULL) …`. The frontend gives it as
`.cmp .ne .pointer` of the read of member 10 of composite 41 of the
static `dispatch` and of `NULL`, which is `(void *)0` converted to the
member's type (two `nullToPointer` conversions, the inner one with
`fromCast`). `reach_vcg_iteZero` (VCG/ZeroPtr.lean) already covers that
expression. These examples apply it to :530's exact expression, in the
form nauty states the fact:
* the member's bytes are an 8-byte cell whose `cellValAt` is the
  unsigned integer 0 (`CellsAt _ _ _ 8 false [0]`, the `NULL` of a
  zero-initialised static), brought to `ZeroCell` by `zeroCell_of_cellsAt`;
* `Good` comes from the member's location (`good_of_locVal`);
* the continuation is nauty's seam form: every frame over `addCons m₀ cs`,
  with the bound on the protected blocks.

`!=` takes the `else` branch; `==` takes the `then` branch. The other
form of a null member, a stored null pointer (`PtrAt _ _ _ (.addr 0)`),
is `condVal`'s, through `cv_ptrNe` (VCG/PtrEq.lean).
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroFnNeEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.ZeroPtrEx

/-- `dispatch.cleanup != NULL` (`o = .ne`) or `dispatch.cleanup == NULL`
(`o = .eq`), with nauty.c:530's composite (41) and member index (10); `sT`
is `dispatch`'s type and `f` the member's function type. -/
abbrev cleanupCmp (o : CmpOp) (sT : QualType) (f : FunType) : Ast.Expr :=
  cmpE o (rdInit sT 41 10 f) (nullE (fpT f))

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {t e : Stmt}
  {sT : QualType} {f : FunType} {b off : Nat} {ps : PtrSub}

/-- **`if (dispatch.cleanup != NULL) t else e`**, the member's bytes zero
bytes: the `else` branch, through nauty's seam continuation. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hvf : volFree ⟨L, A⟩ (initLv sT 41 10 f) = true)
    (hloc : locVal ⟨L, A⟩ M (initLv sT 41 10 f) = some (.blk b off ps)) (hz : CellsAt M b off 8 false [0])
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cleanupCmp .ne sT f) t e) k A stk M, log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cleanupCmp .ne sT f) t e) k A stk M, log) :=
  reach_vcg_iteZero hIK hF rfl (access_fp hT _ f) hvf (good_of_locVal hloc) hloc (zeroCell_of_cellsAt hz)
    (.inr rfl) (null_fp f) hK hI (fun _ _ _ _ hx => absurd (by decide) hx)
    (fun cs M' hF' hK' _ hI' => hf cs M' hF' hK' hI')

/-- **`if (dispatch.cleanup == NULL) t else e`**: the `then` branch. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hvf : volFree ⟨L, A⟩ (initLv sT 41 10 f) = true)
    (hloc : locVal ⟨L, A⟩ M (initLv sT 41 10 f) = some (.blk b off ps)) (hz : CellsAt M b off 8 false [0])
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cleanupCmp .eq sT f) t e) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt t k A stk M', log) → Reach (openLTS L E) I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cleanupCmp .eq sT f) t e) k A stk M, log) :=
  reach_vcg_iteZero hIK hF rfl (access_fp hT _ f) hvf (good_of_locVal hloc) hloc (zeroCell_of_cellsAt hz)
    (.inl rfl) (null_fp f) hK hI (fun cs M' hF' hK' _ hI' => ht cs M' hF' hK' hI')
    (fun _ _ _ _ hx => absurd hx (by decide))

end

end VerifiedCC.Logic.VCG.Examples.ZeroFnNeEx
