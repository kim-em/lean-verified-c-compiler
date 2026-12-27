/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroFnTruth
import TrackerTheorems.VCG.Examples.ZeroPtr

/-!
# The truth of a null function pointer member: `if (p->f)`

Regressions for `VCG/ZeroFnTruth.lean`, with nauty.c:274's shape: the
condition is `options->userrefproc` itself, the member read through the
local pointer `options` with no comparison. The member holds `NULL`, as
bytes that read as the integer 0 (an initialiser of zero bytes) or as a
stored null pointer. Either way the `else` branch runs, in the same
memory.
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroFnTruthEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.ZeroPtrEx

/-- `options->f`: member `i` (a pointer to a function of type `f`) of the
structure (of type `sT`, composite `c`) the local pointer `options` (of
type `pT`) points to. -/
abbrev optLv (pT sT : QualType) (c : CompositeId) (i : Nat) (f : FunType) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "options")) pT .lvalue default) false false [])
    pT .rvalue default) false) sT .lvalue default) c i) (fpT f) .lvalue default

/-- `if (options->f) t else e`. -/
abbrev iteOpt (pT sT : QualType) (c : CompositeId) (i : Nat) (f : FunType) (t e : Stmt) : Stmt :=
  .ite (.mk (.conv .lvalue (optLv pT sT c i f) false false []) (fpT f) .rvalue default) t e

theorem good_opt {X : Ctx} {m : Mem} {pT sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {p : Ptr}
    (h : locVal X m (optLv pT sT c i f) = some p) : Good X m (optLv pT sT c i f) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {t e : Stmt}
  {pT sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {b off : Nat} {ps : PtrSub}

/-- **Zero bytes** (`CellsAt _ _ _ 8 false [0]`): the `else` branch, the
frame unchanged. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hloc : locVal ⟨L, A⟩ M (optLv pT sT c i f) = some (.blk b off ps)) (hz : CellsAt M b off 8 false [0])
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (iteOpt pT sT c i f t e) k A stk M, log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (iteOpt pT sT c i f t e) k A stk M, log) :=
  reach_vcg_iteNullFnT hIK hF rfl (access_fp hT _ f) (by simp [volFree, namedObj, ptrObj]) (good_opt hloc) hloc (.inr hz) hK hI
    fun cs M' hF' _ hI' => hf cs M' hF' hI'

/-- **A stored null pointer** (`PtrAt _ _ _ (.addr 0)`): the same branch. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hloc : locVal ⟨L, A⟩ M (optLv pT sT c i f) = some (.blk b off ps)) (hp : PtrAt M b off (.addr 0))
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (iteOpt pT sT c i f t e) k A stk M, log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (iteOpt pT sT c i f t e) k A stk M, log) :=
  reach_vcg_iteNullFnT hIK hF rfl (access_fp hT _ f) (by simp [volFree, namedObj, ptrObj]) (good_opt hloc) hloc (.inl hp) hK hI
    fun cs M' hF' _ hI' => hf cs M' hF' hI'

end

/-! ### Bytes that read as the integer 0 are zero bytes -/

/-- The read of a function pointer from eight bytes that read as the
integer 0 is the null pointer, in the same memory (`zeroCell_of_cellsAt`,
`loadV_zeroFn_inv`). -/
example {M M' : Mem} {b : BlockId} {off : Nat} {ps : PtrSub} (hz : CellsAt M b off 8 false [0]) (hn : NoZeroAddr M)
    {b' off' : Nat} {v : Val} (hl : M.LoadV .fnPtr 8 (.blk b off ps) b' off' M' v) : M' = M ∧ v = .ptr (.addr 0) :=
  let ⟨_, _, h₁, h₂⟩ := loadV_zeroFn_inv (zeroCell_of_cellsAt hz) hn hl; ⟨h₁, h₂⟩

end VerifiedCC.Logic.VCG.Examples.ZeroFnTruthEx
