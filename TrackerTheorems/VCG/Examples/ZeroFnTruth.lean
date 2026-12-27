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
local pointer `options` with no comparison. The member holds `NULL`. In
canonio that is eight integer zero bytes (its static initialiser): an
8-byte cell whose `cellValAt` is the unsigned integer 0. The other form
the rule covers is a stored null pointer's intact fragments. Either way
the `else` branch runs at the same memory `M`.

The third branch example applies the rule for a caller holding nauty's
seam continuation (any frame over `addCons m₀ cs`), specialising it at
`[]` and `M` (`hf [] M hF hK`).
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

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {t e : Stmt}
  {pT sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {b off : Nat} {ps : PtrSub}

/-- **Zero bytes** (`CellsAt _ _ _ 8 false [0]`): the `else` branch, at
`M` itself. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hloc : locVal ⟨L, A⟩ M (optLv pT sT c i f) = some (.blk b off ps)) (hz : CellsAt M b off 8 false [0])
    (hI : I (.stmt (iteOpt pT sT c i f t e) k A stk M, log))
    (hf : I (.stmt e k A stk M, log) → Reach (openLTS L E) I W Q (.stmt e k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (iteOpt pT sT c i f t e) k A stk M, log) :=
  reach_vcg_iteNullFnT hIK hF rfl (access_fp hT _ f) (by simp [volFree, namedObj, ptrObj]) hloc (.inr hz) hI hf

/-- **A stored null pointer** (`PtrAt _ _ _ (.addr 0)`): the same branch,
at `M` itself. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hloc : locVal ⟨L, A⟩ M (optLv pT sT c i f) = some (.blk b off ps)) (hp : PtrAt M b off (.addr 0))
    (hI : I (.stmt (iteOpt pT sT c i f t e) k A stk M, log))
    (hf : I (.stmt e k A stk M, log) → Reach (openLTS L E) I W Q (.stmt e k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (iteOpt pT sT c i f t e) k A stk M, log) :=
  reach_vcg_iteNullFnT hIK hF rfl (access_fp hT _ f) (by simp [volFree, namedObj, ptrObj]) hloc (.inl hp) hI hf

/-- **nauty's seam form** (`Seg274`): a continuation for every frame over
`addCons m₀ cs` and every memory, with the bound on the protected blocks,
gives the rule's by `hf [] M hF hK`. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hloc : locVal ⟨L, A⟩ M (optLv pT sT c i f) = some (.blk b off ps))
    (hnull : PtrAt M b off (.addr 0) ∨ CellsAt M b off 8 false [0]) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (iteOpt pT sT c i f t e) k A stk M, log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (iteOpt pT sT c i f t e) k A stk M, log) :=
  reach_vcg_iteNullFnT hIK hF rfl (access_fp hT _ f) (by simp [volFree, namedObj, ptrObj]) hloc hnull hI
    (hf [] M hF hK)

end

/-! ### Cells whose `cellValAt` is the integer 0 hold zero bytes -/

/-- **The function pointer read of such a cell succeeds**: it is the null
pointer, in the same memory (`loadV_zeroFn`), in a memory with no block
at address 0. -/
example {M : Mem} {b : BlockId} {off : Nat} {ps : PtrSub} (hz : CellsAt M b off 8 false [0]) (hn : NoZeroAddr M) :
    ∃ b' off', M.LoadV .fnPtr 8 (.blk b off ps) b' off' M (.ptr (.addr 0)) :=
  ⟨_, _, loadV_zeroFn (zeroCell_of_cellsAt hz) hn⟩

/-- **And every outcome of that read is that one**: under `NoZeroAddr`,
a successful load of the cell (`zeroCell_of_cellsAt`,
`loadV_zeroFn_inv`) is the null pointer, in the same memory. Without
`NoZeroAddr`, a live function block exposed at address 0 could be read
instead (`Decode.fnInts`). -/
example {M M' : Mem} {b : BlockId} {off : Nat} {ps : PtrSub} (hz : CellsAt M b off 8 false [0]) (hn : NoZeroAddr M)
    {b' off' : Nat} {v : Val} (hl : M.LoadV .fnPtr 8 (.blk b off ps) b' off' M' v) : M' = M ∧ v = .ptr (.addr 0) :=
  let ⟨_, _, h₁, h₂⟩ := loadV_zeroFn_inv (zeroCell_of_cellsAt hz) hn hl; ⟨h₁, h₂⟩

end VerifiedCC.Logic.VCG.Examples.ZeroFnTruthEx
