/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtr

/-!
# A null function pointer member held as zero bytes

Regressions for `VCG/ZeroPtr.lean`, the expressions as the frontend gives
them (`NULL` is `(T *)(void *)0`, two `nullToPointer` conversions):

* nauty's `OPTCALL(dispatch.init)` (nauty.c:455, 530), that is
  `if (dispatch.init != NULL)`, `dispatch` a static struct whose `init`
  member's bytes are integer zero bytes: the `else` branch, on the frame
  after the observation; `==` takes the `then` branch.
* the read leaves the memory as it is: every outcome of the function
  pointer read of zero bytes is `.addr 0` in the same memory, the read's
  step in the expression too, and the memory after the comparison differs
  from the frame's only by the observation (the same blocks, the same
  `ambNext`). An object pointer read of the same bytes (`Decode.ptrInts`)
  bumps `ambNext`.
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroPtrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

abbrev intT : QualType := .mk (.int .int) {} none
abbrev vpT : QualType := .mk (.pointer (.mk .void {} none)) {} none
/-- A pointer to a function of type `f`. -/
abbrev fpT (f : FunType) : QualType := .mk (.pointer (.mk (.function f) {} none)) {} none

/-- `NULL` at type `t`, as the frontend gives it. -/
abbrev nullE (t : QualType) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) intT .rvalue default) false false [])
    vpT .rvalue default) false false []) t .rvalue default

/-- `dispatch.init`: member `i` of the static struct `dispatch` (of type
`sT`, composite `c`), a pointer to a function of type `f`. -/
abbrev initLv (sT : QualType) (c : CompositeId) (i : Nat) (f : FunType) : Ast.Expr :=
  .mk (.member (.mk (.var (.global "dispatch" none)) sT .lvalue default) c i) (fpT f) .lvalue default

/-- Its value. -/
abbrev rdInit (sT : QualType) (c : CompositeId) (i : Nat) (f : FunType) : Ast.Expr :=
  .mk (.conv .lvalue (initLv sT c i f) false false []) (fpT f) .rvalue default

abbrev cmpE (o : CmpOp) (a b : Ast.Expr) : Ast.Expr := .mk (.cmp o .pointer a b false) intT .rvalue default

theorem access_fp {L : Linked} (hT : L.target = .x86_64_linux) (es : Array EnumInfo) (f : FunType) :
    accessOf L.target es (fpT f) = some (.fnPtr, 8) := by rw [hT]; rfl

theorem null_fp {X : Ctx} {m : Mem} (f : FunType) : ptrVal X m (nullE (fpT f)) = some (.addr 0) :=
  pv_nullPtr rfl (pv_null rfl rfl)

theorem good_init {X : Ctx} {m : Mem} {sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {p : Ptr}
    (h : locVal X m (initLv sT c i f) = some p) : Good X m (initLv sT c i f) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {t e : Stmt}
  {sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {b off : Nat} {ps : PtrSub}

/-- **`if (dispatch.init != NULL) t else e`** (nauty's `OPTCALL`), the
member's bytes zero bytes: the `else` branch, on the frame after the
observation. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : Fr L m₀ A S M)
    (hvf : volFree ⟨L, A⟩ (initLv sT c i f) = true)
    (hloc : locVal ⟨L, A⟩ M (initLv sT c i f) = some (.blk b off ps)) (hcell : ZeroCell M b off 8)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cmpE .ne (rdInit sT c i f) (nullE (fpT f))) t e) k A stk M, log))
    (hf : ∀ cs M', Fr L (addCons m₀ cs) A S M' → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cmpE .ne (rdInit sT c i f) (nullE (fpT f))) t e) k A stk M, log) :=
  reach_vcg_iteZero hIK hF rfl (access_fp hT _ f) hvf (good_init hloc) hloc hcell (.inr rfl) (null_fp f) hK hI
    (fun _ _ _ _ hx => absurd (by decide) hx) (fun cs M' hF' _ _ hI' => hf cs M' hF' hI')

/-- `if (dispatch.init == NULL) t else e`: the `then` branch. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : Fr L m₀ A S M)
    (hvf : volFree ⟨L, A⟩ (initLv sT c i f) = true)
    (hloc : locVal ⟨L, A⟩ M (initLv sT c i f) = some (.blk b off ps)) (hcell : ZeroCell M b off 8)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cmpE .eq (rdInit sT c i f) (nullE (fpT f))) t e) k A stk M, log))
    (ht : ∀ cs M', Fr L (addCons m₀ cs) A S M' → I (.stmt t k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cmpE .eq (rdInit sT c i f) (nullE (fpT f))) t e) k A stk M, log) :=
  reach_vcg_iteZero hIK hF rfl (access_fp hT _ f) hvf (good_init hloc) hloc hcell (.inl rfl) (null_fp f) hK hI
    (fun cs M' hF' _ _ hI' => ht cs M' hF' hI') (fun _ _ _ _ hx => absurd hx (by decide))

end

/-! ### The read leaves the memory as it is -/

section
variable {M M' : Mem} {b off al : Nat} {ps : PtrSub}

/-- Every outcome of the function pointer read of zero bytes is the null
pointer, in the same memory. -/
example (hc : ZeroCell M b off al) (hn : NoZeroAddr M) {b' off' : Nat} {v : Val}
    (hl : M.LoadV .fnPtr al (.blk b off ps) b' off' M' v) : M' = M ∧ v = .ptr (.addr 0) :=
  let ⟨_, _, h₁, h₂⟩ := loadV_zeroFn_inv hc hn hl; ⟨h₁, h₂⟩

/-- So is the read's step in the expression: `dispatch.init`'s value. -/
example {L : Linked} {A : Act} {sT : QualType} {c : CompositeId} {i : Nat} {f : FunType}
    (hz : ZFn ⟨L, A⟩ M (initLv sT c i f) b off al) {k r' : RExpr}
    (hk : PE ⟨L, A⟩ M (initLv sT c i f) k)
    (hr : Red ⟨L, A⟩ (.op (.conv .lvalue (initLv sT c i f) false false []) (fpT f) [k]) M r' M') : M' = M :=
  (hz.red_node hk hr).1

/-- The memory after the comparison has the frame's blocks and `ambNext`:
only the observation is added. -/
example : (M.observe (.addr 0) (.addr 0) true).blocks = M.blocks ∧
    (M.observe (.addr 0) (.addr 0) true).ambNext = M.ambNext := ⟨rfl, rfl⟩

/-- An object pointer read of the same bytes bumps `ambNext`
(`Decode.ptrInts`): the reason the object pointer case is not this one. -/
example {v : Val} (hd : Decode M .ptr (List.replicate 8 (.int 0)) M' v) : M'.ambNext = M.ambNext + 1 := by
  cases hd with
  | ptrWhole hw => simp [Mem.wholePtr, List.replicate_succ] at hw
  | ptrInts _ hrf _ _ => obtain rfl := revealFrags_zero hrf; rfl
  | ptrIndet _ hrf hi => obtain rfl := revealFrags_zero hrf; rw [intBytes_zero] at hi; cases hi
  | indet hc => exact absurd rfl hc

end

end VerifiedCC.Logic.VCG.Examples.ZeroPtrEx
