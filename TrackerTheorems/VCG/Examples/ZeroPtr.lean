/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtr
import TrackerTheorems.NautyCanonIO.Program

/-!
# A null function pointer member held as zero bytes

Regressions for `VCG/ZeroPtr.lean`, the expressions as the frontend gives
them. `NULL` is `((void *)0)`, the explicit cast a `nullToPointer`
conversion with `fromCast` set; the comparison converts it implicitly to
the function pointer type (C17 6.5.9p5), a second `nullToPointer` without
`fromCast`.

* `stmt455_eq`: the statement in the frontend's tree of nauty.c
  (`TrackerTheorems.NautyCanonIO.nauty`, function 355, `nauty`; its
  body's statement 59) is checked against the statement shape
  `.ite (initCmp .ne ..) s .null`. Only the source positions, the struct's
  type, its composite and member index, the function type and the `then`
  branch (the call) are left free; the fixtures below are that expression.
* nauty's `OPTCALL(dispatch.init)` (nauty.c:455), that is
  `if (dispatch.init != NULL)`, `dispatch` a static struct whose `init`
  member's bytes are integer zero bytes: the `else` branch, on the frame
  (either mode, `FrB heap`) after the observation; `==` takes the `then`
  branch. `OPTCALL(dispatch.cleanup)` (nauty.c:530) is the same rule on
  the `cleanup` member.
* the read leaves the memory as it is: every outcome of the function
  pointer read of zero bytes is `.addr 0` in the same memory, and so is
  the read's step in the expression. The comparison's step ends in exactly
  `M.observe (.addr 0) (.addr 0) true`, which has `M`'s blocks and
  `ambNext`. An object pointer read of the same bytes (`Decode.ptrInts`)
  bumps `ambNext`.
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroPtrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

abbrev intT : QualType := .mk (.int .int) {} none
abbrev vpT : QualType := .mk (.pointer (.mk .void {} none)) {} none
/-- A pointer to a function of type `f`. -/
abbrev fpT (f : FunType) : QualType := .mk (.pointer (.mk (.function f) {} none)) {} none

/-- `NULL`, `((void *)0)` (the inner, explicit conversion, `fromCast`
set), converted implicitly to the pointer type `t` (the outer); the
positions `l₁ l₂ l₃` are the `0`'s and the two conversions'. -/
abbrev nullE (t : QualType) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) intT .rvalue l₁) true false [])
    vpT .rvalue l₂) false false []) t .rvalue l₃

/-- `dispatch.init`: member `i` of the static struct `dispatch` (of type
`sT`, composite `c`), a pointer to a function of type `f`. -/
abbrev initLv (sT : QualType) (c : CompositeId) (i : Nat) (f : FunType) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.var (.global "dispatch" none)) sT .lvalue l₁) c i) (fpT f) .lvalue l₂

/-- Its value. -/
abbrev rdInit (sT : QualType) (c : CompositeId) (i : Nat) (f : FunType) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (initLv sT c i f l₁ l₂) false false []) (fpT f) .rvalue l₃

abbrev cmpE (o : CmpOp) (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.cmp o .pointer a b false) intT .rvalue l

/-- `dispatch.init != NULL` (`o = .ne`) or `dispatch.init == NULL`
(`o = .eq`), at positions `l₁ … l₇`. -/
abbrev initCmp (o : CmpOp) (sT : QualType) (c : CompositeId) (i : Nat) (f : FunType)
    (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) : Ast.Expr :=
  cmpE o (rdInit sT c i f l₁ l₂ l₃) (nullE (fpT f) l₄ l₅ l₆) l₇

/-- `nauty`'s statement 59 in the frontend's tree of nauty.c (module
documentation). -/
def stmt455 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[355]? with
  | some d => if d.symbol = "nauty" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => ss[59]?
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:455 is `.ite (initCmp .ne ..) s .null`.** -/
theorem stmt455_eq : ∃ (sT : QualType) (c : CompositeId) (i : Nat) (f : FunType)
    (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) (s : Stmt),
    stmt455 = some (.ite (initCmp .ne sT c i f l₁ l₂ l₃ l₄ l₅ l₆ l₇) s .null) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

variable {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos}

theorem access_fp {L : Linked} (hT : L.target = .x86_64_linux) (es : Array EnumInfo) (f : FunType) :
    accessOf L.target es (fpT f) = some (.fnPtr, 8) := by rw [hT]; rfl

theorem null_fp {X : Ctx} {m : Mem} {f : FunType} : ptrVal X m (nullE (fpT f) l₄ l₅ l₆) = some (.addr 0) :=
  pv_nullPtr rfl (pv_null rfl rfl)

theorem good_init {X : Ctx} {m : Mem} {sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {p : Ptr}
    (h : locVal X m (initLv sT c i f l₁ l₂) = some p) : Good X m (initLv sT c i f l₁ l₂) :=
  .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, by simp [h]⟩))))

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {t e : Stmt}
  {sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {b off : Nat} {ps : PtrSub}

/-- **`if (dispatch.init != NULL) t else e`** (nauty's `OPTCALL`), the
member's bytes zero bytes: the `else` branch, on the frame after the
observation. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hvf : volFree ⟨L, A⟩ (initLv sT c i f l₁ l₂) = true)
    (hloc : locVal ⟨L, A⟩ M (initLv sT c i f l₁ l₂) = some (.blk b off ps)) (hcell : ZeroCell M b off 8)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (initCmp .ne sT c i f l₁ l₂ l₃ l₄ l₅ l₆ l₇) t e) k A stk M, log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → I (.stmt e k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (initCmp .ne sT c i f l₁ l₂ l₃ l₄ l₅ l₆ l₇) t e) k A stk M, log) :=
  reach_vcg_iteZero hIK hF rfl (access_fp hT _ f) hvf (good_init hloc) hloc hcell (.inr rfl) null_fp hK hI
    (fun _ _ _ _ _ hx => absurd (by decide) hx) (fun cs M' hF' ho _ _ hI' => hf cs M' hF' ho hI')

/-- `if (dispatch.init == NULL) t else e`: the `then` branch. -/
example (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hvf : volFree ⟨L, A⟩ (initLv sT c i f l₁ l₂) = true)
    (hloc : locVal ⟨L, A⟩ M (initLv sT c i f l₁ l₂) = some (.blk b off ps)) (hcell : ZeroCell M b off 8)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (initCmp .eq sT c i f l₁ l₂ l₃ l₄ l₅ l₆ l₇) t e) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → I (.stmt t k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt t k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (initCmp .eq sT c i f l₁ l₂ l₃ l₄ l₅ l₆ l₇) t e) k A stk M, log) :=
  reach_vcg_iteZero hIK hF rfl (access_fp hT _ f) hvf (good_init hloc) hloc hcell (.inl rfl) null_fp hK hI
    (fun cs M' hF' ho _ _ hI' => ht cs M' hF' ho hI') (fun _ _ _ _ _ hx => absurd hx (by decide))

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
    (hz : ZFn ⟨L, A⟩ M (initLv sT c i f l₁ l₂) b off al) {k r' : RExpr}
    (hk : PE ⟨L, A⟩ M (initLv sT c i f l₁ l₂) k)
    (hr : Red ⟨L, A⟩ (.op (.conv .lvalue (initLv sT c i f l₁ l₂) false false []) (fpT f) [k]) M r' M') : M' = M :=
  (hz.red_node hk hr).1

/-- The comparison's step, its operands done, ends in exactly the memory
with the observation recorded, which has `M`'s blocks and `ambNext`. -/
example {L : Linked} {A : Act} {sT : QualType} {c : CompositeId} {i : Nat} {f : FunType} {f₁ f₂ : Footprint}
    (h₁ : Reads f₁) (h₂ : Reads f₂) {r' : RExpr}
    (hr : Red ⟨L, A⟩ (.op (.cmp .ne .pointer (rdInit sT c i f l₁ l₂ l₃) (nullE (fpT f) l₄ l₅ l₆) false) intT
      [.val (.ptr (.addr 0)) f₁, .val (.ptr (.addr 0)) f₂]) M r' M') :
    M' = M.observe (.addr 0) (.addr 0) true ∧ M'.blocks = M.blocks ∧ M'.ambNext = M.ambNext := by
  obtain ⟨_, -, -, rfl⟩ := red_zcmp (.inr rfl) (.val h₁) (.ptr null_fp h₂) null_fp hr
  exact ⟨rfl, rfl, rfl⟩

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
