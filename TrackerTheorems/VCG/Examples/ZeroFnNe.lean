/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroFnTruth
import TrackerTheorems.NautyCanonIO.Program

/-!
# `if (dispatch.cleanup != NULL)` over zero bytes (nauty.c:530)

nauty's `OPTCALL(dispatch.cleanup)` at nauty.c:530 is
`if (dispatch.cleanup != NULL) …`. The frontend gives its condition as
`.cmp .ne .pointer` of two operands:
* the read of member 10 of composite 41 of the static `dispatch`;
* `NULL`, that is `(void *)0` converted to the member's type. That is two
  `nullToPointer` conversions, the inner one, the explicit cast, with
  `fromCast` set.

What this file checks:
* `stmt530_eq`: the statement in the frontend's tree of nauty.c
  (`TrackerTheorems.NautyCanonIO.nauty`, function 355, `nauty`; its
  body's statement 87) is `.ite (cleanupCmp .ne ..) t .null`, compared in
  full. Only the source positions, the types and the `then` branch (the
  call) are left free. It also checks that the comparison is at line 530
  (:342 has the same `if`), and that the pinned types meet the examples'
  type premises: the member a function pointer (`.fnPtr` at x86-64), both
  conversions' types pointer types.
* The two examples apply `reach_vcg_iteZero` (VCG/ZeroPtr.lean) to
  `cleanupCmp`, so to that statement at its own positions and types:
  `!=` takes the `else` branch, and the `==` variant, the same expression
  with the operator changed, takes the `then` branch.

The member's bytes are those `dispatch = *(options->dispatch);`
(nauty.c:272) copied from naugraph.c's `dispatch_graph` (canonio's
`DEFAULTOPTIONS_GRAPH` selects it), whose `cleanup` is
`NULL`: eight integer zero bytes, the all-zero representation the model
gives a null pointer initialiser. The examples take that fact in the form
nauty states it:
* the member holds an 8-byte cell whose `cellValAt` is the unsigned
  integer 0 (`CellsAt _ _ _ 8 false [0]`), brought to `ZeroCell` by
  `zeroCell_of_cellsAt`;
* `Good` comes from the member's location (`good_of_locVal`);
* the continuation is nauty's seam form: every frame over `addCons m₀ cs`,
  with the bound on the protected blocks.

The other form of a null member, a stored null pointer
(`PtrAt _ _ _ (.addr 0)`), is `condVal`'s: `cv_ptrNe` for `!=` and
`cv_ptrEq` for `==` (VCG/PtrEq.lean).
-/

namespace VerifiedCC.Logic.VCG.Examples.ZeroFnNeEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `dispatch.cleanup`: member 10 of composite 41 of the static `dispatch`
(of type `sT`), of type `t`. -/
abbrev cleanupLv (sT t : QualType) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.member (.mk (.var (.global "dispatch" none)) sT .lvalue l₁) 41 10) t .lvalue l₂

/-- `NULL` converted to `t`: `0` (of type `it`) converted explicitly to
`vt` (`fromCast`), then implicitly to `t`. At the pinned site `vt` is
`void *`, so the inner expression is `(void *)0`, a null pointer
constant. -/
abbrev nullTo (t vt it : QualType) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) it .rvalue l₁) true false [])
    vt .rvalue l₂) false false []) t .rvalue l₃

/-- `dispatch.cleanup != NULL` (`o = .ne`) or `dispatch.cleanup == NULL`
(`o = .eq`), of type `ty`. -/
abbrev cleanupCmp (o : CmpOp) (sT t vt it ty : QualType) (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) : Ast.Expr :=
  .mk (.cmp o .pointer (.mk (.conv .lvalue (cleanupLv sT t l₁ l₂) false false []) t .rvalue l₃)
    (nullTo t vt it l₄ l₅ l₆) false) ty .rvalue l₇

/-- `nauty`'s statement 87 in the frontend's tree of nauty.c (module
documentation). -/
def stmt530 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[355]? with
  | some d => if d.symbol = "nauty" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => ss[87]?
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:530 is `.ite (cleanupCmp .ne ..) t .null`**,
the comparison at line 530 (not :342's identical one), its member a
function pointer (`accessOf` gives `.fnPtr` at x86-64) and both of
`NULL`'s conversions to pointer types: the examples' type premises hold
of the pinned types. -/
theorem stmt530_eq : ∃ (sT t vt it ty : QualType) (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) (s : Stmt),
    stmt530 = some (.ite (cleanupCmp .ne sT t vt it ty l₁ l₂ l₃ l₄ l₅ l₆ l₇) s .null) ∧ l₇.line = 530 ∧
    ptrTy t = true ∧ (∀ en, accessOf Target.x86_64_linux en t = some (.fnPtr, 8)) ∧
    ptrDst t.ty = true ∧ ptrDst vt.ty = true :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {s₁ s₂ : Stmt}
  {sT t vt it ty : QualType} {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos} {b off : Nat} {ps : PtrSub}

/-- `NULL`'s value is the null pointer. -/
theorem null_to (hdt : ptrDst t.ty = true) (hdv : ptrDst vt.ty = true) {X : Ctx} {m : Mem} :
    ptrVal X m (nullTo t vt it l₄ l₅ l₆) = some (.addr 0) :=
  pv_nullPtr hdt (pv_null hdv rfl)

/-- **`if (dispatch.cleanup != NULL) s₁ else s₂`**, the member holding
eight integer zero bytes: the `else` branch, through nauty's seam
continuation. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hty : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.fnPtr, 8))
    (hdt : ptrDst t.ty = true) (hdv : ptrDst vt.ty = true)
    (hvf : volFree ⟨L, A⟩ (cleanupLv sT t l₁ l₂) = true)
    (hloc : locVal ⟨L, A⟩ M (cleanupLv sT t l₁ l₂) = some (.blk b off ps)) (hz : CellsAt M b off 8 false [0])
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cleanupCmp .ne sT t vt it ty l₁ l₂ l₃ l₄ l₅ l₆ l₇) s₁ s₂) k A stk M, log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt s₂ k A stk M', log) → Reach (openLTS L E) I W Q (.stmt s₂ k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cleanupCmp .ne sT t vt it ty l₁ l₂ l₃ l₄ l₅ l₆ l₇) s₁ s₂) k A stk M, log) :=
  reach_vcg_iteZero (lv := cleanupLv sT t l₁ l₂) hIK hF hty hacc hvf (good_of_locVal hloc) hloc (zeroCell_of_cellsAt hz)
    (.inr rfl) (null_to hdt hdv) hK hI (fun _ _ _ _ hx => absurd (by decide) hx)
    (fun cs M' hF' hK' _ hI' => hf cs M' hF' hK' hI')

/-- **`if (dispatch.cleanup == NULL) s₁ else s₂`**, the variant with the
operator changed: the `then` branch. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hty : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.fnPtr, 8))
    (hdt : ptrDst t.ty = true) (hdv : ptrDst vt.ty = true)
    (hvf : volFree ⟨L, A⟩ (cleanupLv sT t l₁ l₂) = true)
    (hloc : locVal ⟨L, A⟩ M (cleanupLv sT t l₁ l₂) = some (.blk b off ps)) (hz : CellsAt M b off 8 false [0])
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ite (cleanupCmp .eq sT t vt it ty l₁ l₂ l₃ l₄ l₅ l₆ l₇) s₁ s₂) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.stmt s₁ k A stk M', log) → Reach (openLTS L E) I W Q (.stmt s₁ k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cleanupCmp .eq sT t vt it ty l₁ l₂ l₃ l₄ l₅ l₆ l₇) s₁ s₂) k A stk M, log) :=
  reach_vcg_iteZero (lv := cleanupLv sT t l₁ l₂) hIK hF hty hacc hvf (good_of_locVal hloc) hloc (zeroCell_of_cellsAt hz)
    (.inl rfl) (null_to hdt hdv) hK hI (fun cs M' hF' hK' _ hI' => ht cs M' hF' hK' hI')
    (fun _ _ _ _ hx => absurd hx (by decide))

end

end VerifiedCC.Logic.VCG.Examples.ZeroFnNeEx
