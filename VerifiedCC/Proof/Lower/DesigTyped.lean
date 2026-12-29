/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.DesigRoot

/-!
# The typing facts of a root path, from the typing invariant

`VolAccAt`'s proof takes the typing facts of the path from a named
lvalue to its root variable (`ChainL`, `ChainP`: a `toBool` conversion
on it is not of a pointer type; c-2a-ii settled items 12, 20) from the
typing invariant at the redex (`SrcTAt`, `TRAt`): `chainL_of_srcT`,
`chainP_of_srcT`. Each operand of a typed node is typed
(`srcT_kids`, `srcT_seqRest`), and a typed `toBool` conversion is of
`_Bool` (`srcT_toBool`). Likewise the typing facts of a copy's pointer
operand's path (`PtrAt`, settled item 29: `ptrAt_of_srcT`), and the
layout `RedUB.volAgg` asks of a structure assignment
(`srcT_assign_laidOut`, from `aggAssignOk`'s `Slice.copyOk`).

The type lemmas (`isPtrTy_of_slice`, `isPtr`, `qIsBool`, a comma's
type) hold at either value of `Typed`'s `vol` flag (#1190); `SrcTAt`
itself is at `vol := false`, as the typing invariant has it.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.Progress
variable {bf : Bool}

/-- Whether a slice type is a pointer's. -/
def tyIsPtr : Slice.Ty → Bool
  | .ptr _ => true
  | _ => false

theorem sliceV_pointer {es : Array EnumInfo} {q : QualType} {σ : Slice.Ty} (h : Slice.CType.sliceV? es (.pointer q) = some σ) : tyIsPtr σ = true := by
  rcases q with ⟨t, qs, w⟩
  cases t
  case function f =>
    obtain ⟨r, ps, v, p⟩ := f
    simp only [Slice.CType.sliceV?] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  all_goals simp only [Slice.CType.sliceV?] at h <;>
    first
    | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)
    | (split at h <;> cases h; rfl)

theorem isPtrTy_of_cslice {es : Array EnumInfo} {vo : Bool} {qs w} {t : CType} {σ : Slice.Ty}
    (h : (match vo with | false => Slice.CType.slice? es t | true => Slice.CType.sliceV? es t) = some σ) :
    isPtrTy (.mk t qs w) = tyIsPtr σ := by
  cases t
  case pointer q =>
    cases vo
    · rcases ptr_slice h with ⟨_, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, _, _, _, _, -, rfl⟩ <;> rfl
    · exact (sliceV_pointer h).symm
  case int k => cases vo <;> simp only [Slice.CType.slice?, Slice.CType.sliceV?] at h <;> split at h <;> cases h <;> rfl
  case enum e =>
    cases vo <;> simp only [Slice.CType.slice?, Slice.CType.sliceV?] at h <;>
      (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)
  all_goals cases vo <;> simp [Slice.CType.slice?, Slice.CType.sliceV?] at h

theorem isPtrTy_of_slice {es : Array EnumInfo} {vo : Bool} {q : QualType} {σ : Slice.Ty}
    (h : (match vo with | false => Slice.QualType.slice? es q | true => Slice.QualType.sliceV? es q) = some σ) :
    isPtrTy q = tyIsPtr σ := by
  rcases q with ⟨t, qs, w⟩
  cases vo <;> simp only [Slice.QualType.slice?, Slice.QualType.sliceV?] at h <;> split at h <;>
    first | cases h | exact isPtrTy_of_cslice (vo := false) h | exact isPtrTy_of_cslice (vo := true) h

theorem isPtrTy_of_isPtr {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isPtr es e vo = true) : isPtrTy e.ty = true := by
  simp only [Typed.isPtr, Typed.tyOf] at h
  split at h
  · cases h
  · next τ hτ => rw [isPtrTy_of_slice hτ]; rfl
  · cases h

theorem isPtrTy_of_isFnPtrE {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isFnPtrE es e vo = true) : isPtrTy e.ty = true := by
  simp only [Typed.isFnPtrE, Typed.tyOf, Option.any_eq_true] at h
  obtain ⟨σ, hσ, hf⟩ := h
  rw [isPtrTy_of_slice (vo := vo) hσ]
  cases σ <;> simp_all [Slice.Ty.isFnPtr, tyIsPtr]

theorem isPtrTy_of_flt {q : QualType} {k} (h : Slice.QualType.flt? q = some k) : isPtrTy q = false := by
  rcases q with ⟨t, qs, w⟩; cases t <;> first | rfl | simp [Slice.QualType.flt?] at h

theorem isPtrTy_of_void {q : QualType} (h : Slice.isVoidTy q = true) : isPtrTy q = false := by
  rcases q with ⟨t, qs, w⟩; cases t <;> first | rfl | simp [Slice.isVoidTy] at h


theorem isPtrTy_comma {es : Array EnumInfo} {vo : Bool} {b : Ast.Expr} {ty : QualType}
    (h : Slice.isVoidTy ty = true ∧ Slice.isVoidTy b.ty = true ∨
      ((match vo with | false => Slice.QualType.slice? es ty | true => Slice.QualType.sliceV? es ty)).isSome = true ∧
        Typed.tyOf es b vo = (match vo with | false => Slice.QualType.slice? es ty | true => Slice.QualType.sliceV? es ty)) :
    isPtrTy b.ty = isPtrTy ty := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [isPtrTy_of_void h1, isPtrTy_of_void h2]
  · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h1
    rw [hσ] at h2
    rw [isPtrTy_of_slice hσ, isPtrTy_of_slice (q := b.ty) (vo := vo) (by cases vo <;> exact h2)]

theorem isPtrTy_commaF {b : Ast.Expr} {ty : QualType} (h1 : (Slice.QualType.flt? ty).isSome = true)
    (h2 : Typed.fltOf b = Slice.QualType.flt? ty) : isPtrTy b.ty = isPtrTy ty := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
  rw [hk] at h2
  rw [isPtrTy_of_flt hk, isPtrTy_of_flt (q := b.ty) h2]

/-- `_Bool` is no pointer type (at either `vol` flag). -/
theorem qIsBool_not_ptr {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsBool es q vo = true) : isPtrTy q = false := by
  simp only [Typed.qIsBool, beq_iff_eq] at h
  exact (isPtrTy_of_slice h).trans rfl

/-- A typed `toBool` conversion is of `_Bool`, so of no pointer type. -/
theorem srcT_toBool {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {e cst fe rp ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.conv .toBool e cst fe rp) ty c l) bf) : isPtrTy ty = false := by
  rcases h.nbf rfl with h | h | h | h
  · apply qIsBool_not_ptr
    cases fl
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h; exact h.2
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h; exact h.2
      · simp only [Typed.node', Bool.and_eq_true] at h; exact h.2
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he

theorem srcT_kid {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {n ty c l e} (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk n ty c l) bf)
    (hk : C.kidsOf n = some [e]) : SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf :=
  srcT_kids h hk e (List.mem_singleton_self _)

mutual
/-- **`ChainL` of a typed lvalue.** -/
theorem chainL_of_srcT {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} : ∀ (e : Ast.Expr), SrcTAt Y ⟨fl, vo, false, am, mem⟩ e bf → ChainL e
  | ⟨n, _, _, _⟩, h => by
    cases n
    case member e _ _ => simp only [ChainL]; exact chainL_of_srcT e (srcT_kid h rfl)
    case deref p _ => simp only [ChainL]; exact chainP_of_srcT p (srcT_kid h rfl)
    all_goals simp [ChainL]

/-- **`ChainP` of a typed pointer expression.** -/
theorem chainP_of_srcT {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} : ∀ (p : Ast.Expr), SrcTAt Y ⟨fl, vo, false, am, mem⟩ p bf → ChainP p
  | ⟨n, ty, _, _⟩, h => by
    cases n
    case conv k a _ _ _ =>
      cases k
      case arrayDecay => simp only [ChainP]; exact chainL_of_srcT a (srcT_kid h rfl)
      all_goals
        simp only [ChainP]
        exact ⟨fun hk => by cases hk <;> exact srcT_toBool h, chainP_of_srcT a (srcT_kid h rfl)⟩
    case ptrAdd p i _ _ => simp only [ChainP]; exact chainP_of_srcT p (srcT_kids h rfl p (by simp))
    case addrOf e =>
      rcases e with ⟨en, ety, ec, el⟩
      cases en
      case deref p _ => simp only [ChainP]; exact chainP_of_srcT p (srcT_kid (srcT_kid h rfl) rfl)
      all_goals simp only [ChainP]; exact chainL_of_srcT _ (srcT_kid h rfl)
    case comma _ b => simp only [ChainP]; exact chainP_of_srcT b (srcT_seqRest h b (by simp [seqRest]))
    case vlaBoundExpr => exact absurd h not_srcT_vlaBound
    all_goals simp [ChainP]
end

/-- **`PtrAt` of a typed pointer expression.** -/
theorem ptrAt_of_srcT {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} : ∀ (p : Ast.Expr), SrcTAt Y ⟨fl, vo, false, am, mem⟩ p bf → PtrAt p
  | ⟨n, ty, _, _⟩, h => by
    cases n
    case conv k a _ _ _ => simp only [PtrAt]; exact ptrAt_of_srcT a (srcT_kid h rfl)
    case ptrAdd p i _ _ =>
      simp only [PtrAt]
      refine ⟨?_, ptrAt_of_srcT p (srcT_kids h rfl p (by simp))⟩
      rcases h.nbf rfl with h | h | h | h
      · cases fl <;> simp [Typed.expr, Typed.node', Typed.fltNode] at h <;> exact isPtrTy_of_isPtr h.1.1.1.2
      · simp [Typed.lvalue] at h
      · simp [Typed.callee] at h
      · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he
    case addrOf e =>
      rcases e with ⟨en, ety, ec, el⟩
      cases en
      case deref p _ =>
        simp only [PtrAt]
        refine ⟨?_, ptrAt_of_srcT p (srcT_kid (srcT_kid h rfl) rfl)⟩
        rcases h.nbf rfl with h | h | h | h
        · cases fl <;> simp [Typed.expr, Typed.node', Typed.fltNode, Typed.lvalue] at h <;>
            exact h.1.1.2.elim isPtrTy_of_isPtr isPtrTy_of_isFnPtrE
        · simp [Typed.lvalue] at h
        · simp [Typed.callee] at h
        · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he
      all_goals simp [PtrAt]
    case comma a b =>
      simp only [PtrAt]
      refine ⟨?_, ptrAt_of_srcT b (srcT_seqRest h b (by simp [seqRest]))⟩
      rcases h.nbf rfl with h | h | h | h
      · cases fl
        · simp [Typed.expr, Typed.node'] at h; exact isPtrTy_comma (vo := vo) h.2
        · simp only [Typed.expr, Typed.fltNode] at h
          by_cases hf : (Slice.QualType.flt? ty).isSome = true <;> simp only [hf, ite_true] at h
          · simp [Typed.nodeF] at h; exact isPtrTy_commaF hf ((optFk_beq _ _).1 h.2)
          · simp [Typed.node'] at h; exact isPtrTy_comma (vo := vo) h.2
      · simp [Typed.lvalue] at h
      · simp [Typed.callee] at h
      · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he
    case vlaBoundExpr => exact absurd h not_srcT_vlaBound
    all_goals simp [PtrAt]


/-- A structure or union has no slice type. -/
theorem fltOf_composite {e : Ast.Expr} {k : Nat} (h : e.ty.ty = .composite k) : Typed.fltOf e = none := by
  rcases e with ⟨n, ⟨t, qs, w⟩, c, l⟩
  obtain rfl : t = _ := h
  rfl

theorem tyOf_composite {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} {k : Nat} (h : e.ty.ty = .composite k) : Typed.tyOf es e vo = none := by
  rcases e with ⟨n, ⟨t, qs, w⟩, c, l⟩
  obtain rfl : t = _ := h
  cases vo <;> simp only [Typed.tyOf, Ast.Expr.ty, Slice.QualType.slice?, Slice.QualType.sliceV?, Slice.CType.slice?,
    Slice.CType.sliceV?] <;> split <;> rfl

/-- **A typed structure assignment's type is laid out** (`aggAssignOk`,
`Slice.copyOk`, `copyTyOk_laidOut`), as `RedUB.volAgg` asks. -/
theorem srcT_assign_laidOut {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {l q : Ast.Expr} {ty c lc} {k : Nat}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.assign l q) ty c lc) bf) (hk : l.ty.ty = .composite k) :
    LaidOut Target.x86_64_linux Y.P.composites Y.P.enums l.ty.ty := by
  have hagg : Typed.aggAssignOk Y l q ty fl false vo am bf = true := by
    rcases h.nbf rfl with h | h | h | h
    · have hs := tyOf_composite (es := Y.P.enums) (vo := vo) hk
      have hf := fltOf_composite hk
      cases bf <;> cases fl <;> simp [Typed.expr, Typed.node', Typed.fltNode, Typed.isFlt, Typed.isScalar, hs, hf,
        bfLvalue_comp hk] at h <;> exact h.2
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he
  unfold Typed.aggAssignOk at hagg
  split at hagg
  · rw [hk] at hagg; simp only [Bool.and_eq_true] at hagg
    rw [hk]
    exact copyTyOk_laidOut _ _ (by simp only [Slice.copyOk, Bool.and_eq_true] at hagg; exact hagg.2.2)
  · cases hagg

end VerifiedCC.Proof.Lower
