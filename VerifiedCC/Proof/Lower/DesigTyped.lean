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
`_Bool` (`srcT_toBool`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.Progress

/-- `_Bool` is no pointer type. -/
theorem qIsBool_not_ptr {q : QualType} (h : Typed.qIsBool q = true) : isPtrTy q = false := by
  rcases q with ⟨t, qs, w⟩
  cases t with
  | pointer p =>
    simp only [Typed.qIsBool, Slice.QualType.slice?, beq_iff_eq] at h
    split at h
    · rcases ptr_slice h with ⟨_, _, _, -, h'⟩ | ⟨_, _, -, h'⟩ | ⟨_, -, h'⟩ | ⟨_, _, _, _, _, -, h'⟩ <;> cases h'
    · cases h
  | _ => rfl

/-- A typed `toBool` conversion is of `_Bool`, so of no pointer type. -/
theorem srcT_toBool {fl : Bool} {Y : Typed.Ctx} {e cst fe rp ty c l}
    (h : SrcTAt Y fl (.mk (.conv .toBool e cst fe rp) ty c l)) : isPtrTy ty = false := by
  rcases h with h | h | h | h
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

theorem srcT_kid {fl : Bool} {Y : Typed.Ctx} {n ty c l e} (h : SrcTAt Y fl (.mk n ty c l))
    (hk : C.kidsOf n = some [e]) : SrcTAt Y fl e :=
  srcT_kids h hk e (List.mem_singleton_self _)

mutual
/-- **`ChainL` of a typed lvalue.** -/
theorem chainL_of_srcT {fl : Bool} {Y : Typed.Ctx} : ∀ (e : Ast.Expr), SrcTAt Y fl e → ChainL e
  | ⟨n, _, _, _⟩, h => by
    cases n
    case member e _ _ => simp only [ChainL]; exact chainL_of_srcT e (srcT_kid h rfl)
    case deref p _ => simp only [ChainL]; exact chainP_of_srcT p (srcT_kid h rfl)
    all_goals simp [ChainL]

/-- **`ChainP` of a typed pointer expression.** -/
theorem chainP_of_srcT {fl : Bool} {Y : Typed.Ctx} : ∀ (p : Ast.Expr), SrcTAt Y fl p → ChainP p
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

end VerifiedCC.Proof.Lower
