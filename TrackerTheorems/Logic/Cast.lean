/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Shape

/-!
# Casts between integer types

The node of a cast `(T)e` between integer types, whose operand may
contain calls: once the operand is an integer, the node converts it
(`red_cast_op`, `inert_cast_op`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

variable {X : Ctx} {m m' : Mem} {e : Ast.Expr} {fe : Bool} {ty : QualType} {x : RExpr}

theorem red_cast_src {cat : ValueCat} {loc : SrcPos} (h : Red X (.src (.mk (.conv .cast e true fe []) ty cat loc)) m x m') :
    x = .op (.conv .cast e true fe []) ty [.src e] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

/-- The steps of the cast's node, its operand not pending: the
conversion of its value. -/
theorem red_cast_op {k : RExpr} {k₁ k₂ : IntKind} (hk : ∀ st r, k ≠ .pend st r) (he : e.ty.ty = .int k₁)
    (ht : ty.ty = .int k₂) (h : Red X (.op (.conv .cast e true fe []) ty [k]) m x m') :
    ∃ v fp, k = .val (.int v) fp ∧ x = .val (.int (convInt X.L.target k₂ v)) fp ∧ m' = m := by
  cases h with
  | conv hc =>
    cases hc with
    | int _ h₁ h₂ => rw [ht] at h₂; cases h₂; exact ⟨_, _, rfl, rfl, rfl⟩
    | _ => simp_all
  | convEnumFlt => simp_all [enumFltConvTys]
  | pendLift _ hi =>
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩
    simp at hlt; subst hlt
    exact (hk _ _ (by simpa using hget)).elim
  | _ => simp_all [storeLhs, Ast.Expr.ty]

/-- The cast's node, its operand an integer once it is a value. -/
theorem inert_cast_op {L : Linked} {a : Act} {k : RExpr} {k₁ k₂ : IntKind} (hk : ∀ st r, k ≠ .pend st r)
    (hv : ∀ v fp, k = .val v fp → ∃ x, v = .int x) (hl : ∀ p fp, k ≠ .loc p fp) (he : e.ty.ty = .int k₁)
    (ht : ty.ty = .int k₂) :
    Inert L a m (.op (.conv .cast e true fe []) ty [k]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ h; cases h; simp [AggNodeIn]
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.conv .cast e true fe []) ty [k]) →
        ∃ r' m', Red ⟨L, a⟩ (.op (.conv .cast e true fe []) ty [k]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
      obtain ⟨hd, -⟩ := hs
      cases k with
      | val v fp => obtain ⟨x, rfl⟩ := hv v fp rfl; exact ⟨_, _, .conv (.int (.inr (.inr (.inr (.inr rfl)))) he ht)⟩
      | loc p fp => exact (hl p fp rfl).elim
      | _ => simp [RExpr.done] at hd
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | enumFlt _ h => simp [enumFltConvTys, he, ht] at h
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice hs := by
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨hd, -⟩ := hs
    cases k with
    | val v fp => obtain ⟨x, rfl⟩ := hv v fp rfl; exact ⟨_, _, .conv (.int (.inr (.inr (.inr (.inr rfl)))) he ht)⟩
    | loc p fp => exact (hl p fp rfl).elim
    | _ => simp [RExpr.done] at hd

end VerifiedCC.Logic
