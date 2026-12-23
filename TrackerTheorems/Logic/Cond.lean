/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Shape

/-!
# The conditional operator

The redexes of `c ? t : e` as it is evaluated (C17 6.5.15p4): the
condition, then the branch it picks, sequenced after it, then the
branch's value. The branch may contain calls.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

variable {X : Ctx} {m m' : Mem} {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x : RExpr}

theorem red_cond_src (h : Red X (.src (.mk (.cond c t e) ty cat loc)) m x m') :
    x = .op (.cond c t e) ty [.src c] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_cond_op {k : RExpr} (hk : ∀ st r, k ≠ .pend st r)
    (h : Red X (.op (.cond c t e) ty [k]) m x m') :
    ∃ v fp b, k = .val v fp ∧ truth m v = some b ∧ x = .seqd (.cond c t e) ty fp.settle (.src (if b then t else e)) ∧
      m' = m := by
  cases h with
  | condL hb => exact ⟨_, _, _, rfl, hb, rfl, rfl⟩
  | defer => simp_all [storeLhs]
  | pendLift _ hi =>
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩
    simp at hlt; subst hlt
    exact (hk _ _ (by simpa using hget)).elim

theorem red_cond_seqd {fp : Footprint} {k : RExpr} (hk : ∀ st r, k ≠ .pend st r)
    (h : Red X (.seqd (.cond c t e) ty fp k) m x m') :
    ∃ v fp' g, k = .val v fp' ∧ TmpFp (X.L.comps X.act.unit) ty.ty g ∧ x = .val v (fp ++ fp' ++ g) ∧ m' = m := by
  cases h with
  | logR hn => simp at hn
  | valR _ hg => exact ⟨_, _, _, rfl, hg, rfl, rfl⟩
  | pendLiftSeqd => exact (hk _ _ rfl).elim

/-- The condition's node, its operand an integer once it is a value. -/
theorem inert_cond_op {L : Linked} {a : Act} {k : RExpr} (hk : ∀ st r, k ≠ .pend st r)
    (hv : ∀ v fp, k = .val v fp → ∃ x, v = .int x) (hl : ∀ p fp, k ≠ .loc p fp) :
    Inert L a m (.op (.cond c t e) ty [k]) where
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
    have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.cond c t e) ty [k]) → ∃ r' m', Red ⟨L, a⟩ (.op (.cond c t e) ty [k]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
      obtain ⟨hd, -⟩ := hs
      cases k with
      | val v fp => obtain ⟨x, rfl⟩ := hv v fp rfl; exact ⟨_, _, .condL (b := x != 0) rfl⟩
      | loc p fp => exact (hl p fp rfl).elim
      | _ => simp [RExpr.done] at hd
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice hs := by
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨hd, -⟩ := hs
    cases k with
    | val v fp => obtain ⟨x, rfl⟩ := hv v fp rfl; exact ⟨_, _, .condL (b := x != 0) rfl⟩
    | loc p fp => exact (hl p fp rfl).elim
    | _ => simp [RExpr.done] at hd

/-- The node of the picked branch: once the branch is a value, its value
is the result. -/
theorem inert_cond_seqd {L : Linked} {a : Act} {fp : Footprint} {k : RExpr} (hk : ∀ st r, k ≠ .pend st r)
    (hl : ∀ p fp, k ≠ .loc p fp) : Inert L a m (.seqd (.cond c t e) ty fp k) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ h; cases h
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.seqd (.cond c t e) ty fp k) →
        ∃ r' m', Red ⟨L, a⟩ (.seqd (.cond c t e) ty fp k) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice] at hs
      cases k with
      | val v fp' =>
        by_cases ha : ArrIn (L.comps a.unit) ty.ty
        · exact ⟨_, _, .valR (.inl ⟨c, t, e, rfl⟩) (.inl ⟨ha, rfl⟩)⟩
        · exact ⟨_, _, .valR (.inl ⟨c, t, e, rfl⟩) (.inr ⟨ha, rfl⟩)⟩
      | loc p fp => exact (hl p fp rfl).elim
      | _ => simp [RExpr.done] at hs
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice hs := by
    simp only [RedInSlice] at hs
    cases k with
    | val v fp' =>
      by_cases ha : ArrIn (L.comps a.unit) ty.ty
      · exact ⟨_, _, .valR (.inl ⟨c, t, e, rfl⟩) (.inl ⟨ha, rfl⟩)⟩
      · exact ⟨_, _, .valR (.inl ⟨c, t, e, rfl⟩) (.inr ⟨ha, rfl⟩)⟩
    | loc p fp => exact (hl p fp rfl).elim
    | _ => simp [RExpr.done] at hs

end VerifiedCC.Logic
