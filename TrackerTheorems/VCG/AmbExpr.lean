/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbStmt

/-!
# The expression steps of the fragment, real against view

Evaluation positions of an expression of the fragment hold redexes of
the fragment, and plugging one back gives one (`Plug.frag`,
`PlugRet.frag`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

theorem rfragList_eq : ∀ ks : List RExpr, rfragList ks = ks.all rfragOK
  | [] => rfl
  | k :: ks => by simp [rfragList, rfragList_eq ks]

theorem rfragList_get {ks : List RExpr} {i : Nat} {k : RExpr} (hi : ks[i]? = some k) (h : rfragList ks = true) :
    rfragOK k = true := by
  rw [rfragList_eq, List.all_eq_true] at h
  exact h k (List.mem_of_getElem? hi)

theorem rfragList_set {ks : List RExpr} {i : Nat} {k : RExpr} (h : rfragList ks = true) (hk : rfragOK k = true) :
    rfragList (ks.set i k) = true := by
  rw [rfragList_eq, List.all_eq_true] at h ⊢
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hk

theorem Plug.frag {e r r' e' : RExpr} (hp : Plug e r r' e') (hf : rfragOK e = true) :
    rfragOK r = true ∧ (rfragOK r' = true → rfragOK e' = true) := by
  induction hp with
  | here => exact ⟨hf, id⟩
  | kid hi _ ih =>
    simp only [rfragOK, Bool.and_eq_true] at hf
    obtain ⟨h₁, h₂⟩ := ih (rfragList_get hi hf.2)
    exact ⟨h₁, fun h => by simp only [rfragOK, Bool.and_eq_true]; exact ⟨hf.1, rfragList_set hf.2 (h₂ h)⟩⟩
  | seqd _ ih =>
    simp only [rfragOK, Bool.and_eq_true] at hf
    obtain ⟨h₁, h₂⟩ := ih hf.2
    exact ⟨h₁, fun h => by simp only [rfragOK, Bool.and_eq_true]; exact ⟨hf.1, h₂ h⟩⟩
  | pend _ ih =>
    simp only [rfragOK] at hf
    obtain ⟨h₁, h₂⟩ := ih hf
    exact ⟨h₁, fun h => by simp only [rfragOK]; exact h₂ h⟩

theorem PlugRet.frag {e r r' e' : RExpr} (hp : PlugRet e r r' e') (hf : rfragOK e = true) :
    rfragOK r = true ∧ (rfragOK r' = true → rfragOK e' = true) := by
  induction hp with
  | here => exact ⟨hf, id⟩
  | kid hi _ ih =>
    simp only [rfragOK, Bool.and_eq_true] at hf
    obtain ⟨h₁, h₂⟩ := ih (rfragList_get hi hf.2)
    exact ⟨h₁, fun h => by simp only [rfragOK, Bool.and_eq_true]; exact ⟨hf.1, rfragList_set hf.2 (h₂ h)⟩⟩
  | seqd _ ih =>
    simp only [rfragOK, Bool.and_eq_true] at hf
    obtain ⟨h₁, h₂⟩ := ih hf.2
    exact ⟨h₁, fun h => by simp only [rfragOK, Bool.and_eq_true]; exact ⟨hf.1, h₂ h⟩⟩
  | pend _ ih =>
    simp only [rfragOK] at hf
    obtain ⟨h₁, h₂⟩ := ih hf
    exact ⟨h₁, fun h => by simp only [rfragOK]; exact h₂ h⟩

/-- A redex of the fragment at a node is at a node of the fragment. -/
theorem nodeOK'_of_op {n : ExprNode} {ty : QualType} {ks : List RExpr} (h : rfragOK (.op n ty ks) = true) :
    NodeOK' n = true := by
  simp only [rfragOK, Bool.and_eq_true] at h; exact h.1

end VerifiedCC.Logic.VCG
