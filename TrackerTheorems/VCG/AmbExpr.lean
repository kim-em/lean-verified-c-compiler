/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbStmt
import TrackerTheorems.VCG.AmbConv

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

mutual
/-- Related expressions are of the fragment alike. -/
theorem ERel.frag {K : List Nat} {M : Mem} : ∀ {e ev : RExpr}, ERel K M e ev → rfragOK ev = rfragOK e
  | _, _, .src _ => rfl
  | _, _, .val _ _ => rfl
  | _, _, .loc _ _ => rfl
  | _, _, .held _ _ => rfl
  | _, _, .hole _ => rfl
  | _, _, .op _ _ hs => by simp only [rfragOK, ERels.frag hs]
  | _, _, .seqd _ _ _ h => by simp only [rfragOK, ERel.frag h]
  | _, _, .pend _ h => by simp only [rfragOK, ERel.frag h]

theorem ERels.frag {K : List Nat} {M : Mem} : ∀ {es esv : List RExpr}, ERels K M es esv → rfragList esv = rfragList es
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [rfragList, ERel.frag h, ERels.frag hs]
end

section
variable {K : List Nat} {M V : Mem}

theorem VRel.encode_rev {c : Chunk} {v vv : Val} {bsv : List AByte} (hv : VRel K M v vv) (he : Mem.encode c vv = some bsv) :
    ∃ bs, Mem.encode c v = some bs := by
  rcases hv with ⟨rfl, -⟩ | ⟨p, pv, rfl, rfl, -⟩
  · exact ⟨_, he⟩
  · cases c <;> simp_all [Mem.encode]

/-- **An initialisation of a block's bytes, made alike** in the view. -/
theorem MRel.initialise (hpl : PlIff K) (h : MRel K M V) {c : Chunk} {al b off b' off' : Nat} {v vv : Val} {M' : Mem}
    (hv : VRel K M v vv) (hi : M.Initialise c al (.blk b off .whole) v b' off' M') :
    ∃ V', V.Initialise c al (.blk b off .whole) vv b' off' V' ∧ MRel K M' V' := by
  cases hi with
  | mk hr hb he =>
    obtain ⟨bsv, hev, hs⟩ := hv.encode he
    obtain ⟨cs, hvb, hc, hw⟩ := h.blocks_some hb
    exact ⟨_, .mk (h.resolve_blk (hpl _ _ h) hr) hvb hev, h.update_blk hb rfl rfl rfl rfl rfl (BlkRel.setBytes hc hw hs)⟩

/-- The view's initialisation made: the real one is. -/
theorem MRel.initialise' (hpl : PlIff K) (h : MRel K M V) {c : Chunk} {al b off b' off' : Nat} {v vv : Val} {V' : Mem}
    (hv : VRel K M v vv) (hi : V.Initialise c al (.blk b off .whole) vv b' off' V') :
    ∃ M', M.Initialise c al (.blk b off .whole) v b' off' M' := by
  cases hi with
  | mk hr hb he =>
    obtain ⟨bs, he'⟩ := hv.encode_rev he
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨_, .mk (h.resolve_blk' (hpl _ _ h) hr) hb' he'⟩

theorem truth_rv (h : MRel K M V) {v vv : Val} (hv : RVRel K M v vv) : truth V vv = truth M v := by
  rcases hv with hv | ⟨bs, bsv, rfl, rfl, -⟩
  · exact truth_eq h hv
  · rfl

theorem erel_val_rv {v vv : Val} {fp fp' : Footprint} (h : ERel K M (.val v fp) (.val vv fp')) : RVRel K M v vv :=
  (erel_val h).2

theorem RVRel.void {v vv : Val} (h : RVRel K M v vv) : vv = .void ↔ v = .void := by
  rcases h with (⟨rfl, -⟩ | ⟨p, pv, rfl, rfl, -⟩) | ⟨bs, bsv, rfl, rfl, -⟩ <;> simp

theorem RVRel.vrel {v vv : Val} (h : RVRel K M v vv) {c : Chunk} {bs : List AByte} (he : Mem.encode c v = some bs) :
    VRel K M v vv := by
  rcases h with h | ⟨bs, bsv, rfl, rfl, -⟩
  · exact h
  · cases c <;> simp [Mem.encode] at he

theorem RVRel.vrel' {v vv : Val} (h : RVRel K M v vv) {c : Chunk} {bs : List AByte} (he : Mem.encode c vv = some bs) :
    VRel K M v vv := by
  rcases h with h | ⟨bs, bsv, rfl, rfl, -⟩
  · exact h
  · cases c <;> simp [Mem.encode] at he

end

end VerifiedCC.Logic.VCG
