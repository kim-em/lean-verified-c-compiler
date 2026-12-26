/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbConv

/-!
# The value, arithmetic, comparison and sequencing rules, real against view

`RedSim` and `RedProg` for the `Red` rules of values, integer arithmetic
and comparisons, pointer comparison, arithmetic and difference, value
conversions and the sequencing operators, and `RedUBSim` for the `RedUB`
rules that can fire on a redex of the fragment (`rfragOK`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Constants -/

section
variable {K : List Nat} {X : Ctx}

theorem RedSim.intConst {v ty cat loc m} :
    RedSim K X (.src (.mk (.intConst v) ty cat loc)) m (.val (.int v) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨_, _, .intConst, hM, erel_int v [], PKeep.refl _ _⟩

theorem RedProg.intConst {v ty cat loc m} : RedProg K X (.src (.mk (.intConst v) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .intConst⟩

theorem RedSim.sizeofType {t v e ty cat loc m} :
    RedSim K X (.src (.mk (.sizeofType t v e) ty cat loc)) m (.val (.int v) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨_, _, .sizeofType, hM, erel_int v [], PKeep.refl _ _⟩

theorem RedProg.sizeofType {t v e ty cat loc m} : RedProg K X (.src (.mk (.sizeofType t v e) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .sizeofType⟩

theorem RedSim.alignofType {t v e ty cat loc m} :
    RedSim K X (.src (.mk (.alignofType t v e) ty cat loc)) m (.val (.int v) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨_, _, .alignofType, hM, erel_int v [], PKeep.refl _ _⟩

theorem RedProg.alignofType {t v e ty cat loc m} : RedProg K X (.src (.mk (.alignofType t v e) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .alignofType⟩

/-! ### Integer arithmetic and comparison -/

theorem RedSim.unary {o k e ty a fp m s w r} (h₁ : arithIntOf k = some (s, w)) (h₂ : intUnary o s w a = some r) :
    RedSim K X (.op (.unary o k e) ty [.val (.int a) fp]) m (.val (.int r) fp) m := by
  intro V rv hM hE _ _ _
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  cases vrel_int (erel_val_vrel hv (by simp))
  exact ⟨_, _, .unary h₁ h₂, hM, erel_int r fp, PKeep.refl _ _⟩

theorem RedProg.unary {o k e ty a fp m s w r} (h₁ : arithIntOf k = some (s, w)) (h₂ : intUnary o s w a = some r) :
    RedProg K X (.op (.unary o k e) ty [.val (.int a) fp]) m := by
  intro M r' _ hE _
  obtain ⟨v, rfl, hv⟩ := erel_op1' hE
  cases vrel_int' (erel_val_vrel' hv (by simp))
  exact ⟨_, _, .unary h₁ h₂⟩

theorem RedSim.arith {o k a b fe ty x y f₁ f₂ m s w r} (h₁ : arithIntOf k = some (s, w)) (h₂ : NoConflict [f₁, f₂])
    (h₃ : intArith o s w x y = some r) :
    RedSim K X (.op (.arith o k a b fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m (.val (.int r) (f₁ ++ f₂)) m := by
  intro V rv hM hE _ _ _
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  cases vrel_int (erel_val_vrel hx (by simp)); cases vrel_int (erel_val_vrel hy (by simp))
  exact ⟨_, _, .arith h₁ h₂ h₃, hM, erel_int r _, PKeep.refl _ _⟩

theorem RedProg.arith {o k a b fe ty x y f₁ f₂ m s w r} (h₁ : arithIntOf k = some (s, w)) (h₂ : NoConflict [f₁, f₂])
    (h₃ : intArith o s w x y = some r) :
    RedProg K X (.op (.arith o k a b fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m := by
  intro M r' _ hE _
  obtain ⟨x', y', rfl, hx, hy⟩ := erel_op2' hE
  cases vrel_int' (erel_val_vrel' hx (by simp)); cases vrel_int' (erel_val_vrel' hy (by simp))
  exact ⟨_, _, .arith h₁ h₂ h₃⟩

theorem RedSim.cmpInt {o k a b fe ty x y f₁ f₂ m} (h₁ : cmpIsInt k) (h₂ : NoConflict [f₁, f₂]) :
    RedSim K X (.op (.cmp o k a b fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m
      (.val (.int (if cmpNum o x y then 1 else 0)) (f₁ ++ f₂)) m := by
  intro V rv hM hE _ _ _
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  cases vrel_int (erel_val_vrel hx (by simp)); cases vrel_int (erel_val_vrel hy (by simp))
  exact ⟨_, _, .cmpInt h₁ h₂, hM, erel_int _ _, PKeep.refl _ _⟩

theorem RedProg.cmpInt {o k a b fe ty x y f₁ f₂ m} (h₁ : cmpIsInt k) (h₂ : NoConflict [f₁, f₂]) :
    RedProg K X (.op (.cmp o k a b fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m := by
  intro M r' _ hE _
  obtain ⟨x', y', rfl, hx, hy⟩ := erel_op2' hE
  cases vrel_int' (erel_val_vrel' hx (by simp)); cases vrel_int' (erel_val_vrel' hy (by simp))
  exact ⟨_, _, .cmpInt h₁ h₂⟩

theorem RedSim.cmpNullptr {o a b fe ty x y f₁ f₂ m} (h₁ : o = .eq ∨ o = .ne) (h₂ : a.ty.ty = .nullptr)
    (h₃ : b.ty.ty = .nullptr) (h₄ : NullVal x) (h₅ : NullVal y) (h₆ : x = .int 0 ∨ y = .int 0)
    (h₇ : NoConflict [f₁, f₂]) :
    RedSim K X (.op (.cmp o .pointer a b fe) ty [.val x f₁, .val y f₂]) m
      (.val (.int (if o == .eq then 1 else 0)) (f₁ ++ f₂)) m := by
  intro V rv hM hE _ _ _
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  rw [vrel_null h₄ (erel_val_vrel hx (nullVal_not_agg h₄)), vrel_null h₅ (erel_val_vrel hy (nullVal_not_agg h₅))]
  exact ⟨_, _, .cmpNullptr h₁ h₂ h₃ h₄ h₅ h₆ h₇, hM, erel_int _ _, PKeep.refl _ _⟩

theorem RedProg.cmpNullptr {o a b fe ty x y f₁ f₂ m} (h₁ : o = .eq ∨ o = .ne) (h₂ : a.ty.ty = .nullptr)
    (h₃ : b.ty.ty = .nullptr) (h₄ : NullVal x) (h₅ : NullVal y) (h₆ : x = .int 0 ∨ y = .int 0)
    (h₇ : NoConflict [f₁, f₂]) :
    RedProg K X (.op (.cmp o .pointer a b fe) ty [.val x f₁, .val y f₂]) m := by
  intro M r' _ hE _
  obtain ⟨x', y', rfl, hx, hy⟩ := erel_op2' hE
  rw [vrel_null' h₄ (erel_val_vrel' hx (nullVal_not_agg h₄)), vrel_null' h₅ (erel_val_vrel' hy (nullVal_not_agg h₅))]
  exact ⟨_, _, .cmpNullptr h₁ h₂ h₃ h₄ h₅ h₆ h₇⟩

/-! ### Sequencing -/

theorem RedSim.commaL {a b ty k fp m} (h : k.done = some fp) :
    RedSim K X (.op (.comma a b) ty [k]) m (.seqd (.comma a b) ty fp.settle (.src b)) m := by
  intro V rv hM hE _ _ _
  cases hE with
  | op _ _ hs =>
    cases hs with
    | cons h₁ h₂ =>
      cases h₂
      exact ⟨_, _, .commaL (by rw [h₁.done, h]), hM, .seqd _ _ _ (.src b), PKeep.refl _ _⟩

theorem RedProg.commaL {a b ty k fp m} (h : k.done = some fp) : RedProg K X (.op (.comma a b) ty [k]) m := by
  intro M r _ hE _
  cases hE with
  | op _ _ hs =>
    cases hs with
    | cons h₁ h₂ =>
      cases h₂
      exact ⟨_, _, .commaL (by rw [← h₁.done, h])⟩

theorem RedSim.valR {n ty fp v fp' m g} (h₁ : (∃ c t e, n = .cond c t e) ∨ ∃ a b, n = .comma a b)
    (h₂ : TmpFp (X.L.comps X.act.unit) ty.ty g) :
    RedSim K X (.seqd n ty fp (.val v fp')) m (.val v (fp ++ fp' ++ g)) m := by
  intro V rv hM hE _ _ _
  obtain ⟨vv, rfl, hv⟩ := erel_seqd_val hE
  exact ⟨_, _, .valR h₁ h₂, hM, hv.val_fp _, PKeep.refl _ _⟩

theorem RedProg.valR {n ty fp v fp' m g} (h₁ : (∃ c t e, n = .cond c t e) ∨ ∃ a b, n = .comma a b)
    (h₂ : TmpFp (X.L.comps X.act.unit) ty.ty g) : RedProg K X (.seqd n ty fp (.val v fp')) m := by
  intro M r _ hE _
  obtain ⟨v', rfl, -⟩ := erel_seqd_val' hE
  exact ⟨_, _, .valR h₁ h₂⟩

theorem RedSim.convQualImplicit {e fe ty p fp m rp} (h : qualsOnly e.ty.ty ty.ty = true) :
    RedSim K X (.op (.conv .pointerToPointer e false fe rp) ty [.val (.ptr p) fp]) m (.val (.ptr p) fp) m := by
  intro V rv hM hE _ _ _
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hv (by simp))
  exact ⟨_, _, .convQualImplicit h, hM, .val _ (.inr ⟨_, _, rfl, rfl, hp⟩), PKeep.refl _ _⟩

theorem RedProg.convQualImplicit {e fe ty p fp m rp} (h : qualsOnly e.ty.ty ty.ty = true) :
    RedProg K X (.op (.conv .pointerToPointer e false fe rp) ty [.val (.ptr p) fp]) m := by
  intro M r _ hE _
  obtain ⟨v, rfl, hv⟩ := erel_op1' hE
  obtain ⟨p', rfl, -⟩ := vrel_ptr' (erel_val_vrel' hv (by simp))
  exact ⟨_, _, .convQualImplicit h⟩

end

/-! ### Truth values: `!`, `&&`, `||`, `?:` -/

section
variable {K : List Nat} {X : Ctx}

theorem RedSim.logNot {e ty v fp m t} (h : truth m v = some t) :
    RedSim K X (.op (.logNot e) ty [.val v fp]) m (.val (.int (if t then 0 else 1)) fp) m := by
  intro V rv hM hE _ _ hsl
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  have hv := erel_val_vrel hv (truth_not_agg h)
  have hex : ∃ t', truth V vv = some t' := by
    obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
    cases hst with
    | logNot ht => exact ⟨_, ht⟩
    | pendLift _ hk => exact absurd hk no_pend1
  exact ⟨_, _, .logNot (truth_sim hM hv h hex), hM, erel_int _ _, PKeep.refl _ _⟩

theorem RedProg.logNot {e ty v fp m t} (h : truth m v = some t) : RedProg K X (.op (.logNot e) ty [.val v fp]) m := by
  intro M r hM hE _
  obtain ⟨v', rfl, hv⟩ := erel_op1' hE
  exact ⟨_, _, .logNot (truth_prog hM (erel_val_vrel' hv (truth_not_agg h)) h)⟩

theorem RedSim.logAndL {a b ty v fp m t} (h : truth m v = some t) :
    RedSim K X (.op (.logAnd a b) ty [.val v fp]) m
      (if t then .seqd (.logAnd a b) ty fp.settle (.src b) else .val (.int 0) fp.settle) m := by
  intro V rv hM hE _ _ hsl
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  have hv := erel_val_vrel hv (truth_not_agg h)
  have hex : ∃ t', truth V vv = some t' := by
    obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
    cases hst with
    | logAndL ht => exact ⟨_, ht⟩
    | pendLift _ hk => exact absurd hk no_pend1
  refine ⟨_, _, .logAndL (truth_sim hM hv h hex), hM, ?_, PKeep.refl _ _⟩
  cases t
  · exact erel_int _ _
  · exact .seqd _ _ _ (.src b)

theorem RedProg.logAndL {a b ty v fp m t} (h : truth m v = some t) :
    RedProg K X (.op (.logAnd a b) ty [.val v fp]) m := by
  intro M r hM hE _
  obtain ⟨v', rfl, hv⟩ := erel_op1' hE
  exact ⟨_, _, .logAndL (truth_prog hM (erel_val_vrel' hv (truth_not_agg h)) h)⟩

theorem RedSim.logOrL {a b ty v fp m t} (h : truth m v = some t) :
    RedSim K X (.op (.logOr a b) ty [.val v fp]) m
      (if t then .val (.int 1) fp.settle else .seqd (.logOr a b) ty fp.settle (.src b)) m := by
  intro V rv hM hE _ _ hsl
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  have hv := erel_val_vrel hv (truth_not_agg h)
  have hex : ∃ t', truth V vv = some t' := by
    obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
    cases hst with
    | logOrL ht => exact ⟨_, ht⟩
    | pendLift _ hk => exact absurd hk no_pend1
  refine ⟨_, _, .logOrL (truth_sim hM hv h hex), hM, ?_, PKeep.refl _ _⟩
  cases t
  · exact .seqd _ _ _ (.src b)
  · exact erel_int _ _

theorem RedProg.logOrL {a b ty v fp m t} (h : truth m v = some t) :
    RedProg K X (.op (.logOr a b) ty [.val v fp]) m := by
  intro M r hM hE _
  obtain ⟨v', rfl, hv⟩ := erel_op1' hE
  exact ⟨_, _, .logOrL (truth_prog hM (erel_val_vrel' hv (truth_not_agg h)) h)⟩

theorem RedSim.condL {c t e ty v fp m b} (h : truth m v = some b) :
    RedSim K X (.op (.cond c t e) ty [.val v fp]) m (.seqd (.cond c t e) ty fp.settle (.src (if b then t else e))) m := by
  intro V rv hM hE _ _ hsl
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  have hv := erel_val_vrel hv (truth_not_agg h)
  have hex : ∃ t', truth V vv = some t' := by
    obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
    cases hst with
    | condL ht => exact ⟨_, ht⟩
    | pendLift _ hk => exact absurd hk no_pend1
  exact ⟨_, _, .condL (truth_sim hM hv h hex), hM, .seqd _ _ _ (.src _), PKeep.refl _ _⟩

theorem RedProg.condL {c t e ty v fp m b} (h : truth m v = some b) :
    RedProg K X (.op (.cond c t e) ty [.val v fp]) m := by
  intro M r hM hE _
  obtain ⟨v', rfl, hv⟩ := erel_op1' hE
  exact ⟨_, _, .condL (truth_prog hM (erel_val_vrel' hv (truth_not_agg h)) h)⟩

theorem RedSim.logR {n ty fp v fp' m t} (h₁ : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (h₂ : truth m v = some t) :
    RedSim K X (.seqd n ty fp (.val v fp')) m (.val (.int (if t then 1 else 0)) (fp ++ fp')) m := by
  intro V rv hM hE _ _ hsl
  obtain ⟨vv, rfl, hv⟩ := erel_seqd_val hE
  have hv := erel_val_vrel hv (truth_not_agg h₂)
  have hex : ∃ t', truth V vv = some t' := by
    obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, RExpr.done])
    rcases h₁ with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    all_goals
      cases hst with
      | logR _ ht => exact ⟨_, ht⟩
      | valR hn _ => simp at hn
  exact ⟨_, _, .logR h₁ (truth_sim hM hv h₂ hex), hM, erel_int _ _, PKeep.refl _ _⟩

theorem RedProg.logR {n ty fp v fp' m t} (h₁ : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (h₂ : truth m v = some t) : RedProg K X (.seqd n ty fp (.val v fp')) m := by
  intro M r hM hE _
  obtain ⟨v', rfl, hv⟩ := erel_seqd_val' hE
  exact ⟨_, _, .logR h₁ (truth_prog hM (erel_val_vrel' hv (truth_not_agg h₂)) h₂)⟩

end


section
variable {K : List Nat} {X : Ctx}

theorem RedSim.conv {k e cst fe ty v fp m m' v' rp}
    (h : Conv X.L.target (X.L.prog X.act.unit) m k e.ty.ty ty.ty v m' v') :
    RedSim K X (.op (.conv k e cst fe rp) ty [.val v fp]) m (.val v' fp) m' := by
  intro V rv hM hE hf _ _
  have hk := convOK_of_frag hf (conv_not_lvalue h)
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  rcases (erel_val hv).2 with hv | ⟨bs, bsv, rfl, rfl, -⟩
  · obtain ⟨rfl, vv', hc, hv'⟩ := hM.conv hk hv h
    exact ⟨_, _, .conv hc, hM, .val _ hv', PKeep.refl _ _⟩
  · obtain ⟨rfl, rfl, rfl⟩ := conv_agg h
    exact ⟨_, _, .conv .toVoid, hM, .val _ (.inl ⟨rfl, by nfv⟩), PKeep.refl _ _⟩

theorem RedProg.conv {k e cst fe ty v fp m m' v' rp}
    (h : Conv X.L.target (X.L.prog X.act.unit) m k e.ty.ty ty.ty v m' v') :
    RedProg K X (.op (.conv k e cst fe rp) ty [.val v fp]) m := by
  intro M r hM hE hf
  obtain ⟨x, rfl, hv⟩ := erel_op1' hE
  have hk := convOK_of_frag hf (conv_not_lvalue h)
  rcases (erel_val hv).2 with hv | ⟨bs, bsv, rfl, rfl, -⟩
  · obtain ⟨_, hc⟩ := hM.conv' hk hv h
    exact ⟨_, _, .conv hc⟩
  · obtain ⟨-, -, rfl⟩ := conv_agg h
    exact ⟨_, _, .conv .toVoid⟩

end

end VerifiedCC.Logic.VCG
