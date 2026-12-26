/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRedA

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
variable {K : KG} {X : Ctx}

theorem RedSim.intConst {v ty cat loc m} :
    RedSim K X (.src (.mk (.intConst v) ty cat loc)) m (.val (.int v) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨K, _, _, KG.Ext.refl _ _, .intConst, hM, erel_int v [], PKeep.refl _ _⟩

theorem RedProg.intConst {v ty cat loc m} : RedProg K X (.src (.mk (.intConst v) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .intConst⟩

theorem RedSim.sizeofType {t v e ty cat loc m} :
    RedSim K X (.src (.mk (.sizeofType t v e) ty cat loc)) m (.val (.int v) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨K, _, _, KG.Ext.refl _ _, .sizeofType, hM, erel_int v [], PKeep.refl _ _⟩

theorem RedProg.sizeofType {t v e ty cat loc m} : RedProg K X (.src (.mk (.sizeofType t v e) ty cat loc)) m := by
  intro M r _ hE _
  cases hE
  exact ⟨_, _, .sizeofType⟩

theorem RedSim.alignofType {t v e ty cat loc m} :
    RedSim K X (.src (.mk (.alignofType t v e) ty cat loc)) m (.val (.int v) []) m := by
  intro V rv hM hE _ _ _
  cases hE
  exact ⟨K, _, _, KG.Ext.refl _ _, .alignofType, hM, erel_int v [], PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .unary h₁ h₂, hM, erel_int r fp, PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .arith h₁ h₂ h₃, hM, erel_int r _, PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .cmpInt h₁ h₂, hM, erel_int _ _, PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .cmpNullptr h₁ h₂ h₃ h₄ h₅ h₆ h₇, hM, erel_int _ _, PKeep.refl _ _⟩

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
      exact ⟨K, _, _, KG.Ext.refl _ _, .commaL (by rw [h₁.done, h]), hM, .seqd _ _ _ (.src b), PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .valR h₁ h₂, hM, hv.val_fp _, PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .convQualImplicit h, hM, .val _ (.inr ⟨_, _, rfl, rfl, hp⟩), PKeep.refl _ _⟩

theorem RedProg.convQualImplicit {e fe ty p fp m rp} (h : qualsOnly e.ty.ty ty.ty = true) :
    RedProg K X (.op (.conv .pointerToPointer e false fe rp) ty [.val (.ptr p) fp]) m := by
  intro M r _ hE _
  obtain ⟨v, rfl, hv⟩ := erel_op1' hE
  obtain ⟨p', rfl, -⟩ := vrel_ptr' (erel_val_vrel' hv (by simp))
  exact ⟨_, _, .convQualImplicit h⟩

end

/-! ### Truth values: `!`, `&&`, `||`, `?:` -/

section
variable {K : KG} {X : Ctx}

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .logNot (truth_sim hM hv h hex), hM, erel_int _ _, PKeep.refl _ _⟩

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
  refine ⟨K, _, _, KG.Ext.refl _ _, .logAndL (truth_sim hM hv h hex), hM, ?_, PKeep.refl _ _⟩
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
  refine ⟨K, _, _, KG.Ext.refl _ _, .logOrL (truth_sim hM hv h hex), hM, ?_, PKeep.refl _ _⟩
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
  exact ⟨K, _, _, KG.Ext.refl _ _, .condL (truth_sim hM hv h hex), hM, .seqd _ _ _ (.src _), PKeep.refl _ _⟩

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
  exact ⟨K, _, _, KG.Ext.refl _ _, .logR h₁ (truth_sim hM hv h₂ hex), hM, erel_int _ _, PKeep.refl _ _⟩

theorem RedProg.logR {n ty fp v fp' m t} (h₁ : (∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b)
    (h₂ : truth m v = some t) : RedProg K X (.seqd n ty fp (.val v fp')) m := by
  intro M r hM hE _
  obtain ⟨v', rfl, hv⟩ := erel_seqd_val' hE
  exact ⟨_, _, .logR h₁ (truth_prog hM (erel_val_vrel' hv (truth_not_agg h₂)) h₂)⟩

end


section
variable {K : KG} {X : Ctx}

theorem RedSim.conv {k e cst fe ty v fp m m' v' rp}
    (h : Conv X.L.target (X.L.prog X.act.unit) m k e.ty.ty ty.ty v m' v') :
    RedSim K X (.op (.conv k e cst fe rp) ty [.val v fp]) m (.val v' fp) m' := by
  intro V rv hM hE hf _ _
  have hk := convOK_of_frag hf (conv_not_lvalue h)
  obtain ⟨vv, rfl, hv⟩ := erel_op1 hE
  rcases (erel_val hv).2 with hv | ⟨bs, bsv, rfl, rfl, -⟩
  · obtain ⟨rfl, vv', hc, hv'⟩ := hM.conv hk hv h
    exact ⟨K, _, _, KG.Ext.refl _ _, .conv hc, hM, .val _ hv', PKeep.refl _ _⟩
  · obtain ⟨rfl, rfl, rfl⟩ := conv_agg h
    exact ⟨K, _, _, KG.Ext.refl _ _, .conv .toVoid, hM, .val _ (.inl ⟨rfl, by nfv⟩), PKeep.refl _ _⟩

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

/-! ### Pointer arithmetic and comparison -/

section
variable {K : KG} {M V : Mem}

theorem memKeep_observe (m : Mem) (p q : Ptr) (r : Bool) : MemKeep m (m.observe p q r) :=
  ⟨rfl, Nat.le_refl _, fun _ blk h => ⟨blk, h, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩

/-- **The memories after `Red.ptrAdd`**, given the view's sum. -/
theorem MRel.commitAdd (h : MRel K M V) {p pv rv : Ptr} {k : Int} (hp : PRel K M p pv)
    (hv : V.PtrAdd (V.norm pv) k rv) : MRel K (M.commitAdd p k) (V.commitAdd pv k) ∧ MemKeep M (M.commitAdd p k) := by
  unfold Mem.commitAdd
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; exact ⟨h, MemKeep.refl _⟩
  simp only [hk0, ↓reduceIte]
  refine ⟨?_, memKeep_commit M p _⟩
  rcases hp with ⟨rfl, hn, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hi, -, hpv⟩
  · cases p with
    | blk => exact h
    | addr => exact h
    | amb b₁ b₂ i s => exact h.commit_out (hn _ _ _ _ rfl) _
  · rw [h.normv_K hi hpv] at hv
    have hpos : 0 < k := by
      cases hv with
      | blk _ _ _ _ h₁ _ => omega
    have e : V.commit pv (decide (0 < k)) = V := by
      rcases hpv with rfl | rfl
      · rfl
      · rw [decide_eq_true hpos]
        have hc : V.choiceOf i ≠ none := by rw [(h.choiceK i hi).1]; simp
        simp [Mem.commit, hc]
    rw [e, decide_eq_true hpos]
    exact h.commit_K hi

/-- A link of two classes, one of `K`, keeps the related pointers: one
of the class joining `K` is related to itself (`PRel`'s `K` case), its
candidates the class's (`MRel.classPair`). -/
theorem PRel.linkK_pair (hM : MRel K M V) {i j : Nat} (hij : InK M K i ∨ InK M K j) (hil : i < M.ambNext)
    (hjl : j < M.ambNext) (hpij : K.pair i = K.pair j) (hadj : Adj M (K.pair i).1 (K.pair i).2)
    {x xv : Ptr} (hp : PRel K M x xv) : PRel K (M.link i j) x xv := by
  rcases hp with ⟨rfl, hnk, hpo⟩ | ⟨b₁, b₂, y, s, rfl, hpo, hk, ha, hpv⟩
  · by_cases hin : ∃ b₁ b₂ y s, x = .amb b₁ b₂ y s ∧ LinkS M i j y
    · obtain ⟨b₁, b₂, y, s, rfl, hS⟩ := hin
      obtain ⟨hyl, hpy, -⟩ := hpo _ _ _ _ rfl
      have hpy' : K.pair y = K.pair i := by
        rcases hS with e | e
        · exact hM.classPair y i hyl hil e
        · exact (hM.classPair y j hyl hjl e).trans hpij.symm
      rw [hpy] at hpy'
      have ha : Adj M b₁ b₂ := by rw [show b₁ = (K.pair i).1 by rw [← hpy'], show b₂ = (K.pair i).2 by rw [← hpy']]; exact hadj
      exact .inr ⟨b₁, b₂, y, s, rfl, hpo.congrN rfl rfl, (inK_link_K hij y).mpr (.inr hS), ha.congrB rfl, .inr rfl⟩
    · refine .inl ⟨rfl, fun b₁ b₂ y s e hy => ?_, hpo.congrN rfl rfl⟩
      rcases (inK_link_K hij y).mp hy with h | h
      · exact hnk _ _ _ _ e h
      · exact hin ⟨_, _, _, _, e, h⟩
  · exact .inr ⟨b₁, b₂, y, s, rfl, hpo.congrN rfl rfl, (inK_link_K hij y).mpr (.inl hk), ha.congrB rfl, hpv⟩

theorem norm_eq_amb {m : Mem} {p : Ptr} {b₁ b₂ i : Nat} {s : PtrSub} (e : m.norm p = .amb b₁ b₂ i s) :
    p = .amb b₁ b₂ i s := by
  cases p with
  | blk => simp [Mem.norm] at e
  | addr => simp [Mem.norm] at e
  | amb => simp only [Mem.norm] at e; split at e <;> (try split at e) <;> (try split at e) <;> simp_all

/-- The relational comparisons and differences keep the related pointers. -/
theorem sameObj_pkeep (hM : MRel K M V) {p pv q qv : Ptr} (hp : PRel K M p pv) (hq : PRel K M q qv)
    {M' : Mem} {bk : BlockId} {o₁ o₂ : Nat}
    (hr : M.SameObj (M.norm p) (M.norm q) M' bk o₁ o₂) : PKeep K M M' := by
  have hp' : ∀ {b₁ b₂ i s}, M.norm p = .amb b₁ b₂ i s → PRel K M (.amb b₁ b₂ i s) pv :=
    fun e => norm_eq_amb e ▸ hp
  have hq' : ∀ {b₁ b₂ i s}, M.norm q = .amb b₁ b₂ i s → PRel K M (.amb b₁ b₂ i s) qv :=
    fun e => norm_eq_amb e ▸ hq
  generalize M.norm p = P at hr hp'
  generalize M.norm q = Q at hr hq'
  cases hr
  case ambLink b₁ i j s₁ s₂ hij _ _ _ =>
    have hpi := hp' rfl
    have hqj := hq' rfl
    have hpo_i : i < M.ambNext ∧ K.pair i = (b₁, bk) := by
      rcases hpi with ⟨-, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ <;> exact (h _ _ _ _ rfl).imp_right And.left
    have hpo_j : j < M.ambNext ∧ K.pair j = (b₁, bk) := by
      rcases hqj with ⟨-, -, h⟩ | ⟨_, _, _, _, -, h, -⟩ <;> exact (h _ _ _ _ rfl).imp_right And.left
    have hpij : K.pair i = K.pair j := hpo_i.2.trans hpo_j.2.symm
    by_cases hK : InK M K i ∨ InK M K j
    · have hadj : Adj M b₁ bk := by
        rcases hK with hk | hk
        · rcases hpi with ⟨-, hn, -⟩ | ⟨_, _, _, _, e, -, -, ha, -⟩
          · exact absurd hk (hn _ _ _ _ rfl)
          · cases e; exact ha
        · rcases hqj with ⟨-, hn, -⟩ | ⟨_, _, _, _, e, -, -, ha, -⟩
          · exact absurd hk (hn _ _ _ _ rfl)
          · cases e; exact ha
      exact fun x y hxy => PRel.linkK_pair hM hK hpo_i.1 hpo_j.1 hpij (by rw [hpo_i.2]; exact hadj) hxy
    · have hi : ¬ InK M K i := fun h => hK (.inl h)
      have hj : ¬ InK M K j := fun h => hK (.inr h)
      exact fun x y hxy => hxy.congrK (fun z => (inK_link hi hj z).symm) rfl rfl
  all_goals first
    | exact PKeep.refl _ _
    | exact (memKeep_commit _ _ _).pkeep
    | exact ((memKeep_commit _ _ _).trans (memKeep_commit _ _ _)).pkeep

/-- **A relational comparison, view to real**, existence only: an
ambiguity of a `K` class against another with the same upper block has
the same lower block, and none against one with its blocks swapped. -/
theorem MRel.sameObj_real (h : MRel K M V) {P Pv Q Qv : Ptr} (np : NRel K M P Pv) (nq : NRel K M Q Qv)
    (hamb : ∀ a b i s c d j t, P = .amb a b i s → Q = .amb c d j t → (b = d → a = c) ∧ ¬ (b = c ∧ a = d))
    {V' : Mem} {bk : BlockId} {o₁ o₂ : Nat}
    (vp : ∀ {b₁ b₂ i s}, Pv = .amb b₁ b₂ i s → ¬ InK M K i ∧ V.choiceOf i = none)
    (vq : ∀ {b₁ b₂ i s}, Qv = .amb b₁ b₂ i s → ¬ InK M K i ∧ V.choiceOf i = none)
    (hv : V.SameObj Pv Qv V' bk o₁ o₂) : ∃ M', M.SameObj P Q M' bk o₁ o₂ := by
  have hbs := h.blockSize
  have mc : ∀ {i}, ¬ InK M K i → V.choiceOf i = none → M.choiceOf i = none := fun hi hc => (h.choice _ hi) ▸ hc
  have rne : ∀ {i j}, InK M K i → ¬ InK M K j → M.ambRep i ≠ M.ambRep j := fun hi hj e => hj (inK_of_rep hi e.symm)
  cases hv with
  | blk hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases np with ⟨rfl, -, -⟩ | ⟨a, b, i, s, rfl, e₁, hi, -, hci, -, -, -⟩ <;>
      rcases nq with ⟨rfl, -, -⟩ | ⟨c, d, j, t, rfl, e₂, hj, -, hcj, -, -, -⟩
    · exact ⟨_, .blk hl'⟩
    · cases e₂; exact ⟨_, .secondAmb hl'⟩
    · cases e₁; exact ⟨_, .ambSecond hl'⟩
    · cases e₁; cases e₂
      obtain rfl := (hamb _ _ _ _ _ _ _ _ rfl rfl).1 rfl
      by_cases hij : i = j
      · subst hij; exact ⟨_, .ambSame hl'⟩
      · exact ⟨_, .ambLink hij hci hcj hl'⟩
  | ambFirst hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vp rfl
    rcases np with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -, -⟩ | ⟨c, d, j, t, rfl, e₂, hj, -, hcj, -, -, -⟩
      · rw [hbs]; exact ⟨_, .ambFirst hl'⟩
      · cases e₂
        have hne := (hamb _ _ _ _ _ _ _ _ rfl rfl).2
        rw [hbs]; exact ⟨_, .ambLowUp (fun e => hne ⟨e.symm, rfl⟩) hcj (mc hi hci) (rne hj hi) hl'⟩
    · cases e₁
  | ambSecond hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vp rfl
    rcases np with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -, -⟩ | ⟨c, d, j, t, rfl, e₂, hj, -, hcj, -, -, -⟩
      · exact ⟨_, .ambSecond hl'⟩
      · cases e₂
        obtain rfl := (hamb _ _ _ _ _ _ _ _ rfl rfl).1 rfl
        exact ⟨_, .ambLink (fun e => hi (e ▸ hj)) (mc hi hci) hcj hl'⟩
    · cases e₁
  | firstAmb hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vq rfl
    rcases nq with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
    · rcases np with ⟨rfl, -, -⟩ | ⟨c, d, j, t, rfl, e₁, hj, -, hcj, -, -, -⟩
      · rw [hbs]; exact ⟨_, .firstAmb hl'⟩
      · cases e₁
        have hne := (hamb _ _ _ _ _ _ _ _ rfl rfl).2
        rw [hbs]; exact ⟨_, .ambUpLow (fun e => hne ⟨rfl, e⟩) hcj (mc hi hci) (rne hj hi) hl'⟩
    · cases e₂
  | secondAmb hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vq rfl
    rcases nq with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
    · rcases np with ⟨rfl, -, -⟩ | ⟨c, d, j, t, rfl, e₁, hj, -, hcj, -, -, -⟩
      · exact ⟨_, .secondAmb hl'⟩
      · cases e₁
        obtain rfl := (hamb _ _ _ _ _ _ _ _ rfl rfl).1 rfl
        exact ⟨_, .ambLink (fun e => hi (e ▸ hj)) hcj (mc hi hci) hl'⟩
    · cases e₂
  | ambSame hl =>
    rcases np with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · exact ⟨_, .ambSame ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁
  | ambLink hij hci hcj hl =>
    obtain ⟨hi, -⟩ := vp rfl
    obtain ⟨hj, -⟩ := vq rfl
    rcases np with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · exact ⟨_, .ambLink hij (mc hi hci) (mc hj hcj) ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁
  | ambUpLow hac hci hcj hr hl =>
    obtain ⟨hi, -⟩ := vp rfl
    obtain ⟨hj, -⟩ := vq rfl
    rcases np with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · rw [hbs]; exact ⟨_, .ambUpLow hac (mc hi hci) (mc hj hcj) (fun e => hr ((h.repOff _ _ hi).mp e)) ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁
  | ambLowUp hac hcj hci hr hl =>
    obtain ⟨hi, -⟩ := vp rfl
    obtain ⟨hj, -⟩ := vq rfl
    rcases np with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · rw [hbs]; exact ⟨_, .ambLowUp hac (mc hj hcj) (mc hi hci) (fun e => hr ((h.repOff _ _ hi).mp e.symm).symm) ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁

end

section
variable {K : KG} {X : Ctx}

/-- The view's steps of a pointer comparison. -/
theorem view_cmpPtr {o a b fe ty p q f₁ f₂ V r' V'}
    (hst : Red X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) V r' V') :
    ((o = .eq ∨ o = .ne) ∧ ∃ r, V.PtrEq (V.norm p) (V.norm q) r) ∨
      ((o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) ∧ ∃ V₀ bk o₁ o₂, V.SameObj (V.norm p) (V.norm q) V₀ bk o₁ o₂) := by
  cases hst with
  | ptrEq ho _ hv => exact .inl ⟨ho, _, hv⟩
  | ptrRel ho _ hv => exact .inr ⟨ho, _, _, _, _, hv⟩
  | cmpFlt hk => simp [cmpFltOf] at hk
  | cmpCplx _ hk => simp [cmpCplxOf] at hk
  | vmStride hk => simp [vmStride] at hk
  | cmpNullptr _ _ _ _ _ h₆ => rcases h₆ with h | h <;> cases h
  | pendLift _ hk => exact absurd hk no_pend2

theorem RedSim.ptrEq {o a b fe ty p q f₁ f₂ m} {r : Bool} (h₁ : o = .eq ∨ o = .ne) (h₂ : NoConflict [f₁, f₂])
    (h₃ : m.PtrEq (m.norm p) (m.norm q) r) (hplex : ∃ pl, Placement m pl) :
    RedSim K X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
      (.val (.int (if r = (o == .eq) then 1 else 0)) (f₁ ++ f₂)) (m.observe (m.norm p) (m.norm q) r) := by
  intro V rv hM hE _ _ hsl
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hx (by simp))
  obtain ⟨qv, rfl, hq⟩ := vrel_ptr (erel_val_vrel hy (by simp))
  obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
  rcases view_cmpPtr hst with ⟨-, r', hv⟩ | ⟨ho, -⟩
  · have hv' := hM.ptrEq_norm hM.placement_iff hplex hp hq hv h₃
    exact ⟨K, _, _, KG.Ext.refl _ _, .ptrEq h₁ h₂ hv', hM.observe_norm hp hq hv r, erel_int _ _, (memKeep_observe _ _ _ _).pkeep⟩
  · rcases h₁ with rfl | rfl <;> simp at ho

theorem RedProg.ptrEq {o a b fe ty p q f₁ f₂ m} {r : Bool} (h₁ : o = .eq ∨ o = .ne) (h₂ : NoConflict [f₁, f₂])
    (h₃ : m.PtrEq (m.norm p) (m.norm q) r) (hplex : ∃ pl, Placement m pl) :
    RedProg K X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m := by
  intro M r' hM hE _
  obtain ⟨x, y, rfl, hx, hy⟩ := erel_op2' hE
  obtain ⟨p', rfl, hp⟩ := vrel_ptr' (erel_val_vrel' hx (by simp))
  obtain ⟨q', rfl, hq⟩ := vrel_ptr' (erel_val_vrel' hy (by simp))
  obtain ⟨pl, hpl⟩ := hplex
  exact ⟨_, _, .ptrEq h₁ h₂ (hM.ptrEq_norm' hM.placement_iff ⟨pl, (hM.placement_iff pl).mpr hpl⟩ hp hq h₃)⟩

theorem RedSim.ptrRel {o a b fe ty p q f₁ f₂ m m' bk} {o₁ o₂ : Nat} (h₁ : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (h₂ : NoConflict [f₁, f₂]) (h₃ : m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂) :
    RedSim K X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
      (.val (.int (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)) (f₁ ++ f₂)) m' := by
  intro V rv hM hE _ _ hsl
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hx (by simp))
  obtain ⟨qv, rfl, hq⟩ := vrel_ptr (erel_val_vrel hy (by simp))
  obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
  rcases view_cmpPtr hst with ⟨ho, -⟩ | ⟨-, V₀, bk₀, o₁₀, o₂₀, hv⟩
  · rcases h₁ with rfl | rfl | rfl | rfl <;> simp at ho
  · obtain ⟨V', hv', hM'⟩ := hM.sameObj_norm hp hq hv h₃
    exact ⟨K, _, _, KG.Ext.refl _ _, .ptrRel h₁ h₂ hv', hM', erel_int _ _, sameObj_pkeep hM hp hq h₃⟩

/-- The real pointers related to the view's `p` and `q`, as memory reads
them: an ambiguity of a `K` class against another with the same upper
block has the same lower block, and none has the other's blocks swapped
(`MRel.sameObj_real`). -/
def AmbPair (K : KG) (V : Mem) (p q : Ptr) : Prop :=
  ∀ M p' q', MRel K M V → PRel K M p' p → PRel K M q' q →
    ∀ a b i s c d j t, M.norm p' = .amb a b i s → M.norm q' = .amb c d j t → (b = d → a = c) ∧ ¬ (b = c ∧ a = d)

theorem RedProg.ptrRel {o a b fe ty p q f₁ f₂ m m' bk} {o₁ o₂ : Nat} (h₁ : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (h₂ : NoConflict [f₁, f₂]) (h₃ : m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂) (hamb : AmbPair K m p q) :
    RedProg K X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m := by
  intro M r' hM hE _
  obtain ⟨x, y, rfl, hx, hy⟩ := erel_op2' hE
  obtain ⟨p', rfl, hp⟩ := vrel_ptr' (erel_val_vrel' hx (by simp))
  obtain ⟨q', rfl, hq⟩ := vrel_ptr' (erel_val_vrel' hy (by simp))
  have hl := sameObj_live h₃
  obtain ⟨M', hr⟩ := hM.sameObj_real (hM.norm_rel hp hl.1) (hM.norm_rel hq hl.2)
    (hamb M p' q' hM hp hq) (fun e => hM.vnorm_amb e) (fun e => hM.vnorm_amb e) h₃
  exact ⟨_, _, .ptrRel h₁ h₂ hr⟩


theorem RedSim.ptrDiff {a b ty p q f₁ f₂ m m' bk k} {sz o₁ o₂ : Nat} (h₁ : NoConflict [f₁, f₂])
    (h₂ : m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂) (h₃ : 0 < sz) (h₄ : ((o₁ : Int) - o₂) % (sz : Int) = 0)
    (h₅ : ty.ty = .int k) (h₆ : InRange X.L.target k (((o₁ : Int) - o₂) / sz)) :
    RedSim K X (.op (.ptrDiff a b sz) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
      (.val (.int (((o₁ : Int) - o₂) / sz)) (f₁ ++ f₂)) m' := by
  intro V rv hM hE _ _ hsl
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hx (by simp))
  obtain ⟨qv, rfl, hq⟩ := vrel_ptr (erel_val_vrel hy (by simp))
  obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
  cases hst with
  | ptrDiff _ hv =>
    obtain ⟨V', hv', hM'⟩ := hM.sameObj_norm hp hq hv h₂
    exact ⟨K, _, _, KG.Ext.refl _ _, .ptrDiff h₁ hv' h₃ h₄ h₅ h₆, hM', erel_int _ _, sameObj_pkeep hM hp hq h₂⟩
  | vmStride hk => simp [vmStride] at hk
  | pendLift _ hk => exact absurd hk no_pend2

theorem RedProg.ptrDiff {a b ty p q f₁ f₂ m m' bk k} {sz o₁ o₂ : Nat} (h₁ : NoConflict [f₁, f₂])
    (h₂ : m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂) (h₃ : 0 < sz) (h₄ : ((o₁ : Int) - o₂) % (sz : Int) = 0)
    (h₅ : ty.ty = .int k) (h₆ : InRange X.L.target k (((o₁ : Int) - o₂) / sz)) (hamb : AmbPair K m p q) :
    RedProg K X (.op (.ptrDiff a b sz) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m := by
  intro M r' hM hE _
  obtain ⟨x, y, rfl, hx, hy⟩ := erel_op2' hE
  obtain ⟨p', rfl, hp⟩ := vrel_ptr' (erel_val_vrel' hx (by simp))
  obtain ⟨q', rfl, hq⟩ := vrel_ptr' (erel_val_vrel' hy (by simp))
  have hl := sameObj_live h₂
  obtain ⟨M', hr⟩ := hM.sameObj_real (hM.norm_rel hp hl.1) (hM.norm_rel hq hl.2)
    (hamb M p' q' hM hp hq) (fun e => hM.vnorm_amb e) (fun e => hM.vnorm_amb e) h₂
  exact ⟨_, _, .ptrDiff h₁ hr h₃ h₄ h₅ h₆⟩

theorem RedSim.ptrAdd {a i sz sub ty p n f₁ f₂ m p'} (h₁ : NoConflict [f₁, f₂])
    (h₂ : m.PtrAdd (m.norm p) ((if sub then -n else n) * sz) p') :
    RedSim K X (.op (.ptrAdd a i sz sub) ty [.val (.ptr p) f₁, .val (.int n) f₂]) m (.val (.ptr p') (f₁ ++ f₂))
      (m.commitAdd p ((if sub then -n else n) * sz)) := by
  intro V rv hM hE _ _ hsl
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hx (by simp))
  cases vrel_int (erel_val_vrel hy (by simp))
  obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
  cases hst with
  | ptrAdd _ hv =>
    have hr := hM.ptrAdd_norm hp h₂ hv
    obtain ⟨hM', hk⟩ := hM.commitAdd hp hv
    exact ⟨K, _, _, KG.Ext.refl _ _, .ptrAdd h₁ hv, hM', .val _ (.inr ⟨_, _, rfl, rfl, hr.mono hk⟩), hk.pkeep⟩
  | vmStride hk => simp [vmStride] at hk
  | pendLift _ hk => exact absurd hk no_pend2

theorem RedProg.ptrAdd {a i sz sub ty p n f₁ f₂ m p'} (h₁ : NoConflict [f₁, f₂])
    (h₂ : m.PtrAdd (m.norm p) ((if sub then -n else n) * sz) p') :
    RedProg K X (.op (.ptrAdd a i sz sub) ty [.val (.ptr p) f₁, .val (.int n) f₂]) m := by
  intro M r' hM hE _
  obtain ⟨x, y, rfl, hx, hy⟩ := erel_op2' hE
  obtain ⟨q, rfl, hq⟩ := vrel_ptr' (erel_val_vrel' hx (by simp))
  cases vrel_int' (erel_val_vrel' hy (by simp))
  obtain ⟨r, hr, -⟩ := hM.ptrAdd_norm' hq h₂
  exact ⟨_, _, .ptrAdd h₁ hr⟩

end

/-! ### Undefined behaviour: helpers -/

section
variable {K : KG} {M V : Mem}

/-- **A reveal of more addresses in `M` is one in its view**, the
memories after it related. -/
theorem MRel.revealMore (h : MRel K M V) {M₁ : Mem} (hr : RevealMore M M₁) :
    ∃ V₁, RevealMore V V₁ ∧ MRel K M₁ V₁ ∧ MemKeep M M₁ := by
  induction hr generalizing V with
  | refl => exact ⟨V, .refl, h, MemKeep.refl _⟩
  | step hr _ ih =>
    obtain ⟨V', hr', h'⟩ := h.reveal h.placement_iff hr
    obtain ⟨V₁, h₁, h₂, h₃⟩ := ih h'
    exact ⟨V₁, .step hr' h₁, h₂, (memKeep_reveal hr).trans h₃⟩
  | dead hr _ ih =>
    obtain ⟨V', hr', h'⟩ := h.revealDead h.placement_iff hr
    obtain ⟨V₁, h₁, h₂, h₃⟩ := ih h'
    exact ⟨V₁, .dead hr' h₁, h₂, (memKeep_revealDead hr).trans h₃⟩

/-- **An access through related pointers resolves alike**, of any width:
the upper block of an ambiguity of a `K` class is live (`Adj`). -/
theorem MRel.resolve₀ (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {n al b off : Nat}
    (hr : M.Resolve (M.norm p) n al b off) : V.Resolve (V.norm pv) n al b off := by
  have hpl := h.placement_iff
  rcases h.norm_cases hp with e | ⟨b₁, b₂, i, s, rfl, hadj, -, ev, -, ⟨-, -, e⟩ | ⟨e₂, -⟩⟩
  · rw [← e]
    generalize M.norm p = q at hr
    cases q with
    | blk => exact h.resolve_blk hpl hr
    | addr => cases hr
    | amb => cases hr with
      | amb hb ha ho hn hA =>
        obtain ⟨cs, hv, -⟩ := h.blocks_some hb
        exact .amb hv ha ho hn ((aligned_iff hpl).mp hA)
  · rw [e] at hr
    rw [ev]
    cases hr with
    | amb hb ha ho hn hA =>
      obtain ⟨cs, hv, -⟩ := h.blocks_some hb
      exact .blk hv ha ho (by simpa using hn) ((aligned_iff hpl).mp hA)
  · rw [hadj.aliveB₂] at e₂; cases e₂

theorem ERels.done_all {ks ksv : List RExpr} (h : ERels K M ks ksv) (hd : ∀ k ∈ ks, k.done.isSome) :
    ∀ k ∈ ksv, k.done.isSome := by
  cases h with
  | nil => simp
  | cons h₁ hs =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [h₁.done]; exact hd _ (List.mem_cons_self ..)
    · exact ERels.done_all hs (fun k hk => hd k (List.mem_cons_of_mem _ hk)) k hk

theorem ERel.redInSlice {T : Target} {es : Array EnumInfo} {r rv : RExpr} (h : ERel K M r rv)
    (hs : RedInSlice T es r) : RedInSlice T es rv := by
  cases h with
  | op n ty hks => exact ⟨hks.done_all hs.1, hs.2⟩
  | seqd n ty fp he => simp only [RedInSlice] at hs ⊢; rw [he.done]; exact hs
  | pend => trivial
  | _ => exact hs

theorem erel_loc1 {n : ExprNode} {ty : QualType} {p : Ptr} {fp : Footprint} {rv : RExpr}
    (h : ERel K M (.op n ty [.loc p fp]) rv) : ∃ pv, rv = .op n ty [.loc pv fp] ∧ PRel K M p pv := by
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ h₂ => cases h₂; cases h₁ with
      | loc _ hp => exact ⟨_, rfl, hp⟩

theorem erel_locval {n : ExprNode} {ty : QualType} {p : Ptr} {v : Val} {f₁ f₂ : Footprint} {rv : RExpr}
    (h : ERel K M (.op n ty [.loc p f₁, .val v f₂]) rv) :
    ∃ pv vv, rv = .op n ty [.loc pv f₁, .val vv f₂] ∧ PRel K M p pv ∧ ERel K M (.val v f₂) (.val vv f₂) := by
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ h₂ => cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        cases h₁ with
        | loc _ hp =>
          obtain ⟨vv, rfl, hv⟩ := erel_val_inv h₃
          exact ⟨_, _, rfl, hp, hv⟩

theorem ERel.nullptrRedex {r rv : RExpr} (h : ERel K M r rv) (hn : NullptrRedex r) : NullptrRedex rv := by
  unfold NullptrRedex at hn
  split at hn
  · obtain ⟨_, rfl, -⟩ := erel_loc1 h; exact hn
  · obtain ⟨_, _, rfl, -⟩ := erel_locval h; exact hn
  · exact hn.elim

/-- The kids of a redex of the fragment are of the fragment. -/
theorem rfragList_of {n : ExprNode} {ty : QualType} {ks : List RExpr} (hf : rfragOK (.op n ty ks) = true) :
    rfragList ks = true := by
  simp only [rfragOK, Bool.and_eq_true] at hf; exact hf.2

theorem rfragOK_bitField {x : Ast.Expr} {c : CompositeId} {i : Nat} {bty : QualType} {ks : List RExpr} :
    rfragOK (.op (.bitField x c i) bty ks) = false := by
  simp [rfragOK, NodeOK', NodeOK]

/-- A bit-field access is of no redex of the fragment. -/
theorem bfRedex_not_frag {T : Target} {es : Array EnumInfo} {r : RExpr} (h : BFRedex T es r) : rfragOK r = false := by
  cases h <;> simp [rfragOK, rfragList, NodeOK', NodeOK]

theorem vaAccessed_not_frag {r : RExpr} {p : Ptr} {a : Option Ast.Expr} (h : (p, a) ∈ vaAccessed r) :
    rfragOK r = false := by
  unfold vaAccessed at h
  split at h <;> simp_all [rfragOK, NodeOK', NodeOK]

/-- **The access of a related redex**: the same type and lvalue, through
the related pointer. -/
theorem erel_accessed {r rv : RExpr} (h : ERel K M r rv) (hf : rfragOK r = true) {p : Ptr} {t : QualType}
    {e : Option Ast.Expr} (ha : accessed r = some (p, t, e)) :
    ∃ pv, accessed rv = some (pv, t, e) ∧ PRel K M p pv := by
  unfold accessed at ha
  split at ha <;> (try cases ha) <;>
    first
    | (obtain ⟨pv, rfl, hp⟩ := erel_loc1 h; exact ⟨pv, by simp [accessed], hp⟩)
    | (obtain ⟨pv, _, rfl, hp, -⟩ := erel_locval h; exact ⟨pv, by simp [accessed], hp⟩)
    | (simp [rfragOK, NodeOK', NodeOK] at hf)


theorem erel_op_inv' {r : RExpr} {n : ExprNode} {ty : QualType} {ksv : List RExpr} (h : ERel K M r (.op n ty ksv)) :
    ∃ ks, r = .op n ty ks := by
  cases h; exact ⟨_, rfl⟩

theorem erel_loc1' {n : ExprNode} {ty : QualType} {pv : Ptr} {fp : Footprint} {r : RExpr}
    (h : ERel K M r (.op n ty [.loc pv fp])) : ∃ p, r = .op n ty [.loc p fp] := by
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ h₂ => cases h₂; cases h₁ with
      | loc _ _ => exact ⟨_, rfl⟩

/-- Held bytes against the view's. -/
theorem erel_agg {bs : List AByte} {g : Val} {fp : Footprint} (h : ERel K M (.val (.agg bs) fp) (.val g fp)) :
    ∃ bsv, g = .agg bsv ∧ HeldRel K M bs bsv := by
  obtain ⟨-, hv | ⟨bs', bsv, e, rfl, hs⟩⟩ := erel_val h
  · rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, e, -⟩
    · exact ⟨bs, rfl, heldRel_self (hn.2.2 bs rfl)⟩
    · cases e
  · cases e; exact ⟨bsv, rfl, hs⟩

end

section
variable {K : KG} {M V : Mem} {X : Ctx}

/-- The semantics' entry read is the view's only if it is the real one. -/
theorem erel_entryRead {r rv : RExpr} (h : ERel K M r rv) (he : EntryRead X rv) : EntryRead X r := by
  unfold EntryRead at he
  split at he
  · obtain ⟨p, rfl⟩ := erel_loc1' h; exact he
  · exact he.elim

end

/-! ### Early reads -/

section
variable {K : KG} {M : Mem}

theorem vmStride_frag {n : ExprNode} (hn : NodeOK n = true) : vmStride n = none := by
  cases n <;> simp_all [NodeOK, vmStride]

end

section
variable {K : KG} {M : Mem}

theorem erel_loc_kid {n : ExprNode} {ty : QualType} {p : Ptr} {f : Footprint} {r rv : RExpr}
    (h : ERel K M (.op n ty [.loc p f, r]) rv) :
    ∃ pv rv', rv = .op n ty [.loc pv f, rv'] ∧ PRel K M p pv ∧ ERel K M r rv' := by
  cases h with
  | op _ _ hs => cases hs with
    | cons h₁ h₂ => cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        cases h₁ with
        | loc _ hp => exact ⟨_, _, rfl, hp, h₃⟩

/-- **The read target of a related redex of the fragment**: the same
type, through the related pointer. -/
theorem erel_readTarget {r rv : RExpr} (h : ERel K M r rv) (hf : rfragOK r = true) {p : Ptr} {t : QualType}
    (ha : readTarget r = some (t, p)) : ∃ pv, readTarget rv = some (t, pv) ∧ PRel K M p pv := by
  unfold readTarget at ha
  split at ha <;> (try cases ha) <;>
    first
    | (obtain ⟨pv, rfl, hp⟩ := erel_loc1 h; exact ⟨pv, by simp [readTarget], hp⟩)
    | (obtain ⟨pv, _, rfl, hp, -⟩ := erel_locval h; exact ⟨pv, by simp [readTarget], hp⟩)
    | (simp [rfragOK, NodeOK', NodeOK] at hf)

/-- Held bytes of a view block, against the real ones. -/
theorem heldBytes_view {c : Chunk} {blk : Block} {cs : Nat → AByte} {off : Nat}
    (hw : ∀ o, ReadableW blk o → WholeRel K M (getBytes blk o 8) (getBytes { blk with contents := cs } o 8))
    (hr : ∀ i, i < c.size → Readable blk (off + i)) (h : (heldBytes c (getBytes blk off c.size)).isSome) :
    (heldBytes c (getBytes { blk with contents := cs } off c.size)).isSome := by
  cases c with
  | ptr =>
    simp only [heldBytes, Chunk.size, Option.isSome_map] at h ⊢
    rcases hw off hr with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [e] at h; cases h
    · rw [e]; rfl
  | fnPtr =>
    simp only [heldBytes, Chunk.size, Option.isSome_map] at h ⊢
    rcases hw off hr with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [e] at h; cases h
    · rw [e]; rfl
  | _ => rfl

end

/-! ### Loads that leave memory as it was -/

/-- `m'` is `m` but for blocks' addresses and exposure: the same choices,
constraints and contents. -/
structure ContentsKeep (m m' : Mem) : Prop where
  choice : m'.ambChoice = m.ambChoice
  rep : m'.ambRep = m.ambRep
  cons : m'.constraints = m.constraints
  blocks : ∀ x, (m'.blocks x).map Block.contents = (m.blocks x).map Block.contents

theorem ContentsKeep.refl (m : Mem) : ContentsKeep m m := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem ContentsKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : ContentsKeep m₁ m₂) (h₂ : ContentsKeep m₂ m₃) : ContentsKeep m₁ m₃ :=
  ⟨h₂.choice.trans h₁.choice, h₂.rep.trans h₁.rep, h₂.cons.trans h₁.cons, fun x => (h₂.blocks x).trans (h₁.blocks x)⟩

theorem ContentsKeep.update {m : Mem} {x : BlockId} {blk blk' : Block} (hx : m.blocks x = some blk)
    (hc : blk'.contents = blk.contents) : ContentsKeep m (m.update x blk') := by
  refine ⟨rfl, rfl, rfl, fun y => ?_⟩
  by_cases e : y = x
  · subst e; simp [Mem.update, hx, hc]
  · simp [Mem.update, e]

theorem frame_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : ContentsKeep m m' := by
  cases h with
  | known => exact ContentsKeep.refl _
  | fresh hb => exact ContentsKeep.update hb rfl

theorem frame_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : ContentsKeep m m' := by
  cases h with
  | mk hr hb => exact (frame_reveal hr).trans (ContentsKeep.update hb rfl)

theorem frame_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt m q m' v) : ContentsKeep m m' := by
  cases h with
  | blk _ _ he => exact frame_expose he
  | addr => exact ContentsKeep.refl _
  | amb he => exact frame_expose he

theorem frame_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') : ContentsKeep m m' := by
  cases h with
  | fresh hb => exact ContentsKeep.update hb rfl
  | _ => exact ContentsKeep.refl _

theorem frame_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : ContentsKeep m m' := by
  cases h with
  | blk hr => exact frame_reveal hr
  | addr => exact ContentsKeep.refl _
  | amb hr => exact frame_reveal hr

theorem frame_exposeFrags {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : ContentsKeep m m' := by
  induction h with
  | nil => exact ContentsKeep.refl _
  | fragLive _ h₁ _ ih => exact (frame_ptrToInt h₁).trans ih
  | fragDead _ h₁ _ ih => exact (frame_revealDead h₁).trans ih
  | other _ _ ih => exact ih

theorem frame_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : ContentsKeep m m' := by
  induction h with
  | nil => exact ContentsKeep.refl _
  | fragLive _ h₁ _ ih => exact (frame_revealPtr h₁).trans ih
  | fragDead _ h₁ _ ih => exact (frame_revealDead h₁).trans ih
  | other _ _ ih => exact ih

theorem frame_bumpAmb (m : Mem) : ContentsKeep m m.bumpAmb := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem frame_decode {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) : ContentsKeep m m' := by
  cases h with
  | ptrWhole => exact ContentsKeep.refl _
  | ptrInts _ hr => exact (frame_revealFrags hr).trans (frame_bumpAmb _)
  | int he => exact frame_exposeFrags he
  | bool he => exact frame_exposeFrags he
  | flt he => exact frame_exposeFrags he
  | cplx he => exact frame_exposeFrags he
  | indet _ _ he => exact frame_exposeFrags he
  | ptrIndet _ hr => exact frame_revealFrags hr
  | fnWhole => exact ContentsKeep.refl _
  | fnInts _ hr => exact frame_revealFrags hr
  | fnIndet _ hr => exact frame_revealFrags hr

theorem commit_frame (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).constraints = m.constraints ∧
    ∀ x, (m.commit p c).blocks x = m.blocks x := by
  obtain ⟨f, e⟩ := commit_eta m p c
  rw [e]; exact ⟨rfl, fun _ => rfl⟩

/-- A memory is determined by what `MRel` leaves free, given the rest. -/
theorem mem_eq_of {V V' : Mem} (hb : V'.blocks = V.blocks) (hc : V'.ambChoice = V.ambChoice)
    (hrp : V'.ambRep = V.ambRep) (hk : V'.constraints = V.constraints) {B : BlockId → Option Block}
    {A : Nat → Option Bool} {R : Nat → Nat} {C : List PlaceCon}
    (hr : { V' with blocks := B, ambChoice := A, ambRep := R, constraints := C } =
      { V with blocks := B, ambChoice := A, ambRep := R, constraints := C }) :
    V' = V := by
  cases V; cases V'
  simp only [Mem.mk.injEq] at hr hb hc hrp hk ⊢
  simp_all

section
variable {K : KG} {M V : Mem}

/-- **A real load that leaves memory as it was is one in the view**,
also leaving the view's memory as it was. -/
theorem MRel.load_same (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {c : Chunk} {al b off : Nat} {x : Val}
    (hl : M.Load c al p b off M x) : ∃ xv, V.Load c al pv b off V xv := by
  obtain ⟨K', V', xv, -, hl', h', -, -⟩ := h.load0 (plIff K) hp hl
  refine ⟨xv, ?_⟩
  -- the real commit is no change
  have hcm : (M.commit p true).ambChoice = M.ambChoice := by
    cases hl with
    | mk _ _ hd => exact (frame_decode hd).choice.symm
  have hcv : V.commit pv true = V := by
    rcases hp with ⟨rfl, hn, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hk, -, rfl | rfl⟩
    · cases p with
      | blk => rfl
      | addr => rfl
      | amb b₁ b₂ i s =>
        have hi : M.choiceOf i ≠ none := by
          intro hn'
          have e := congrFun hcm (M.ambRep i)
          simp [Mem.commit, hn'] at e
          simp [Mem.choiceOf] at hn'
          rw [hn'] at e; cases e
        have hv : V.choiceOf i ≠ none := by rw [h.choice i (hn _ _ _ _ rfl)]; exact hi
        simp [Mem.commit, hv]
    · rfl
    · have hv : V.choiceOf i ≠ none := by rw [(h.choiceK i hk).1]; simp
      simp [Mem.commit, hv]
  have hfv : ContentsKeep V V' := by
    cases hl' with
    | mk _ _ hd =>
      have := frame_decode hd
      rw [hcv] at this; exact this
  have he : V' = V := by
    refine mem_eq_of (funext fun x => ?_) hfv.choice hfv.rep hfv.cons (h'.rest.trans h.rest.symm)
    have hx := hfv.blocks x
    rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩
    · rcases h'.blocks x with ⟨-, h₃⟩ | ⟨_, _, h₃, h₄, -⟩
      · rw [h₂, h₃]
      · rw [h₁] at h₃; cases h₃
    · rcases h'.blocks x with ⟨h₃, -⟩ | ⟨blk', blkv', h₃, h₄, cs', rfl, -⟩
      · rw [h₁] at h₃; cases h₃
      · rw [h₁] at h₃; cases h₃
        rw [h₂, h₄] at hx ⊢
        simp only [Option.map_some, Option.some.injEq] at hx
        rw [show cs' = cs from hx]
  rw [he] at hl'; exact hl'

end

/-! ### Undefined behaviour

`RedUBSim.C` for each `RedUB` rule. The rules that cannot fire on a
redex of the fragment (`rfragOK`) hold vacuously: `ptrToIntRange`
(`pointerToInt` is no `ConvOK` kind), `volCplxLoad`, `volCplxStore`
(volatile lvalues), `fcompoundBack` (a floating computation),
`bfFcompoundBack`, `bitField`, `bitFieldAt`, `volBitField` (bit-fields),
`litStoreUB`, `litStoreBFUB`, `litZeroBFUB` (compound literals),
`sqrtOperand`, `volCopy` (builtins), `volVa`, `volVaArg`, `vaArgBad`
(varargs). -/

section
variable {K : KG} {X : Ctx}
set_option linter.unusedVariables false

theorem RedUBSim.ptrToIntRange {e cst fe ty p fp m k m' a rp}
    (h₁ : intKindIn (X.L.enums X.act.unit) ty.ty = some k)
    (h₂ : k ≠ .bool)
    (h₃ : m.LivePtr (m.norm p))
    (h₄ : m.PtrToInt (m.norm p) m' a)
    (h₅ : ¬ InRange X.L.target k a.toNat) :
    RedUBSim K X (.op (.conv .pointerToInt e cst fe rp) ty [.val (.ptr p) fp]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.placed {r m m₁}
    (h₁ : Mem.RevealMore m m₁)
    (h₂ : RedInSlice X.L.target (X.L.enums X.act.unit) r)
    (h₃ : (¬ ∃ r' m', Red X r m₁ r' m'))
    (hprog : ∀ rv V rv' V', Red X rv V rv' V' → RedProg K X rv V) :
    RedUBSim K X r m := by
  intro V rv hM hE hf
  obtain ⟨V₁, hR, hM₁, hk⟩ := hM.revealMore h₁
  exact .placed hR (hE.redInSlice h₂)
    (fun ⟨_, _, hst⟩ => h₃ (hprog _ _ _ _ hst m₁ r hM₁ (hE.pkeep hk.pkeep) hf))

theorem RedUBSim.volCplxLoad {e cst fe ty p fp m m₁ c al rp}
    (h₁ : e.ty.quals.volatile = true)
    (h₂ : IsCplx X.L.target e.ty.ty)
    (h₃ : accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al))
    (h₄ : Mem.RevealMore m m₁)
    (h₅ : (¬ ∃ b off m' v, m₁.Load c al p b off m' v ∧ ¬ v.Indet ∧ ¬ WriteClash fp ⟨false, b, off, c.size, false, false, MemberRepr m₁ b off e, touchKindAt m₁ b off c e⟩)) :
    RedUBSim K X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, NodeOK', NodeOK, h₁] at hf

theorem RedUBSim.volCplxStore {l r ty p v f₁ f₂ m m₁ c al}
    (h₁ : l.ty.quals.volatile = true)
    (h₂ : IsCplx X.L.target l.ty.ty)
    (h₃ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₄ : Mem.RevealMore m m₁)
    (h₅ : (¬ ∃ b off m', ¬ v.Indet ∧ NoConflict [f₁, f₂] ∧ m₁.Store c al p v b off m' ∧ ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m₁ b off l, touchKindAt m₁ b off c l⟩)) :
    RedUBSim K X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, NodeOK', NodeOK, h₁] at hf

theorem RedUBSim.fcompoundBack {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a f z}
    (h₁ : FltCompoundInSlice X.L.target (X.L.enums X.act.unit) o k l.ty.ty ct.ty tc fc)
    (h₂ : l.ty.quals.volatile = false)
    (h₃ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₄ : m.LoadV c al p b off m₁ x)
    (h₅ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ a)
    (h₆ : arithFltOf X.L.target k = some f)
    (h₇ : FltArith f o a y z)
    (h₈ : (¬ ∃ m₃ z', Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ z')) :
    RedUBSim K X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]) m := by
  intro _ _ _ _ hf
  have := nodeOK_of_frag hf
  simp only [NodeOK, Bool.and_eq_true] at this
  cases k <;> simp [IntArith] at this <;> simp [arithFltOf] at h₆

theorem RedUBSim.nullptrAccess {r m m₁}
    (h₁ : NullptrRedex r)
    (h₂ : Mem.RevealMore m m₁)
    (h₃ : (¬ ∃ r' m', Red X r m₁ r' m'))
    (hprog : ∀ rv V rv' V', Red X rv V rv' V' → RedProg K X rv V) :
    RedUBSim K X r m := by
  intro V rv hM hE hf
  obtain ⟨V₁, hR, hM₁, hk⟩ := hM.revealMore h₂
  exact .nullptrAccess (hE.nullptrRedex h₁) hR
    (fun ⟨_, _, hst⟩ => h₃ (hprog _ _ _ _ hst m₁ r hM₁ (hE.pkeep hk.pkeep) hf))

theorem RedUBSim.bfFcompoundBack {op k l r ct tc fc fe ty x c i bty p y f₁ f₂ m bf b o m₁ v m₂ a f z}
    (h₁ : FltCompoundInSlice X.L.target (X.L.enums X.act.unit) op k l.ty.ty ct.ty tc fc)
    (h₂ : bty.quals.volatile = false)
    (h₃ : BFAt (X.L.comps X.act.unit) m c i p bf b o)
    (h₄ : (m.commit p true).BFRead bf b o m₁ v)
    (h₅ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty v m₂ a)
    (h₆ : arithFltOf X.L.target k = some f)
    (h₇ : FltArith f op a y z)
    (h₈ : (¬ ∃ m₃ z', Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ (.int z') ∧ bfWrap bf z' = z')) :
    RedUBSim K X (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc p f₁], .val y f₂]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.bitField {r m m₁}
    (h₁ : Mem.RevealMore m m₁)
    (h₂ : BFRedex X.L.target (X.L.enums X.act.unit) r)
    (h₃ : (¬ ∃ r' m', Red X r m₁ r' m')) :
    RedUBSim K X r m := by
  intro _ _ _ _ hf
  rw [bfRedex_not_frag h₂] at hf; cases hf

theorem RedUBSim.bitFieldAt {x c i bty p fp m m₁ mb bf k}
    (h₁ : Mem.RevealMore m m₁)
    (h₂ : bty.quals.volatile = false)
    (h₃ : memberOf (X.L.comps X.act.unit) c i = some mb)
    (h₄ : mb.bitField = some bf)
    (h₅ : mb.type.ty = .int k)
    (h₆ : (¬ ∃ b o, BFAt (X.L.comps X.act.unit) m₁ c i p bf b o)) :
    RedUBSim K X (.op (.bitField x c i) bty [.loc p fp]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

/-! #### A compound assignment with its read held

Its undefined behaviour is that of the two-operand node in a scratch
memory holding the bytes read (`RedUB.held`): related to the view's
by `SDiff` and `HeldRel` over the held range (AmbRedA). -/

theorem SDiff.revealMore {b off n : Nat} {m m' m₁ : Mem} (h : SDiff b off n m m') (hr : RevealMore m m₁) :
    ∃ m₁', RevealMore m' m₁' ∧ SDiff b off n m₁ m₁' := by
  induction hr generalizing m' with
  | refl => exact ⟨m', .refl, h⟩
  | step hv _ ih =>
    obtain ⟨m₂, hv', h₂⟩ := h.reveal hv
    obtain ⟨m₃, hr', h₃⟩ := ih h₂
    exact ⟨m₃, .step hv' hr', h₃⟩
  | dead hd _ ih =>
    obtain ⟨m₂, hd', h₂⟩ := h.revealDead hd
    obtain ⟨m₃, hr', h₃⟩ := ih h₂
    exact ⟨m₃, .dead hd' hr', h₃⟩

theorem revealMore_blocks' {m m₁ : Mem} (hr : RevealMore m m₁) (x : BlockId) :
    (m₁.blocks x).map (fun B => (B.contents, B.size, B.alive)) =
      (m.blocks x).map (fun B => (B.contents, B.size, B.alive)) := by
  induction hr with
  | refl => rfl
  | step hv _ ih =>
    rw [ih]
    cases hv with
    | known => rfl
    | fresh hb =>
      simp only [Mem.update]
      split <;> simp_all
  | dead hd _ ih =>
    rw [ih]
    cases hd with
    | fresh hb =>
      simp only [Mem.update]
      split <;> simp_all
    | _ => rfl

theorem revealMore_amb {m m₁ : Mem} (hr : RevealMore m m₁) : m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep := by
  induction hr with
  | refl => exact ⟨rfl, rfl⟩
  | step hv _ ih =>
    rw [ih.1, ih.2]
    cases hv <;> exact ⟨rfl, rfl⟩
  | dead hd _ ih =>
    rw [ih.1, ih.2]
    cases hd <;> exact ⟨rfl, rfl⟩

theorem revealMore_norm {m m₁ : Mem} (hr : RevealMore m m₁) (q : Ptr) : m₁.norm q = m.norm q := by
  have hs : ∀ x, m₁.blockSize x = m.blockSize x := fun x => by
    have e := revealMore_blocks' hr x
    unfold Mem.blockSize
    cases h₁ : m₁.blocks x <;> cases h₂ : m.blocks x <;> simp_all
  have ha : ∀ x, m₁.aliveB x = m.aliveB x := fun x => by
    have e := revealMore_blocks' hr x
    unfold Mem.aliveB
    cases h₁ : m₁.blocks x <;> cases h₂ : m.blocks x <;> simp_all
  obtain ⟨e₁, e₂⟩ := revealMore_amb hr
  cases q with
  | amb b₁ b₂ i s => simp only [Mem.norm, Mem.choiceOf, e₁, e₂, hs, ha]
  | _ => rfl

theorem revealMore_contents {m m₁ : Mem} (hr : RevealMore m m₁) {x : BlockId} {B : Block} (hb : m.blocks x = some B) :
    ∃ B₁, m₁.blocks x = some B₁ ∧ B₁.contents = B.contents := by
  have e := revealMore_blocks' hr x
  rw [hb] at e
  cases h : m₁.blocks x with
  | none => rw [h] at e; cases e
  | some B₁ => rw [h] at e; simp at e; exact ⟨B₁, rfl, e.1⟩

/-- Where a pointer resolves is the pointer's, in any memory. -/
theorem resolve_loc_det {m m' : Mem} {q : Ptr} {n n' al al' b off b' off' : Nat} (h₁ : m.Resolve q n al b off)
    (h₂ : m'.Resolve q n' al' b' off') : b = b' ∧ off = off' := by
  cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl⟩

theorem getBytes_contents {B B' : Block} (h : B'.contents = B.contents) (off n : Nat) :
    getBytes B' off n = getBytes B off n := by
  simp [getBytes, h]

theorem revealMore_held {M Ms Vs M₁ Ms₁ Vs₁ : Mem} {b off n : Nat} {Bs Bvs : Block}
    (hk : MemKeep M M₁) (hrs : RevealMore Ms Ms₁) (hrv : RevealMore Vs Vs₁)
    (hBs : Ms.blocks b = some Bs) (hBvs : Vs.blocks b = some Bvs)
    (hh : HeldRel K M (getBytes Bs off n) (getBytes Bvs off n)) :
    ∃ Bs₁ Bvs₁, Ms₁.blocks b = some Bs₁ ∧ Vs₁.blocks b = some Bvs₁ ∧
      HeldRel K M₁ (getBytes Bs₁ off n) (getBytes Bvs₁ off n) := by
  obtain ⟨Bs₁, h₁, e₁⟩ := revealMore_contents hrs hBs
  obtain ⟨Bvs₁, h₂, e₂⟩ := revealMore_contents hrv hBvs
  refine ⟨Bs₁, Bvs₁, h₁, h₂, ?_⟩
  rw [getBytes_contents e₁, getBytes_contents e₂]
  exact hh.mono hk

/-- The reveals of the scratch memories, made through the unscratched ones. -/
theorem held_reveal {M V Ms Vs Ms₁ : Mem} {b off n : Nat} {Bs Bvs : Block} (hM : MRel K M V)
    (hs : SDiff b off n M Ms) (hsv : SDiff b off n V Vs) (hBs : Ms.blocks b = some Bs) (hBvs : Vs.blocks b = some Bvs)
    (hh : HeldRel K M (getBytes Bs off n) (getBytes Bvs off n)) (hR : RevealMore Ms Ms₁) :
    ∃ M₁ V₁ Vs₁ Bs₁ Bvs₁, RevealMore V V₁ ∧ RevealMore Vs Vs₁ ∧ MRel K M₁ V₁ ∧ MemKeep M M₁ ∧
      SDiff b off n M₁ Ms₁ ∧ SDiff b off n V₁ Vs₁ ∧ Ms₁.blocks b = some Bs₁ ∧ Vs₁.blocks b = some Bvs₁ ∧
      HeldRel K M₁ (getBytes Bs₁ off n) (getBytes Bvs₁ off n) := by
  obtain ⟨M₁, hR₁, hs₁⟩ := hs.symm.revealMore hR
  obtain ⟨V₁, hRV, hM₁, hk⟩ := hM.revealMore hR₁
  obtain ⟨Vs₁, hRVs, hsv₁⟩ := hsv.revealMore hRV
  obtain ⟨Bs₁, Bvs₁, hb₁, hbv₁, hh₁⟩ := revealMore_held hk hR hRVs hBs hBvs hh
  exact ⟨M₁, V₁, Vs₁, Bs₁, Bvs₁, hRV, hRVs, hM₁, hk, hs₁.symm, hsv₁, hb₁, hbv₁, hh₁⟩

/-- **A view step of a compound assignment over the held range in the
view's scratch memory has a real one in the real scratch memory**, as
`RedProgV.compoundHeld` (AmbRedA). -/
theorem held_prog_val {n ty p pv f₁ k₂ yv f₂ M V Ms Vs l c al b off Bs Bvs v fp V'}
    (hM : MRel K M V) (hp : PRel K M p pv) (hk₂ : ERel K M k₂ (.val yv f₂))
    (hs : SDiff b off c.size M Ms) (hsv : SDiff b off c.size V Vs)
    (hBs : Ms.blocks b = some Bs) (hBvs : Vs.blocks b = some Bvs)
    (hh : HeldRel K M (getBytes Bs off c.size) (getBytes Bvs off c.size))
    (h₁ : compoundLhs n = some l) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : ∃ (W : Mem) (n' al' : Nat), W.Resolve (V.norm pv) n' al' b off)
    (hf : rfragOK (.op n ty [.loc p f₁, k₂]) = true)
    (h₅ : Red X (.op n ty [.loc pv f₁, .val yv f₂]) Vs (.val v fp) V') :
    ∃ r'' M'', Red X (.op n ty [.loc p f₁, k₂]) Ms r'' M'' := by
  have hnode : NodeOK n = true := nodeOK_of_frag hf
  have eM : MemberRepr Ms b off l = MemberRepr Vs b off l := by
    rw [hsv.memberRepr, hs.memberRepr, hM.memberRepr_eq]
  have eT : ∀ c', touchKindAt Ms b off c' l = touchKindAt Vs b off c' l := fun c' => by
    rw [hsv.touchKindAt_eq, hs.touchKindAt_eq, hM.touchKindAt_eq]
  cases n <;> first | (simp [compoundLhs] at h₁; done) | skip
  all_goals first | (simp [NodeOK] at hnode; done) | skip
  case compoundAssign =>
    simp only [compoundLhs, Option.some.injEq] at h₁
    subst h₁
    obtain ⟨htc, hfc⟩ := compound_convOK hf
    cases h₅ with
    | compound g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ =>
      rw [h₂] at g₂; cases g₂
      have hrs := loadV_resolve g₄
      rw [hsv.norm] at hrs
      obtain ⟨W, n', al', hW⟩ := h₃
      obtain ⟨rfl, rfl⟩ := resolve_loc_det hW hrs
      obtain ⟨u, rfl, hu⟩ := hk₂.val_r' (fun _ e => by cases e)
      obtain rfl := hu.eq_of_right (fun _ e => by cases e)
      obtain ⟨K', M₁', V₁', M₁, xr, hx, hl, hM₁, hS, hSv, hvr, hk₁⟩ :=
        hM.held_loadV' (plIff K) hp hs hsv hBs hBvs rfl hh g₄
      obtain ⟨rfl, g₅'⟩ := hSv.symm.conv htc g₅
      obtain ⟨ar, hc₁, har⟩ := hM₁.convR htc hvr g₅'
      obtain rfl := har.eq_of_right (fun _ e => by cases e)
      obtain ⟨-, hc₁'⟩ := hS.conv htc hc₁
      obtain ⟨rfl, g₈'⟩ := hSv.symm.conv hfc g₈
      obtain ⟨zr, hc₂, hzr⟩ := hM₁.convR hfc (VRel.int _ _ _) g₈'
      obtain ⟨-, hc₂'⟩ := hS.conv hfc hc₂
      obtain ⟨V₄, g₉', -⟩ := hSv.symm.store g₉
      obtain ⟨M₄, hst, -, -⟩ := hM₁.store' (plIff K') (plift_of hx hk₁ _ _ hp) hzr g₉'
      obtain ⟨M₄', hst', -⟩ := hS.store hst
      exact ⟨_, _, .compound g₁ h₂ (by rw [eM, eT]; exact g₃) hl hc₁' g₆ g₇ hc₂'
        hst' (by rw [eM, eT]; exact g₁₀)⟩
    | fcompound _ _ _ _ _ g₆ =>
      simp only [NodeOK, Bool.and_eq_true] at hnode
      rw [arithFltOf_int (by simp_all)] at g₆; cases g₆
  case ptrCompoundAssign =>
    simp only [compoundLhs, Option.some.injEq] at h₁
    subst h₁
    cases h₅ with
    | @ptrCompound _ _ _ _ _ _ _ _ _ _ _ _ _ _ q q' _ g₁ g₂ g₃ g₄ g₅ g₆ g₇ =>
      rw [h₂] at g₂; cases g₂
      have hrs := loadV_resolve g₄
      rw [hsv.norm] at hrs
      obtain ⟨W, n', al', hW⟩ := h₃
      obtain ⟨rfl, rfl⟩ := resolve_loc_det hW hrs
      obtain ⟨u, rfl, hu⟩ := hk₂.val_r' (fun _ e => by cases e)
      obtain rfl := hu.eq_of_right (fun _ e => by cases e)
      obtain ⟨K', M₁', V₁', M₁, xr, hx, hl, hM₁, hS, hSv, hvr, hk₁⟩ :=
        hM.held_loadV' (plIff K) hp hs hsv hBs hBvs rfl hh g₄
      obtain ⟨qr, rfl, hqr⟩ := hvr.ptr_right
      obtain ⟨q'r, M₂, ha', hs₂'⟩ := hM₁.held_ptrTail' (plIff K') (plift_of hx hk₁ _ _ hp) hqr hS hSv g₅ g₆
      exact ⟨_, _, .ptrCompound g₁ h₂ (by rw [eM, eT]; exact g₃) hl ha' hs₂'
        (by rw [eM, eT]; exact g₇)⟩

theorem no_pend₂ {p : Ptr} {y : Val} {f₁ f₂ : Footprint} {i : Nat} {st : PendStore} {k : RExpr} :
    ([.loc p f₁, .val y f₂] : List RExpr)[i]? ≠ some (.pend st k) := by
  rcases i with _ | _ | i <;> simp

theorem held_prog₂ {n ty p pv f₁ k₂ yv f₂ M V Ms Vs l c al b off Bs Bvs r' V'}
    (hM : MRel K M V) (hp : PRel K M p pv) (hk₂ : ERel K M k₂ (.val yv f₂))
    (hs : SDiff b off c.size M Ms) (hsv : SDiff b off c.size V Vs)
    (hBs : Ms.blocks b = some Bs) (hBvs : Vs.blocks b = some Bvs)
    (hh : HeldRel K M (getBytes Bs off c.size) (getBytes Bvs off c.size))
    (h₁ : compoundLhs n = some l) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : ∃ (W : Mem) (n' al' : Nat), W.Resolve (V.norm pv) n' al' b off)
    (hf : rfragOK (.op n ty [.loc p f₁, k₂]) = true)
    (h₅ : Red X (.op n ty [.loc pv f₁, .val yv f₂]) Vs r' V') :
    ∃ r'' M'', Red X (.op n ty [.loc p f₁, k₂]) Ms r'' M'' := by
  by_cases hv : ∃ v fp, r' = .val v fp
  · obtain ⟨v, fp, rfl⟩ := hv
    exact held_prog_val hM hp hk₂ hs hsv hBs hBvs hh h₁ h₂ h₃ hf h₅
  · cases h₅ with
    | defer _ _ h => exact held_prog_val hM hp hk₂ hs hsv hBs hBvs hh h₁ h₂ h₃ hf h
    | pendLift _ hk => exact (no_pend₂ hk).elim
    | compoundRead _ _ _ hd => simp [RExpr.done] at hd
    | _ => first
      | exact absurd ⟨_, _, rfl⟩ hv
      | (have h := nodeOK_of_frag hf; simp [NodeOK] at h)

theorem held_readTarget {n ty p f₁ k f₂ l} (h₁ : compoundLhs n = some l) (hn : NodeOK n = true) :
    readTarget (.op n ty [.loc p f₁, .val k f₂]) = some (l.ty, p) := by
  cases n <;> simp_all [compoundLhs, NodeOK, readTarget]

/-- **The two-operand node in the scratch memories: undefined in the real
one, undefined in the view's.** -/
theorem held_ub {n ty p pv f₁ y yv f₂ M V Ms Vs l c al b off Bs Bvs}
    (hM : MRel K M V) (hp : PRel K M p pv) (hy : ERel K M (.val y f₂) (.val yv f₂))
    (hs : SDiff b off c.size M Ms) (hsv : SDiff b off c.size V Vs)
    (hBs : Ms.blocks b = some Bs) (hBvs : Vs.blocks b = some Bvs)
    (hh : HeldRel K M (getBytes Bs off c.size) (getBytes Bvs off c.size))
    (h₁ : compoundLhs n = some l) (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : M.Resolve (M.norm p) c.size al b off)
    (hf : rfragOK (.op n ty [.loc p f₁, .val y f₂]) = true)
    (hub : RedUB X (.op n ty [.loc p f₁, .val y f₂]) Ms) :
    RedUB X (.op n ty [.loc pv f₁, .val yv f₂]) Vs := by
  have hE : ERel K M (.op n ty [.loc p f₁, .val y f₂]) (.op n ty [.loc pv f₁, .val yv f₂]) :=
    .op _ _ (.cons (.loc _ hp) (.cons hy .nil))
  have hnode : NodeOK n = true := nodeOK_of_frag hf
  have h₃v := hM.resolve₀ hp h₃
  cases hub with
  | placed hR hsl hst =>
    obtain ⟨M₁, V₁, Vs₁, Bs₁, Bvs₁, hRV, hRVs, hM₁, hk, hs₁, hsv₁, hb₁, hbv₁, hh₁⟩ :=
      held_reveal hM hs hsv hBs hBvs hh hR
    exact .placed hRVs (hE.redInSlice hsl) (fun ⟨_, _, h⟩ => hst
      (held_prog₂ hM₁ (hp.mono hk) (hy.pkeep hk.pkeep) hs₁ hsv₁ hb₁ hbv₁ hh₁ h₁ h₂
        ⟨V, _, _, by rw [revealMore_norm hRV]; exact h₃v⟩ hf h))
  | @picked _ _ m₀ b' off' xs m₁ hR hrp hpk hsl hst =>
    obtain ⟨M₀, V₀, Vs₀, Bs₀, Bvs₀, hRV, hRVs, hM₀, hk, hs₀, hsv₀, hb₀, hbv₀, hh₀⟩ :=
      held_reveal hM hs hsv hBs hBvs hh hR
    obtain ⟨t, q, c', al', ht, hacc, hpc, hsz, hres⟩ := hrp
    rw [held_readTarget h₁ hnode] at ht
    cases ht
    rw [h₂] at hacc; cases hacc
    have hres₀ := hs₀.symm.resolve hres
    rw [hs₀.norm] at hres₀
    have hloc := hres
    rw [revealMore_norm hR, hs.norm] at hloc
    obtain ⟨rfl, rfl⟩ := resolve_loc_det h₃ hloc
    have hres₀v := hsv₀.resolve (hM₀.resolve₀ (hp.mono hk) hres₀)
    rw [← hsv₀.norm] at hres₀v
    cases hpk with
    | mk hb ha hrl hu =>
      rw [hb₀] at hb; cases hb
      have hmeta := hM₀.held_meta hs₀ hsv₀ hb₀ hbv₀
      obtain ⟨hs₁, hsv₁, hh₁⟩ := held_pick hs₀ hsv₀ hb₀ hbv₀ hh₀ hsz.symm hu
      obtain ⟨i, hi, hiu⟩ := hu
      have hpv : PickAt Vs₀ b off xs (Vs₀.update b (setBytes Bvs₀ off (fillUndef (getBytes Bvs₀ off xs.length) xs))) := by
        refine .mk hbv₀ ?_ ?_ ⟨i, hi, (hh₀.undef_iff (by omega)).mp hiu⟩
        · rw [hmeta]; exact ha
        · rw [hmeta]; exact hrl
      exact .picked hRVs ⟨l.ty, pv, c, al, held_readTarget h₁ hnode, h₂, hpc, hsz, hres₀v⟩ hpv (hE.redInSlice hsl)
        (fun ⟨_, _, h⟩ => hst (held_prog₂ hM₀ (hp.mono hk) (hy.pkeep hk.pkeep) hs₁ hsv₁ update_self_blocks
          update_self_blocks hh₁ h₁ h₂ ⟨V, _, _, by rw [revealMore_norm hRV]; exact h₃v⟩ hf h))
  | nullptrAccess =>
    cases n <;> simp_all [compoundLhs, NullptrRedex]
  | bitField _ hb _ =>
    rw [bfRedex_not_frag hb] at hf; cases hf
  | volBitField _ _ _ _ _ hb =>
    rw [bfRedex_not_frag hb] at hf; cases hf
  | volVa hv _ _ _ _ =>
    rw [vaAccessed_not_frag hv] at hf; cases hf
  | fcompoundBack _ _ _ _ _ h₆ _ _ =>
    simp only [NodeOK, Bool.and_eq_true] at hnode
    rw [arithFltOf_int (by simp_all)] at h₆; cases h₆
  | volObj ha hvol hent hacc hr hb hvt hsl =>
    obtain ⟨qv, ha', hq⟩ := erel_accessed hE hf ha
    have hr' := hs.symm.resolve hr
    rw [hs.norm] at hr'
    obtain ⟨B, cs, hB, rfl⟩ := hs.blocks_some' hb
    obtain ⟨cv, hv, -⟩ := hM.blocks_some hB
    obtain ⟨cv', hv', -⟩ := hsv.blocks_some hv
    have hrv := hsv.resolve (hM.resolve₀ hq hr')
    rw [← hsv.norm] at hrv
    exact .volObj ha' hvol (fun he => hent (erel_entryRead hE he)) hacc hrv hv' hvt
      (hsl.imp hE.redInSlice hE.nullptrRedex)
  | volAgg ha hvol hvin hcomp hsz hal hr hlay hb hvt =>
    obtain ⟨qv, ha', hq⟩ := erel_accessed hE hf ha
    have hr' := hs.symm.resolve hr
    rw [hs.norm] at hr'
    obtain ⟨B, cs, hB, rfl⟩ := hs.blocks_some' hb
    obtain ⟨cv, hv, -⟩ := hM.blocks_some hB
    obtain ⟨cv', hv', -⟩ := hsv.blocks_some hv
    have hrv := hsv.resolve (hM.resolve₀ hq hr')
    rw [← hsv.norm] at hrv
    refine .volAgg ha' hvol hvin hcomp hsz hal hrv (fun l' q' ty' kids e => ?_) hv' hvt
    cases e
    exact hlay _ _ _ _ rfl
  | _ => first
    | (simp_all [compoundLhs]; done)
    | (simp_all [RExpr.done]; done)

theorem RedUBSim.held {n ty p f₁ y f₂ bs m l c al b off blk}
    (h₁ : compoundLhs n = some l)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₃ : m.Resolve (m.norm p) c.size al b off)
    (h₄ : m.blocks b = some blk)
    (hub : RedUB X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)))
    (hheld : bs.length = c.size) :
    RedUBSim K X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m := by
  intro V rv hM hE hf
  cases hE with
  | op _ _ hs => cases hs with
    | cons h₁' hs => cases hs with
      | cons h₂' hs => cases hs with
        | cons h₃' hs =>
          cases hs
          cases h₁' with
          | @loc _ pv _ hp =>
            obtain ⟨yv, rfl, hy⟩ := erel_val_inv h₂'
            obtain ⟨g, rfl, hg⟩ := erel_val_inv h₃'
            obtain ⟨bsv, rfl, hh⟩ := erel_agg hg
            obtain ⟨cs, hbv, -, -⟩ := hM.blocks_some h₄
            have hlv : bsv.length = c.size := by rw [hh.bytes.length]; exact hheld
            have hs : SDiff b off c.size m (m.update b (Mem.setBytes blk off bs)) :=
              (SDiff.refl m).update_right h₄ _ (fun j hj => setBytes_out_range hheld hj)
            have hsv : SDiff b off c.size V (V.update b (Mem.setBytes { blk with contents := cs } off bsv)) :=
              (SDiff.refl V).update_right hbv _ (fun j hj => setBytes_out_range hlv hj)
            have eb : getBytes (Mem.setBytes blk off bs) off c.size = bs := by
              rw [← hheld]; exact getBytes_setBytes_self
            have ebv : getBytes (Mem.setBytes { blk with contents := cs } off bsv) off c.size = bsv := by
              rw [← hlv]; exact getBytes_setBytes_self
            have hh' : HeldRel K m (getBytes (Mem.setBytes blk off bs) off c.size)
                (getBytes (Mem.setBytes { blk with contents := cs } off bsv) off c.size) := by
              rw [eb, ebv]; exact hh
            have hf' : rfragOK (.op n ty [.loc p f₁, .val y f₂]) = true := by
              simpa [rfragOK, rfragList] using hf
            exact .held h₁ h₂ (hM.resolve₀ hp h₃) hbv
              (held_ub hM hp hy hs hsv update_self_blocks update_self_blocks hh' h₁ h₂ h₃ hf' hub)

theorem RedUBSim.litStoreUB {x steps rest ty fp v hfp hs m b lv path e off sty c al}
    (h₁ : X.act.locals x = some b)
    (h₂ : X.act.localVar x = some lv)
    (h₃ : steps.toList = .store path e :: rest)
    (h₄ : subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty))
    (h₅ : accessOf X.L.target (X.L.enums X.act.unit) sty = some (c, al))
    (h₆ : sty.quals.volatile = false)
    (h₇ : (¬ ∃ m', m.Initialise c al (.blk b off .whole) v b off m'))
    (h₈ : LitSlots x ty hs) :
    RedUBSim K X (.op (.compoundLit x steps) ty (.val .void fp :: .val v hfp :: hs)) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.litStoreBFUB {x steps rest ty fp v hfp hs m b lv path e off bf}
    (h₁ : X.act.locals x = some b)
    (h₂ : X.act.localVar x = some lv)
    (h₃ : steps.toList = .store path e :: rest)
    (h₄ : bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf))
    (h₅ : (¬ ∃ z m', v = .int z ∧ BFInit m b off bf ∧ (bfFromFloat e = true → bfWrap bf z = z) ∧ m.BFWrite bf b off z m'))
    (h₆ : (bfIndetVal v = true → ¬ ∃ z m', BFInit m b off bf ∧ bfWrap bf z = z ∧ m.BFWrite bf b off z m'))
    (h₇ : LitSlots x ty hs) :
    RedUBSim K X (.op (.compoundLit x steps) ty (.val .void fp :: .val v hfp :: hs)) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.litZeroBFUB {x steps rest ty fp h hs m b lv path off bf}
    (h₁ : X.act.locals x = some b)
    (h₂ : X.act.localVar x = some lv)
    (h₃ : steps.toList = .zero path :: rest)
    (h₄ : bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf))
    (h₅ : BFInit m b off bf)
    (h₆ : (∀ blk, m.blocks b = some blk → m.FragsInBlock (bfKept bf 0 (Mem.bfBytes blk bf off))))
    (h₇ : (¬ ∃ m', m.BFWrite bf b off 0 m'))
    (h₈ : LitSlots x ty hs) :
    RedUBSim K X (.op (.compoundLit x steps) ty (.val .void fp :: h :: hs)) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.sqrtOperand {args nm fe ty v fp m}
    (h₁ : (∀ a, v ≠ .f64 a)) :
    RedUBSim K X (.op (.builtin .sqrt args nm fe) ty [.val v fp]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.volObj {r m p t e c al b off blk}
    (h₁ : accessed r = some (p, t, e))
    (h₂ : t.quals.volatile = false)
    (h₃ : ¬ EntryRead X r)
    (h₄ : volAccessOf X.L.target (X.L.enums X.act.unit) t = some (c, al))
    (h₅ : m.Resolve (m.norm p) c.size al b off)
    (h₆ : m.blocks b = some blk)
    (h₇ : VolTouch X e blk off c.size (fun _ => 255))
    (h₈ : (RedInSlice X.L.target (X.L.enums X.act.unit) r ∨ NullptrRedex r)) :
    RedUBSim K X r m := by
  intro V rv hM hE hf
  obtain ⟨pv, ha, hp⟩ := erel_accessed hE hf h₁
  obtain ⟨cs, hv, -⟩ := hM.blocks_some h₆
  exact .volObj ha h₂ (fun he => h₃ (erel_entryRead hE he)) h₄ (hM.resolve₀ hp h₅) hv h₇
    (h₈.imp hE.redInSlice hE.nullptrRedex)

theorem RedUBSim.volCopy {args nm fe ty d s n fd fs fn m q a b off blk}
    (h₁ : 0 < n.toNat)
    (h₂ : (q = d ∧ a = args.toList[0]? ∨ q = s ∧ a = args.toList[1]?))
    (h₃ : m.Resolve (m.norm q) n.toNat 1 b off)
    (h₄ : m.blocks b = some blk)
    (h₅ : VolTouch X (a.bind addrObj) blk off n.toNat (fun _ => 255)) :
    RedUBSim K X (.op (.builtin .memcpy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.volBitField {r m x c i bty p bf b o blk}
    (h₁ : bfAccessed r = some (x, c, i, bty, p))
    (h₂ : bty.quals.volatile = false)
    (h₃ : BFAt (X.L.comps X.act.unit) m c i p bf b o)
    (h₄ : m.blocks b = some blk)
    (h₅ : BFTouch X x c i blk bf o)
    (h₆ : BFRedex X.L.target (X.L.enums X.act.unit) r) :
    RedUBSim K X r m := by
  intro _ _ _ _ hf
  rw [bfRedex_not_frag h₆] at hf; cases hf

theorem RedUBSim.volVa {r m p a b off blk}
    (h₁ : (p, a) ∈ vaAccessed r)
    (h₂ : m.Resolve (m.norm p) vaListSize 8 b off)
    (h₃ : m.blocks b = some blk)
    (h₄ : VolTouch X (a.bind addrObj) blk off vaListSize (fun _ => 255))
    (h₅ : RedInSlice X.L.target (X.L.enums X.act.unit) r) :
    RedUBSim K X r m := by
  intro _ _ _ _ hf
  rw [vaAccessed_not_frag h₁] at hf; cases hf

theorem RedUBSim.volVaArg {ap ty p fp m m₁ c bq oq m₂ blk}
    (h₁ : Mem.RevealMore m m₁)
    (h₂ : VaArgLoad X m₁ p ty c bq oq m₂)
    (h₃ : m₂.blocks bq = some blk)
    (h₄ : VolTouch X none blk oq c.size (fun _ => 255))
    (h₅ : RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.vaArg ap) ty [.val (.ptr p) fp])) :
    RedUBSim K X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.vaArgBad {ap ty p fp m m₁ Ck}
    (h₁ : Mem.RevealMore m m₁)
    (h₂ : VaArgRead X m₁ p ty Ck)
    (h₃ : ¬ Ck)
    (h₄ : RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.vaArg ap) ty [.val (.ptr p) fp])) :
    RedUBSim K X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m := by
  intro _ _ _ _ hf
  simp [rfragOK, rfragList, NodeOK', NodeOK, ConvOK] at hf

theorem RedUBSim.volAgg {r m p t e c n al b off blk}
    (h₁ : accessed r = some (p, t, e))
    (h₂ : t.quals.volatile = false)
    (h₃ : ¬ VolIn (X.L.comps X.act.unit) t)
    (h₄ : t.ty = .composite c)
    (h₅ : objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some n)
    (h₆ : objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some al)
    (h₇ : m.Resolve (m.norm p) n al b off)
    (h₈ : (∀ l q ty kids, r = .op (.assign l q) ty kids → LaidOut X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty))
    (h₉ : m.blocks b = some blk)
    (h₁₀ : VolTouchAgg X e blk off n) :
    RedUBSim K X r m := by
  intro V rv hM hE hf
  obtain ⟨pv, ha, hp⟩ := erel_accessed hE hf h₁
  obtain ⟨cs, hv, -⟩ := hM.blocks_some h₉
  refine .volAgg ha h₂ h₃ h₄ h₅ h₆ (hM.resolve₀ hp h₇) (fun l q ty kids e => ?_) hv h₁₀
  subst e
  obtain ⟨ks, rfl⟩ := erel_op_inv' hE
  exact h₈ l q ty ks rfl

theorem RedUBSim.earlyVolObj {n ty p f₁ r m l c al b off blk x}
    (h₁ : compoundLhs n = some l)
    (h₂ : l.ty.quals.volatile = false)
    (h₃ : volAccessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₄ : NodeInSlice X.L.target (X.L.enums X.act.unit) n ty)
    (h₅ : r.done = none)
    (h₆ : r.earlyOk false = true)
    (h₇ : m.Load c al p b off m x)
    (h₈ : m.blocks b = some blk)
    (h₉ : (heldBytes c (Mem.getBytes blk off c.size)).isSome)
    (h₁₀ : VolTouch X (some l) blk off c.size (fun _ => 255)) :
    RedUBSim K X (.op n ty [.loc p f₁, r]) m := by
  intro V rv hM hE hf
  obtain ⟨pv, rv', rfl, hp, hr⟩ := erel_loc_kid hE
  obtain ⟨cs, hbv, -, hw⟩ := hM.blocks_some h₈
  have hfr : rfragOK r = true := by
    simp only [rfragOK, rfragList, Bool.and_eq_true, Bool.and_true] at hf; exact hf.2.2
  obtain ⟨xv, hl⟩ := hM.load_same hp h₇
  exact .earlyVolObj h₁ h₂ h₃ h₄ (by rw [hr.done]; exact h₅) (by rw [ERel.earlyOk_eq false hr hfr]; exact h₆)
    hl hbv (heldBytes_view hw (h₇.readable h₈) h₉) h₁₀

theorem RedUBSim.earlyRead {n ty p f₁ r m m₁ l c al}
    (h₁ : compoundLhs n = some l)
    (h₂ : l.ty.quals.volatile = false)
    (h₃ : accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al))
    (h₄ : NodeInSlice X.L.target (X.L.enums X.act.unit) n ty)
    (h₅ : r.done = none)
    (h₆ : r.earlyOk false = true)
    (h₇ : Mem.RevealMore m m₁)
    (h₈ : (¬ ∃ b off m₂ x, m₁.Load c al p b off m₂ x)) :
    RedUBSim K X (.op n ty [.loc p f₁, r]) m := by
  intro V rv hM hE hf
  obtain ⟨pv, rv', rfl, hp, hr⟩ := erel_loc_kid hE
  have hfr : rfragOK r = true := by
    simp only [rfragOK, rfragList, Bool.and_eq_true, Bool.and_true] at hf; exact hf.2.2
  obtain ⟨V₁, hR, hM₁, hk⟩ := hM.revealMore h₇
  refine .earlyRead h₁ h₂ h₃ h₄ (by rw [hr.done]; exact h₅) (by rw [ERel.earlyOk_eq false hr hfr]; exact h₆) hR ?_
  rintro ⟨b, off, V₂, xv, hl⟩
  obtain ⟨-, M₂, x, -, hl', -⟩ := hM₁.load' (plIff K) (hp.mono hk) hl
  exact h₈ ⟨b, off, M₂, x, hl'⟩

theorem RedUBSim.picked {r m m₀ b off xs m₁}
    (h₁ : Mem.RevealMore m m₀)
    (h₂ : RedReadsPick X.L.target (X.L.enums X.act.unit) m₀ r b off xs.length)
    (h₃ : Mem.PickAt m₀ b off xs m₁)
    (h₄ : RedInSlice X.L.target (X.L.enums X.act.unit) r)
    (h₅ : (¬ ∃ r' m', Red X r m₁ r' m'))
    (hprog : ∀ rv V rv' V', Red X rv V rv' V' → RedProg K X rv V) :
    RedUBSim K X r m := by
  intro V rv hM hE hf
  obtain ⟨V₀, hR, hM₀, hk₀⟩ := hM.revealMore h₁
  have hE₀ := hE.pkeep hk₀.pkeep
  obtain ⟨t, p, c, al, ht, hacc, hpk, hsz, hres⟩ := h₂
  obtain ⟨pv, ht', hp⟩ := erel_readTarget hE₀ hf ht
  obtain ⟨V₁, hpv, hM₁, hk₁⟩ := hM₀.pickAt h₃
  exact .picked hR ⟨t, pv, c, al, ht', hacc, hpk, hsz, hM₀.resolve₀ hp hres⟩ hpv (hE.redInSlice h₄)
    (fun ⟨_, _, hst⟩ => h₅ (hprog _ _ _ _ hst m₁ r hM₁ (hE₀.pkeep hk₁.pkeep) hf))

end

end VerifiedCC.Logic.VCG
