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

/-! ### Pointer arithmetic and comparison -/

section
variable {K : List Nat} {M V : Mem}

theorem memKeep_observe (m : Mem) (p q : Ptr) (r : Bool) : MemKeep m (m.observe p q r) :=
  ⟨rfl, fun _ blk h => ⟨blk, h, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩

/-- **The memories after `Red.ptrAdd`**, given the view's sum. -/
theorem MRel.commitAdd (h : MRel K M V) {p pv rv : Ptr} {k : Int} (hp : PRel K M p pv)
    (hv : V.PtrAdd (V.norm pv) k rv) : MRel K (M.commitAdd p k) (V.commitAdd pv k) ∧ MemKeep M (M.commitAdd p k) := by
  unfold Mem.commitAdd
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; exact ⟨h, MemKeep.refl _⟩
  simp only [hk0, ↓reduceIte]
  refine ⟨?_, memKeep_commit M p _⟩
  rcases hp with ⟨rfl, hn⟩ | ⟨b₁, b₂, i, s, rfl, hi, -, rfl⟩
  · cases p with
    | blk => exact h
    | addr => exact h
    | amb b₁ b₂ i s => exact h.commit_out (hn _ _ _ _ rfl) _
  · have ev : V.norm (.blk b₂ 0 s) = .blk b₂ 0 s := rfl
    rw [ev] at hv
    have hpos : 0 < k := by
      cases hv with
      | blk _ _ _ _ h₁ _ => omega
    have e : V.commit (.blk b₂ 0 s) (decide (0 < k)) = V := rfl
    rw [e, decide_eq_true hpos]
    exact h.commit_K hi

/-- The relational comparisons and differences keep the related pointers,
when a real link is of classes outside `K`. -/
theorem sameObj_pkeep {p q : Ptr} {M' : Mem} {bk : BlockId} {o₁ o₂ : Nat}
    (hlink : ∀ b₁ b₂ i j s₁ s₂, M.norm p = .amb b₁ b₂ i s₁ → M.norm q = .amb b₁ b₂ j s₂ → i ≠ j →
      ¬ InK M K i ∧ ¬ InK M K j)
    (hr : M.SameObj (M.norm p) (M.norm q) M' bk o₁ o₂) : PKeep K M M' := by
  generalize M.norm p = P at hr hlink
  generalize M.norm q = Q at hr hlink
  cases hr with
  | blk => exact PKeep.refl _ _
  | ambSame => exact PKeep.refl _ _
  | ambFirst => exact (memKeep_commit _ _ _).pkeep
  | ambSecond => exact (memKeep_commit _ _ _).pkeep
  | firstAmb => exact (memKeep_commit _ _ _).pkeep
  | secondAmb => exact (memKeep_commit _ _ _).pkeep
  | ambUpLow => exact ((memKeep_commit _ _ _).trans (memKeep_commit _ _ _)).pkeep
  | ambLowUp => exact ((memKeep_commit _ _ _).trans (memKeep_commit _ _ _)).pkeep
  | ambLink hij =>
    obtain ⟨hi, hj⟩ := hlink _ _ _ _ _ _ rfl rfl hij
    exact fun x y hxy => hxy.congrK (fun z => (inK_link hi hj z).symm) rfl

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
  have hrep := h.ambRep
  have mc : ∀ {i}, ¬ InK M K i → V.choiceOf i = none → M.choiceOf i = none := fun hi hc => (h.choice _ hi) ▸ hc
  have rne : ∀ {i j}, InK M K i → ¬ InK M K j → M.ambRep i ≠ M.ambRep j := fun hi hj e => hj (inK_of_rep hi e.symm)
  cases hv with
  | blk hl =>
    have hl' := (h.isLiveObject _).mp hl
    rcases np with ⟨rfl, -⟩ | ⟨a, b, i, s, rfl, e₁, hi, -, hci, -, -⟩ <;>
      rcases nq with ⟨rfl, -⟩ | ⟨c, d, j, t, rfl, e₂, hj, -, hcj, -, -⟩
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
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨c, d, j, t, rfl, e₂, hj, -, hcj, -, -⟩
      · rw [hbs]; exact ⟨_, .ambFirst hl'⟩
      · cases e₂
        have hne := (hamb _ _ _ _ _ _ _ _ rfl rfl).2
        rw [hbs]; exact ⟨_, .ambLowUp (fun e => hne ⟨e.symm, rfl⟩) hcj (mc hi hci) (rne hj hi) hl'⟩
    · cases e₁
  | ambSecond hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vp rfl
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨c, d, j, t, rfl, e₂, hj, -, hcj, -, -⟩
      · exact ⟨_, .ambSecond hl'⟩
      · cases e₂
        obtain rfl := (hamb _ _ _ _ _ _ _ _ rfl rfl).1 rfl
        exact ⟨_, .ambLink (fun e => hi (e ▸ hj)) (mc hi hci) hcj hl'⟩
    · cases e₁
  | firstAmb hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vq rfl
    rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
    · rcases np with ⟨rfl, -⟩ | ⟨c, d, j, t, rfl, e₁, hj, -, hcj, -, -⟩
      · rw [hbs]; exact ⟨_, .firstAmb hl'⟩
      · cases e₁
        have hne := (hamb _ _ _ _ _ _ _ _ rfl rfl).2
        rw [hbs]; exact ⟨_, .ambUpLow (fun e => hne ⟨rfl, e⟩) hcj (mc hi hci) (rne hj hi) hl'⟩
    · cases e₂
  | secondAmb hl =>
    have hl' := (h.isLiveObject _).mp hl
    obtain ⟨hi, hci⟩ := vq rfl
    rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
    · rcases np with ⟨rfl, -⟩ | ⟨c, d, j, t, rfl, e₁, hj, -, hcj, -, -⟩
      · exact ⟨_, .secondAmb hl'⟩
      · cases e₁
        obtain rfl := (hamb _ _ _ _ _ _ _ _ rfl rfl).1 rfl
        exact ⟨_, .ambLink (fun e => hi (e ▸ hj)) hcj (mc hi hci) hl'⟩
    · cases e₂
  | ambSame hl =>
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · exact ⟨_, .ambSame ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁
  | ambLink hij hci hcj hl =>
    obtain ⟨hi, -⟩ := vp rfl
    obtain ⟨hj, -⟩ := vq rfl
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · exact ⟨_, .ambLink hij (mc hi hci) (mc hj hcj) ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁
  | ambUpLow hac hci hcj hr hl =>
    obtain ⟨hi, -⟩ := vp rfl
    obtain ⟨hj, -⟩ := vq rfl
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · rw [hbs]; exact ⟨_, .ambUpLow hac (mc hi hci) (mc hj hcj) (by rwa [← hrep]) ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁
  | ambLowUp hac hcj hci hr hl =>
    obtain ⟨hi, -⟩ := vp rfl
    obtain ⟨hj, -⟩ := vq rfl
    rcases np with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₁, -⟩
    · rcases nq with ⟨rfl, -⟩ | ⟨_, _, _, _, -, e₂, -⟩
      · rw [hbs]; exact ⟨_, .ambLowUp hac (mc hj hcj) (mc hi hci) (by rwa [← hrep]) ((h.isLiveObject _).mp hl)⟩
      · cases e₂
    · cases e₁

end

section
variable {K : List Nat} {X : Ctx}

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
    exact ⟨_, _, .ptrEq h₁ h₂ hv', hM.observe_norm hp hq hv r, erel_int _ _, (memKeep_observe _ _ _ _).pkeep⟩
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
    (h₂ : NoConflict [f₁, f₂]) (h₃ : m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂)
    (hlink : ∀ b₁ b₂ i j s₁ s₂, m.norm p = .amb b₁ b₂ i s₁ → m.norm q = .amb b₁ b₂ j s₂ → i ≠ j →
      ¬ InK m K i ∧ ¬ InK m K j) :
    RedSim K X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
      (.val (.int (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)) (f₁ ++ f₂)) m' := by
  intro V rv hM hE _ _ hsl
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hx (by simp))
  obtain ⟨qv, rfl, hq⟩ := vrel_ptr (erel_val_vrel hy (by simp))
  obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
  rcases view_cmpPtr hst with ⟨ho, -⟩ | ⟨-, V₀, bk₀, o₁₀, o₂₀, hv⟩
  · rcases h₁ with rfl | rfl | rfl | rfl <;> simp at ho
  · obtain ⟨V', hv', hM'⟩ := hM.sameObj_norm hp hq hlink hv h₃
    exact ⟨_, _, .ptrRel h₁ h₂ hv', hM', erel_int _ _, sameObj_pkeep hlink h₃⟩

/-- The real pointers related to the view's `p` and `q`, as memory reads
them: an ambiguity of a `K` class against another with the same upper
block has the same lower block, and none has the other's blocks swapped
(`MRel.sameObj_real`). -/
def AmbPair (K : List Nat) (V : Mem) (p q : Ptr) : Prop :=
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
    (h₅ : ty.ty = .int k) (h₆ : InRange X.L.target k (((o₁ : Int) - o₂) / sz))
    (hlink : ∀ b₁ b₂ i j s₁ s₂, m.norm p = .amb b₁ b₂ i s₁ → m.norm q = .amb b₁ b₂ j s₂ → i ≠ j →
      ¬ InK m K i ∧ ¬ InK m K j) :
    RedSim K X (.op (.ptrDiff a b sz) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
      (.val (.int (((o₁ : Int) - o₂) / sz)) (f₁ ++ f₂)) m' := by
  intro V rv hM hE _ _ hsl
  obtain ⟨xv, yv, rfl, hx, hy⟩ := erel_op2 hE
  obtain ⟨pv, rfl, hp⟩ := vrel_ptr (erel_val_vrel hx (by simp))
  obtain ⟨qv, rfl, hq⟩ := vrel_ptr (erel_val_vrel hy (by simp))
  obtain ⟨_, _, hst⟩ := hsl (by simp [RedInSlice, NodeInSlice, RExpr.done])
  cases hst with
  | ptrDiff _ hv =>
    obtain ⟨V', hv', hM'⟩ := hM.sameObj_norm hp hq hlink hv h₂
    exact ⟨_, _, .ptrDiff h₁ hv' h₃ h₄ h₅ h₆, hM', erel_int _ _, sameObj_pkeep hlink h₂⟩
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
    exact ⟨_, _, .ptrAdd h₁ hv, hM', .val _ (.inr ⟨_, _, rfl, rfl, hr.mono hk⟩), hk.pkeep⟩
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

end VerifiedCC.Logic.VCG
