/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbState

/-!
# The value, arithmetic, comparison and sequencing rules, real against view

`RedSim` and `RedProg` for the `Red` rules of values, integer arithmetic
and comparisons, pointer comparison, arithmetic and difference, value
conversions and the sequencing operators, and `RedUBSim` for the `RedUB`
rules that can fire on a redex of the fragment (`rfragOK`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {K : List Nat} {M V : Mem}

/-! ### Values -/

theorem nf_int (z : Int) : NoFragVal (.int z) :=
  NoFragVal.of_ne (by simp) (by simp) (by simp)

theorem vrel_int_self (z : Int) : VRel K M (.int z) (.int z) := .inl ⟨rfl, nf_int z⟩

theorem vrel_int {a : Int} {vv : Val} (h : VRel K M (.int a) vv) : vv = .int a := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, e, -⟩
  · rfl
  · cases e

theorem vrel_int' {a : Int} {v : Val} (h : VRel K M v (.int a)) : v = .int a := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, -, e, -⟩
  · rfl
  · cases e

theorem vrel_ptr {p : Ptr} {vv : Val} (h : VRel K M (.ptr p) vv) : ∃ pv, vv = .ptr pv ∧ PRel K M p pv := by
  rcases h with ⟨rfl, hn⟩ | ⟨q, qv, e, rfl, hq⟩
  · exact absurd rfl (hn.1 p)
  · cases e; exact ⟨_, rfl, hq⟩

theorem vrel_ptr' {pv : Ptr} {v : Val} (h : VRel K M v (.ptr pv)) : ∃ p, v = .ptr p ∧ PRel K M p pv := by
  rcases h with ⟨rfl, hn⟩ | ⟨q, qv, rfl, e, hq⟩
  · exact absurd rfl (hn.1 pv)
  · cases e; exact ⟨_, rfl, hq⟩

theorem vrel_addr_self (a : BitVec 64) : VRel K M (.ptr (.addr a)) (.ptr (.addr a)) :=
  .inr ⟨_, _, rfl, rfl, .inl ⟨rfl, notK_addr a⟩⟩

theorem prel_addr {a : BitVec 64} {pv : Ptr} (h : PRel K M (.addr a) pv) : pv = .addr a := by
  rcases h with ⟨rfl, -⟩ | ⟨_, _, _, _, e, -⟩
  · rfl
  · cases e

theorem prel_addr' {a : BitVec 64} {p : Ptr} (h : PRel K M p (.addr a)) : p = .addr a := by
  rcases h with ⟨rfl, -⟩ | ⟨_, _, _, _, -, -, -, e⟩
  · rfl
  · cases e

/-- A `nullptr_t` value is the view's. -/
theorem vrel_null {x xv : Val} (hn : NullVal x) (h : VRel K M x xv) : xv = x := by
  unfold NullVal at hn
  split at hn
  · exact vrel_int h
  · obtain ⟨pv, rfl, hp⟩ := vrel_ptr h; rw [prel_addr hp]
  · exact hn.elim

theorem vrel_null' {x xv : Val} (hn : NullVal xv) (h : VRel K M x xv) : x = xv := by
  unfold NullVal at hn
  split at hn
  · exact vrel_int' h
  · obtain ⟨p, rfl, hp⟩ := vrel_ptr' h; rw [prel_addr' hp]
  · exact hn.elim

theorem nullVal_not_agg {v : Val} (h : NullVal v) : ∀ bs, v ≠ .agg bs := by
  rintro bs rfl; exact h

/-- The truth value of a value that is no pointer reads no memory. -/
theorem truth_nonptr {v : Val} (hp : ∀ p, v ≠ .ptr p) (m m' : Mem) : truth m v = truth m' v := by
  cases v with
  | ptr p => exact absurd rfl (hp p)
  | _ => rfl

/-- **The truth value, real to view**, given that the view's has one. -/
theorem truth_sim (h : MRel K M V) {v vv : Val} (hv : VRel K M v vv) {t : Bool} (ht : truth M v = some t)
    (hex : ∃ t', truth V vv = some t') : truth V vv = some t := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · rw [truth_nonptr hn.1 V M]; exact ht
  · obtain ⟨t', ht'⟩ := hex
    simp only [truth] at ht ht' ⊢
    rw [← h.ptrTruth_norm hp (by rw [ht']; simp)]; exact ht

/-- **The truth value, view to real**. -/
theorem truth_prog (h : MRel K M V) {v vv : Val} (hv : VRel K M v vv) {t : Bool} (ht : truth V vv = some t) :
    truth M v = some t := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · rw [truth_nonptr hn.1 M V]; exact ht
  · simp only [truth] at ht ⊢
    rw [h.ptrTruth_norm hp (by rw [ht]; simp)]; exact ht

/-! ### Related redexes -/

theorem ERel.done {e ev : RExpr} (h : ERel K M e ev) : ev.done = e.done := by
  cases h <;> rfl

/-- A value against the view's, as `ERel` relates them: related, or
held bytes (`ERel.held`). -/
theorem erel_val {v vv : Val} {fp fp' : Footprint} (h : ERel K M (.val v fp) (.val vv fp')) :
    fp' = fp ∧ (VRel K M v vv ∨ ∃ bs bsv, v = .agg bs ∧ vv = .agg bsv ∧ StoreBytes K M bs bsv) := by
  cases h with
  | val _ hv => exact ⟨rfl, .inl hv⟩
  | held _ hs => exact ⟨rfl, .inr ⟨_, _, rfl, rfl, hs⟩⟩

theorem erel_val_vrel {v vv : Val} {fp fp' : Footprint} (h : ERel K M (.val v fp) (.val vv fp'))
    (hna : ∀ bs, v ≠ .agg bs) : VRel K M v vv := by
  rcases (erel_val h).2 with h | ⟨bs, -, rfl, -, -⟩
  · exact h
  · exact absurd rfl (hna bs)

theorem erel_val_vrel' {v vv : Val} {fp fp' : Footprint} (h : ERel K M (.val v fp) (.val vv fp'))
    (hna : ∀ bs, vv ≠ .agg bs) : VRel K M v vv := by
  rcases (erel_val h).2 with h | ⟨-, bsv, -, rfl, -⟩
  · exact h
  · exact absurd rfl (hna bsv)

/-- Related values with another footprint. -/
theorem ERel.val_fp {v vv : Val} {fp : Footprint} (h : ERel K M (.val v fp) (.val vv fp)) (g : Footprint) :
    ERel K M (.val v g) (.val vv g) := by
  cases h with
  | val _ hv => exact .val g hv
  | held _ hs => exact .held g hs

theorem erel_val_inv {v : Val} {fp : Footprint} {e : RExpr} (h : ERel K M (.val v fp) e) :
    ∃ vv, e = .val vv fp ∧ ERel K M (.val v fp) (.val vv fp) := by
  cases h with
  | val _ hv => exact ⟨_, rfl, .val _ hv⟩
  | held _ hs => exact ⟨_, rfl, .held _ hs⟩

theorem erel_val_inv' {vv : Val} {fp : Footprint} {e : RExpr} (h : ERel K M e (.val vv fp)) :
    ∃ v, e = .val v fp ∧ ERel K M (.val v fp) (.val vv fp) := by
  cases h with
  | val _ hv => exact ⟨_, rfl, .val _ hv⟩
  | held _ hs => exact ⟨_, rfl, .held _ hs⟩

theorem erel_op1 {n : ExprNode} {ty : QualType} {v : Val} {fp : Footprint} {rv : RExpr}
    (h : ERel K M (.op n ty [.val v fp]) rv) :
    ∃ vv, rv = .op n ty [.val vv fp] ∧ ERel K M (.val v fp) (.val vv fp) := by
  cases h with
  | op _ _ hs =>
    cases hs with
    | cons h₁ h₂ =>
      cases h₂
      obtain ⟨vv, rfl, h⟩ := erel_val_inv h₁
      exact ⟨_, rfl, h⟩

theorem erel_op1' {n : ExprNode} {ty : QualType} {vv : Val} {fp : Footprint} {r : RExpr}
    (h : ERel K M r (.op n ty [.val vv fp])) :
    ∃ v, r = .op n ty [.val v fp] ∧ ERel K M (.val v fp) (.val vv fp) := by
  cases h with
  | op _ _ hs =>
    cases hs with
    | cons h₁ h₂ =>
      cases h₂
      obtain ⟨v, rfl, h⟩ := erel_val_inv' h₁
      exact ⟨_, rfl, h⟩

theorem erel_op2 {n : ExprNode} {ty : QualType} {x y : Val} {f₁ f₂ : Footprint} {rv : RExpr}
    (h : ERel K M (.op n ty [.val x f₁, .val y f₂]) rv) :
    ∃ xv yv, rv = .op n ty [.val xv f₁, .val yv f₂] ∧ ERel K M (.val x f₁) (.val xv f₁) ∧
      ERel K M (.val y f₂) (.val yv f₂) := by
  cases h with
  | op _ _ hs =>
    cases hs with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨xv, rfl, hx⟩ := erel_val_inv h₁
        obtain ⟨yv, rfl, hy⟩ := erel_val_inv h₃
        exact ⟨_, _, rfl, hx, hy⟩

theorem erel_op2' {n : ExprNode} {ty : QualType} {xv yv : Val} {f₁ f₂ : Footprint} {r : RExpr}
    (h : ERel K M r (.op n ty [.val xv f₁, .val yv f₂])) :
    ∃ x y, r = .op n ty [.val x f₁, .val y f₂] ∧ ERel K M (.val x f₁) (.val xv f₁) ∧
      ERel K M (.val y f₂) (.val yv f₂) := by
  cases h with
  | op _ _ hs =>
    cases hs with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ =>
        cases h₄
        obtain ⟨x, rfl, hx⟩ := erel_val_inv' h₁
        obtain ⟨y, rfl, hy⟩ := erel_val_inv' h₃
        exact ⟨_, _, rfl, hx, hy⟩

theorem erel_seqd_val {n : ExprNode} {ty : QualType} {fp fp' : Footprint} {v : Val} {rv : RExpr}
    (h : ERel K M (.seqd n ty fp (.val v fp')) rv) :
    ∃ vv, rv = .seqd n ty fp (.val vv fp') ∧ ERel K M (.val v fp') (.val vv fp') := by
  cases h with
  | seqd _ _ _ h =>
    obtain ⟨vv, rfl, h⟩ := erel_val_inv h
    exact ⟨_, rfl, h⟩

theorem erel_seqd_val' {n : ExprNode} {ty : QualType} {fp fp' : Footprint} {vv : Val} {r : RExpr}
    (h : ERel K M r (.seqd n ty fp (.val vv fp'))) :
    ∃ v, r = .seqd n ty fp (.val v fp') ∧ ERel K M (.val v fp') (.val vv fp') := by
  cases h with
  | seqd _ _ _ h =>
    obtain ⟨v, rfl, h⟩ := erel_val_inv' h
    exact ⟨_, rfl, h⟩

/-- A truth value is of no held bytes. -/
theorem truth_not_agg {m : Mem} {v : Val} {t : Bool} (h : truth m v = some t) : ∀ bs, v ≠ .agg bs := by
  rintro bs rfl; simp [truth] at h

theorem no_pend1 {v : Val} {fp : Footprint} {i : Nat} {st : PendStore} {k : RExpr} :
    ([.val v fp] : List RExpr)[i]? ≠ some (.pend st k) := by
  cases i <;> simp

theorem no_pend2 {x y : Val} {f₁ f₂ : Footprint} {i : Nat} {st : PendStore} {k : RExpr} :
    ([.val x f₁, .val y f₂] : List RExpr)[i]? ≠ some (.pend st k) := by
  rcases i with _ | _ | i <;> simp

theorem erel_int (z : Int) (fp : Footprint) : ERel K M (.val (.int z) fp) (.val (.int z) fp) :=
  .val fp (vrel_int_self z)

end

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

/-! ### Value conversions -/

section
variable {K : List Nat} {M V : Mem}

theorem Adj.aliveB₂ {b₁ b₂ : BlockId} (h : Adj M b₁ b₂) : M.aliveB b₂ = true := by
  obtain ⟨-, blk₁, blk₂, a₁, -, h₂, -, -, -, -, hl, -⟩ := h
  simp [Mem.aliveB, h₂, hl]

/-- The upper candidate starts where the lower ends, in every placement. -/
theorem Adj.pl {b₁ b₂ : BlockId} (h : Adj M b₁ b₂) {pl : BlockId → Nat} (hp : Placement M pl) :
    pl b₁ + M.blockSize b₁ = pl b₂ := by
  obtain ⟨-, blk₁, blk₂, a₁, h₁, h₂, ha₁, -, ha₂, -⟩ := h
  have e₁ := (hp.1.1 b₁ blk₁ h₁).2.2.2 a₁ ha₁
  have e₂ := (hp.1.1 b₂ blk₂ h₂).2.2.2 _ ha₂
  simp only [Mem.blockSize, h₁]; omega

/-- **Related pointers have the same truth value.** -/
theorem MRel.ptrTruth_eq (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) :
    V.ptrTruth (V.norm pv) = M.ptrTruth (M.norm p) := by
  rcases h.norm_cases hp with e | ⟨b₁, b₂, i, s, rfl, hadj, rfl, -, ⟨-, -, e⟩ | ⟨e₂, -⟩⟩
  · rw [e]; cases V.norm pv <;> simp [Mem.ptrTruth, h.aliveB]
  · rw [e]; simp [Mem.norm, Mem.ptrTruth, h.aliveB]
  · rw [hadj.aliveB₂] at e₂; cases e₂

theorem truth_eq (h : MRel K M V) {v vv : Val} (hv : VRel K M v vv) : truth V vv = truth M v := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · exact truth_nonptr hn.1 V M
  · simp only [truth]; exact h.ptrTruth_eq hp

/-- **Related pointers are aligned alike.** -/
theorem MRel.aligned_norm (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) (al : Nat) :
    Aligned M (M.norm p) al ↔ Aligned V (V.norm pv) al := by
  have hpl := h.placement_iff
  rcases h.norm_cases hp with e | ⟨b₁, b₂, i, s, rfl, hadj, rfl, -, ⟨-, -, e⟩ | ⟨-, e⟩⟩
  · rw [e]; exact aligned_iff hpl
  · have ev : V.norm (.blk b₂ 0 s) = .blk b₂ 0 s := rfl
    rw [e, ev]
    exact ⟨fun H pl hP => by simpa [locOf] using H pl ((hpl pl).mpr hP),
      fun H pl hP => by simpa [locOf] using H pl ((hpl pl).mp hP)⟩
  · have ev : V.norm (.blk b₂ 0 s) = .blk b₂ 0 s := rfl
    rw [e, ev]
    refine ⟨fun H pl hP => ?_, fun H pl hP => ?_⟩
    · have := H pl ((hpl pl).mpr hP)
      simp only [Ptr.loc, locOf] at this ⊢
      rw [hadj.pl ((hpl pl).mpr hP)] at this; simpa using this
    · have := H pl ((hpl pl).mp hP)
      simp only [Ptr.loc, locOf] at this ⊢
      rw [hadj.pl hP]; simpa using this

macro "nfv" : tactic => `(tactic| exact NoFragVal.of_ne (by simp) (by simp) (by simp))

theorem nf_fltConv {f₁ f₂ : FFmt} {a r : Val} (h : FltConv f₁ f₂ a r) : NoFragVal r := by
  cases h <;> nfv

theorem nf_intToFlt (T : Target) (k : IntKind) (f : FFmt) (v : Int) : NoFragVal (intToFlt T k f v) := by
  cases f <;> simp only [intToFlt] <;> nfv

theorem nf_wideIntToFlt (f : FFmt) (v : Int) : NoFragVal (wideIntToFlt f v) := by
  cases f <;> simp only [wideIntToFlt] <;> nfv

theorem nf_cplxOfParts {a b r : Val} (h : cplxOfParts a b = some r) : NoFragVal r := by
  unfold cplxOfParts at h
  split at h <;> cases h <;> nfv

theorem cplxRe_ptr {p : Ptr} {r : Val} (h : cplxRe (.ptr p) = some r) : False := by
  simp [cplxRe] at h

theorem fltToInt_ptr {T : Target} {k : IntKind} {f : FFmt} {p : Ptr} {r : Int}
    (h : fltToInt T k f (.ptr p) = some r) : False := by
  cases f <;> simp [fltToInt] at h

theorem fltConv_ptr {f₁ f₂ : FFmt} {p : Ptr} {r : Val} (h : FltConv f₁ f₂ (.ptr p) r) : False := by
  cases h

theorem conv_not_lvalue {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {s d : CType} {v v' : Val}
    (h : Conv T P m k s d v m' v') : k ≠ .lvalue := by
  rintro rfl
  cases h <;> simp_all

/-- A conversion of the fragment of a value that is no pointer: the
memory as it was, and the same conversion in any memory. -/
theorem conv_nonptr {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {s d : CType} {v v' : Val}
    (hk : ConvOK k = true) (hv : ∀ p, v ≠ .ptr p) (h : Conv T P m k s d v m' v') :
    m' = m ∧ ∀ n, Conv T P n k s d v n v' := by
  cases h with
  | int a b c => exact ⟨rfl, fun _ => .int a b c⟩
  | toBool ht => exact ⟨rfl, fun n => .toBool (by rw [truth_nonptr hv n m]; exact ht)⟩
  | nullInt => exact ⟨rfl, fun _ => .nullInt⟩
  | nullPtr => exact absurd rfl (hv _)
  | ptrToInt => exact absurd rfl (hv _)
  | ptrToBool => exact absurd rfl (hv _)
  | intToPtr => simp [ConvOK] at hk
  | intToFunPtr => simp [ConvOK] at hk
  | ptrToPtr => exact absurd rfl (hv _)
  | toVoid => exact ⟨rfl, fun _ => .toVoid⟩
  | intToFlt a b c d e f => exact ⟨rfl, fun _ => .intToFlt a b c d e f⟩
  | fltToInt a b c d e f g => exact ⟨rfl, fun _ => .fltToInt a b c d e f g⟩
  | fltToFlt a b c d e f => exact ⟨rfl, fun _ => .fltToFlt a b c d e f⟩
  | intToCplx a b c d e f g => exact ⟨rfl, fun _ => .intToCplx a b c d e f g⟩
  | fltToCplx a b c d e f g => exact ⟨rfl, fun _ => .fltToCplx a b c d e f g⟩
  | cplxToCplx a b c d e f g i j l => exact ⟨rfl, fun _ => .cplxToCplx a b c d e f g i j l⟩
  | cplxToFlt a b c d e f g => exact ⟨rfl, fun _ => .cplxToFlt a b c d e f g⟩
  | cplxToInt a b c d e f g i => exact ⟨rfl, fun _ => .cplxToInt a b c d e f g i⟩
  | wideToCplx a b c d e f g => exact ⟨rfl, fun _ => .wideToCplx a b c d e f g⟩
  | cplxToWide a b c d e f g => exact ⟨rfl, fun _ => .cplxToWide a b c d e f g⟩
  | castPtr => exact absurd rfl (hv _)
  | wideToFlt a b c d e f => exact ⟨rfl, fun _ => .wideToFlt a b c d e f⟩
  | fltToWide a b c d e f => exact ⟨rfl, fun _ => .fltToWide a b c d e f⟩
  | toBoolEnum a b c d e f => exact ⟨rfl, fun n => .toBoolEnum a b c d (by rw [truth_nonptr hv n m]; exact e) f⟩

/-- The result of a conversion of the fragment of a value holding no
pointer is related to itself. -/
theorem conv_vself {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {s d : CType} {v v' : Val}
    (hk : ConvOK k = true) (hv : NoFragVal v) (h : Conv T P m k s d v m' v') : VRel K M v' v' := by
  cases h with
  | int => exact vrel_int_self _
  | toBool => exact vrel_int_self _
  | nullInt => exact vrel_addr_self 0
  | nullPtr => exact absurd rfl (hv.1 _)
  | ptrToInt => exact absurd rfl (hv.1 _)
  | ptrToBool => exact absurd rfl (hv.1 _)
  | intToPtr => simp [ConvOK] at hk
  | intToFunPtr => simp [ConvOK] at hk
  | ptrToPtr => exact absurd rfl (hv.1 _)
  | toVoid => exact .inl ⟨rfl, by nfv⟩
  | intToFlt _ _ _ _ _ e => subst e; exact .inl ⟨rfl, nf_intToFlt _ _ _ _⟩
  | fltToInt => exact vrel_int_self _
  | fltToFlt _ _ _ _ _ e => exact .inl ⟨rfl, nf_fltConv e⟩
  | intToCplx _ _ _ _ _ _ e => exact .inl ⟨rfl, nf_cplxOfParts e⟩
  | fltToCplx _ _ _ _ _ _ e => exact .inl ⟨rfl, nf_cplxOfParts e⟩
  | cplxToCplx _ _ _ _ _ _ _ _ _ e => exact .inl ⟨rfl, nf_cplxOfParts e⟩
  | cplxToFlt _ _ _ _ _ _ e => exact .inl ⟨rfl, nf_fltConv e⟩
  | cplxToInt => exact vrel_int_self _
  | wideToCplx _ _ _ _ _ _ e => exact .inl ⟨rfl, nf_cplxOfParts e⟩
  | cplxToWide => exact vrel_int_self _
  | castPtr => exact absurd rfl (hv.1 _)
  | wideToFlt _ _ _ _ _ e => subst e; exact .inl ⟨rfl, nf_wideIntToFlt _ _⟩
  | fltToWide => exact vrel_int_self _
  | toBoolEnum => exact vrel_int_self _

/-- **A conversion of the fragment, real to view.** -/
theorem MRel.conv (h : MRel K M V) {T : Target} {P : Program} {M' : Mem} {k : ConvKind} {s d : CType}
    {v vv v' : Val} (hk : ConvOK k = true) (hv : VRel K M v vv) (hc : Conv T P M k s d v M' v') :
    M' = M ∧ ∃ vv', Conv T P V k s d vv V vv' ∧ VRel K M v' vv' := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · obtain ⟨rfl, hc'⟩ := conv_nonptr hk hn.1 hc
    exact ⟨rfl, _, hc' V, conv_vself hk hn hc⟩
  · cases hc with
    | toBool ht =>
      exact ⟨rfl, _, .toBool (by rw [truth_eq h (.inr ⟨_, _, rfl, rfl, hp⟩)]; exact ht), vrel_int_self _⟩
    | nullPtr => exact ⟨rfl, _, .nullPtr, .inr ⟨_, _, rfl, rfl, hp⟩⟩
    | ptrToInt => simp [ConvOK] at hk
    | ptrToBool => simp [ConvOK] at hk
    | ptrToPtr hd ha =>
      exact ⟨rfl, _, .ptrToPtr hd (ha.imp_right (Or.imp_right (h.aligned_norm hp _).mp)),
        .inr ⟨_, _, rfl, rfl, hp⟩⟩
    | toVoid => exact ⟨rfl, _, .toVoid, .inl ⟨rfl, by nfv⟩⟩
    | fltToInt _ _ _ _ _ _ e => exact (fltToInt_ptr e).elim
    | fltToFlt _ _ _ _ _ e => exact (fltConv_ptr e).elim
    | fltToCplx _ _ _ _ _ e => exact (fltConv_ptr e).elim
    | cplxToCplx _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToFlt _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToInt _ _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToWide _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | castPtr a b => exact ⟨rfl, _, .castPtr a b, .inr ⟨_, _, rfl, rfl, hp⟩⟩
    | fltToWide _ _ _ _ _ e => exact (fltToInt_ptr e).elim
    | toBoolEnum a b c d e f =>
      exact ⟨rfl, _, .toBoolEnum a b c d (by rw [truth_eq h (.inr ⟨_, _, rfl, rfl, hp⟩)]; exact e) f, vrel_int_self _⟩

/-- **A conversion of the fragment, view to real.** -/
theorem MRel.conv' (h : MRel K M V) {T : Target} {P : Program} {V' : Mem} {k : ConvKind} {s d : CType}
    {v vv vv' : Val} (hk : ConvOK k = true) (hv : VRel K M v vv) (hc : Conv T P V k s d vv V' vv') :
    ∃ v', Conv T P M k s d v M v' := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · exact ⟨_, (conv_nonptr hk hn.1 hc).2 M⟩
  · cases hc with
    | toBool ht => exact ⟨_, .toBool (by rw [← truth_eq h (.inr ⟨_, _, rfl, rfl, hp⟩)]; exact ht)⟩
    | nullPtr => exact ⟨_, .nullPtr⟩
    | ptrToInt => simp [ConvOK] at hk
    | ptrToBool => simp [ConvOK] at hk
    | ptrToPtr hd ha => exact ⟨_, .ptrToPtr hd (ha.imp_right (Or.imp_right (h.aligned_norm hp _).mpr))⟩
    | toVoid => exact ⟨_, .toVoid⟩
    | fltToInt _ _ _ _ _ _ e => exact (fltToInt_ptr e).elim
    | fltToFlt _ _ _ _ _ e => exact (fltConv_ptr e).elim
    | fltToCplx _ _ _ _ _ e => exact (fltConv_ptr e).elim
    | cplxToCplx _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToFlt _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToInt _ _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | cplxToWide _ _ _ _ _ e => exact (cplxRe_ptr e).elim
    | castPtr a b => exact ⟨_, .castPtr a b⟩
    | fltToWide _ _ _ _ _ e => exact (fltToInt_ptr e).elim
    | toBoolEnum a b c d e f =>
      exact ⟨_, .toBoolEnum a b c d (by rw [← truth_eq h (.inr ⟨_, _, rfl, rfl, hp⟩)]; exact e) f⟩

/-- The top node of a redex of the fragment is of the fragment. -/
theorem nodeOK_of_frag {n : ExprNode} {ty : QualType} {ks : List RExpr} (hf : rfragOK (.op n ty ks) = true) :
    NodeOK n = true := by
  simp only [rfragOK, NodeOK', Bool.and_eq_true] at hf; exact hf.1.1

theorem convOK_of_frag {k : ConvKind} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {ks : List RExpr}
    (hf : rfragOK (.op (.conv k e cst fe rp) ty ks) = true) (hk : k ≠ .lvalue) : ConvOK k = true := by
  have := nodeOK_of_frag hf
  cases k <;> simp_all [NodeOK, ConvOK]

/-- A conversion of held bytes is to `void`. -/
theorem conv_agg {T : Target} {P : Program} {m m' : Mem} {k : ConvKind} {s d : CType} {bs : List AByte} {v' : Val}
    (h : Conv T P m k s d (.agg bs) m' v') : m' = m ∧ v' = .void ∧ k = .toVoid := by
  cases h with
  | toBool ht => simp [truth] at ht
  | toVoid => exact ⟨rfl, rfl, rfl⟩
  | fltToInt _ _ _ _ _ _ e => cases ‹FFmt› <;> simp [fltToInt] at e
  | fltToFlt _ _ _ _ _ e => cases e
  | fltToCplx _ _ _ _ _ e => cases e
  | cplxToCplx _ _ _ _ _ e => simp [cplxRe] at e
  | cplxToFlt _ _ _ _ _ e => simp [cplxRe] at e
  | cplxToInt _ _ _ _ _ _ e => simp [cplxRe] at e
  | cplxToWide _ _ _ _ _ e => simp [cplxRe] at e
  | fltToWide _ _ _ _ _ e => cases ‹FFmt› <;> simp [fltToInt] at e
  | toBoolEnum _ _ _ _ e => simp [truth] at e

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
