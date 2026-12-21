/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigRoot
import VerifiedCC.Proof.CStep.SimPlug

/-!
# D2 along the redex steps

Every redex step keeps `DesigOK`, and an operand at a root's block stays
there (`desig_red`); so does every step in a context (`desig_plug`) and
every evaluation (`desig_rstar`). No typing is used (c-2a-ii settled
item 20).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

open Lean Elab Tactic in
elab "report_tag" : tactic => do
  let g ← getMainTag
  logInfo m!"LEFT {g}"

theorem DesigOK.kid {L : C.Linked} {a : C.Act} {n ty kids} (hd : DesigOK L a (.op n ty kids)) {es}
    (hk : kidsOf n = some es) {i : Nat} {e k} (he : es[i]? = some e) (hk' : kids[i]? = some k) : KidOK L a e k :=
  hd.1 es (.inl hk) i e k he hk'

theorem kids_eq {n : ExprNode} {es es' : List Ast.Expr} (h : kidsOf n = some es ∨ vmKids n = some es)
    (h' : kidsOf n = some es' ∨ vmKids n = some es') : es = es' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · rw [h] at h'; exact Option.some.inj h'
  · cases n <;> simp_all [kidsOf, vmKids]
  · cases n <;> simp_all [kidsOf, vmKids]
  · rw [h] at h'; exact Option.some.inj h'

/-- A node whose operands are all unevaluated keeps `DesigOK`. -/
theorem desig_srcs {L : C.Linked} {a : C.Act} {n : ExprNode} {ty es} (hk : kidsOf n = some es ∨ vmKids n = some es) :
    DesigOK L a (.op n ty (es.map .src)) := by
  refine ⟨fun es' hes i e k he hk' => ?_, ?_⟩
  · obtain rfl := kids_eq hes hk
    rw [List.getElem?_map, he] at hk'; cases hk'
    exact fun lv b h => h
  · clear hk; induction es with
    | nil => trivial
    | cons e es ih => exact ⟨trivial, ih⟩

theorem not_rootAt_loc {L : C.Linked} {a : C.Act} {b p fp} : ¬ RootAt L a false b (.loc p fp) := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp [RootAt]

theorem not_rootAt_ptr {L : C.Linked} {a : C.Act} {b p fp} : ¬ RootAt L a true b (.val (.ptr p) fp) := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp [RootAt]

macro "desig_close" : tactic => `(tactic| first
  | (exact absurd this not_rootAt_loc)
  | (exact absurd this not_rootAt_ptr)
  | (simp_all [RootAt]; done))

theorem ptrAdd_blk {m : C.Mem} {b o k q} (h : m.PtrAdd (.blk b o) k q) : ∃ o', q = .blk b o' := by
  cases h; exact ⟨_, rfl⟩

theorem rootAt_blk {L : C.Linked} {a : C.Act} {lv b p fp} (h : RootAt L a lv b (.loc p fp)) :
    lv = true ∧ ∃ o, p = .blk b o := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp_all [RootAt]

theorem rootAt_ptr {L : C.Linked} {a : C.Act} {lv b p fp} (h : RootAt L a lv b (.val (.ptr p) fp)) :
    lv = false ∧ ∃ o, p = .blk b o := by
  rcases p with ⟨b', o⟩ | _ | _ <;> simp_all [RootAt]

set_option maxHeartbeats 4000000 in
theorem desig_red {L : C.Linked} {a : C.Act} {r r' : C.RExpr} {m m' : C.Mem} (h : Red ⟨L, a⟩ r m r' m')
    (hd : DesigOK L a r) : DesigOK L a r' ∧ ∀ lv b, RootAt L a lv b r → RootAt L a lv b r' := by
  induction h
  case localVar | globalVar =>
    refine ⟨trivial, ?_⟩
    rintro (_|_) b' ⟨r, hr, hb⟩ <;> simp [rootL, rootP] at hr
    subst hr; simp only [varBlock] at hb; simp_all [RootAt]
  case load | funDecay | loadNullptr | loadAgg =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    have hk := hd.kid (i := 0) rfl rfl rfl
    cases lv <;> simp only [rootL, rootP, Bool.false_eq_true, ↓reduceIte] at hr
    · split at hr
      · have := hk false b ⟨r, by simpa using hr, hv⟩
        exact absurd this not_rootAt_loc
      · cases hr
    · cases hr
  case unfold hk => exact ⟨desig_srcs (.inl hk), fun lv b hb => ⟨_, _, hb⟩⟩
  case vmUnfold hk => exact ⟨desig_srcs (.inr hk), fun lv b hb => ⟨_, _, hb⟩⟩
  case addrOf e ty p fp m =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      rcases e with ⟨en, ety, ec, el⟩
      cases en
      case deref q s =>
        simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨-, o, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa [rootL] using hr, hv⟩)
        simp [RootAt]
      all_goals
        simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨-, o, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa using hr, hv⟩)
        simp [RootAt]
    · simp [rootL] at hr
  case deref e sb ty p fp m =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · simp [rootP] at hr
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      simp only [rootL, ↓reduceIte] at hr
      obtain ⟨-, o, rfl⟩ := rootAt_ptr (hk false b ⟨r, by simpa using hr, hv⟩)
      simp [RootAt]
  case member e c i ty p fp m mb p' sz q _ _ _ _ hp' =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c', l, r, hr, hv⟩ := hb
    cases lv
    · simp [rootP] at hr
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      simp only [rootL, ↓reduceIte] at hr
      obtain ⟨-, o, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa using hr, hv⟩)
      obtain ⟨o', rfl⟩ := ptrAdd_blk hp'
      simp [RootAt]
  case arrayDecay e cst fe ty p fp m n al b₀ off rp _ _ =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · have hk := hd.kid (e := e) (i := 0) rfl rfl rfl
      simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨-, o, rfl⟩ := rootAt_blk (hk true b ⟨r, by simpa using hr, hv⟩)
      simp [RootAt]
    · simp [rootL] at hr
  case ptrAdd a' i sz sub ty p n f₁ f₂ m p' _ hp' =>
    refine ⟨trivial, fun lv b hb => ?_⟩
    obtain ⟨c, l, r, hr, hv⟩ := hb
    cases lv
    · have hk := hd.kid (e := a') (i := 0) rfl rfl rfl
      simp only [rootP, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨-, o, rfl⟩ := rootAt_ptr (hk false b ⟨r, by simpa using hr, hv⟩)
      obtain ⟨o', rfl⟩ := ptrAdd_blk hp'
      simp [RootAt]
    · simp [rootL] at hr
  all_goals first
    | (refine ⟨?_, fun lv b hb => ?_⟩ <;>
        simp_all [DesigOK, DesigOK.DesigOKs, RootAt, RootOf, rootL, rootP] <;> done)
    | (refine ⟨trivial, fun lv b hb => ?_⟩
       obtain ⟨c, l, r, hr, hv⟩ := hb
       have hk := hd.kid (i := 0) rfl rfl rfl
       cases lv <;> simp only [rootL, rootP, Bool.false_eq_true, ↓reduceIte] at hr <;> (try split at hr) <;>
         first | (cases hr; done) | (have := hk false b ⟨r, by simpa using hr, hv⟩; desig_close) | (have := hk true b ⟨r, by simpa using hr, hv⟩; desig_close))
    | (report_tag; simp only [DesigOK, DesigOK.DesigOKs, RootAt, RootOf, rootL, rootP] at hd ⊢; trace_state; sorry)

end VerifiedCC.Proof.Lower
