/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Expr

/-!
# `Typed` from `WellTyped`: jumps and `case` labels

`Typed.jumps` (every `break` and `continue` has a target) and the
`case` ranges of a `switch` (`Typed.caseRanges`, of the promoted
controlling type) from the judgement's environment: `canBreak`,
`canContinue` and `switchKind`, which entering a block, a loop or a
`switch` sets as the C rules say (`Env.enterBlock`, `Env.enterLoop`,
`Env.enterSwitch`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend

mutual
/-- **`Typed.jumps` of a well-typed statement**: every `break` and
`continue` it visits has a target, in it or, as the environment says,
around it. `Typed.jumps` does not look inside `vlaExit` (a jump leaving
the scope of a variable length array), so a jump there is not covered;
the slice refuses `vlaExit`. -/
theorem jumps_of : ∀ (s : Stmt) {Γ : Env}, StmtWT Γ s → Typed.jumps Γ.canBreak Γ.canContinue s = true
  | .break, _, hw => by cases hw with | «break» h _ => simpa [Typed.jumps] using h
  | .continue, _, hw => by cases hw with | «continue» h _ => simpa [Typed.jumps] using h
  | .block _ ⟨ss⟩, _, hw => by
    cases hw with
    | block _ h => simp only [Typed.jumps, Typed.jumpsArr]; exact (jumpsList_of ss h :)
  | .ite _ t e, _, hw => by
    cases hw with
    | ite _ _ ht he => simp only [Typed.jumps, Bool.and_eq_true]; exact ⟨(jumps_of t ht :), (jumps_of e he :)⟩
  | .while _ b, _, hw => by
    cases hw with
    | «while» _ _ hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .doWhile b _, _, hw => by
    cases hw with
    | doWhile _ _ hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .for _ _ b _, _, hw => by
    cases hw with
    | «for» _ _ _ hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .switch _ b, _, hw => by
    cases hw with
    | switch _ _ _ _ hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .case _ _ b, _, hw => by
    cases hw with
    | case _ _ _ _ hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .default b, _, hw => by
    cases hw with
    | default _ hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .label _ b, _, hw => by
    cases hw with
    | label hb => simp only [Typed.jumps]; exact (jumps_of b hb :)
  | .expr _, _, _ | .init .., _, _ | .goto _, _, _ | .ret _, _, _ | .null, _, _ | .vlaBound .., _, _
  | .vlaAlloc .., _, _ | .vlaFree _, _, _ | .vlaExit .., _, _ | .vmDecl _, _, _ | .vmStatic .., _, _
  | .asm .., _, _ | .pragma _, _, _ | .computedGoto _, _, _ => by simp [Typed.jumps]

theorem jumpsList_of : ∀ (ss : List Stmt) {Γ : Env}, StmtsWT Γ ss →
    Typed.jumpsList Γ.canBreak Γ.canContinue ss = true
  | [], _, _ => rfl
  | s :: ss, _, hw => by
    cases hw with
    | cons h1 h2 => simp only [Typed.jumpsList, Bool.and_eq_true]; exact ⟨(jumps_of s h1 :), (jumpsList_of ss h2 :)⟩
    | free _ _ => simp [Typed.jumpsList, Typed.jumps]
    | bound _ _ _ _ _ _ _ h => simp only [Typed.jumpsList, Bool.and_eq_true]; exact ⟨by simp [Typed.jumps], (jumpsList_of ss h :)⟩
    | alloc _ _ _ _ _ _ _ _ _ h =>
      simp only [Typed.jumpsList, Bool.and_eq_true]; exact ⟨by simp [Typed.jumps], (jumpsList_of ss h :)⟩
    | vmDecl _ _ _ _ _ h => simp only [Typed.jumpsList, Bool.and_eq_true]; exact ⟨by simp [Typed.jumps], (jumpsList_of ss h :)⟩
    | vmStatic _ _ _ _ _ _ _ h =>
      simp only [Typed.jumpsList, Bool.and_eq_true]; exact ⟨by simp [Typed.jumps], (jumpsList_of ss h :)⟩
end

/-- The values of the `case` labels of a statement inside a `switch` of
promoted controlling kind `k`, outside nested `switch`es, are of `k`
(C17 6.8.4.2p3, p5). -/
def CasesIn (Γ : Env) (k : IntKind) (l : List (Int × Int)) : Prop :=
  ∀ r ∈ l, Representable Γ.target k r.1 ∧ Representable Γ.target k r.2

theorem CasesIn.nil {Γ : Env} {k : IntKind} : CasesIn Γ k [] := fun _ h => nomatch h

theorem CasesIn.append {Γ : Env} {k : IntKind} {a b : List (Int × Int)} (ha : CasesIn Γ k a)
    (hb : CasesIn Γ k b) : CasesIn Γ k (a ++ b) := fun r h =>
  (List.mem_append.1 h).elim (ha r) (hb r)

mutual
theorem cases_of : ∀ (s : Stmt) {Γ : Env} {k : IntKind}, StmtWT Γ s → Γ.switchKind = some k →
    CasesIn Γ k (Typed.caseRanges s)
  | .case lo hi b, _, _, hw, hk => by
    cases hw with
    | case hk' hlo hhi _ hb =>
      rw [hk] at hk'; cases hk'
      simp only [Typed.caseRanges]
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨hlo, hhi⟩
      · exact (cases_of b hb hk r hr :)
  | .default b, _, _, hw, hk => by
    cases hw with
    | default _ hb => simp only [Typed.caseRanges]; exact (cases_of b hb hk :)
  | .label _ b, _, _, hw, hk => by
    cases hw with
    | label hb => simp only [Typed.caseRanges]; exact (cases_of b hb hk :)
  | .block _ ⟨ss⟩, _, _, hw, hk => by
    cases hw with
    | block _ h => simp only [Typed.caseRanges, Typed.caseRangesArr]; exact (casesList_of ss h hk :)
  | .ite _ t e, _, _, hw, hk => by
    cases hw with
    | ite _ _ ht he => simp only [Typed.caseRanges]; exact (cases_of t ht hk).append (cases_of e he hk)
  | .while _ b, _, _, hw, hk => by
    cases hw with
    | «while» _ _ hb => simp only [Typed.caseRanges]; exact (cases_of b hb hk :)
  | .doWhile b _, _, _, hw, hk => by
    cases hw with
    | doWhile _ _ hb => simp only [Typed.caseRanges]; exact (cases_of b hb hk :)
  | .for _ _ b _, _, _, hw, hk => by
    cases hw with
    | «for» _ _ _ hb => simp only [Typed.caseRanges]; exact (cases_of b hb hk :)
  | .vlaExit _ j, _, _, hw, hk => by
    cases hw with
    | vlaExit _ _ _ hj => simp only [Typed.caseRanges]; exact (cases_of j hj hk :)
  | .switch .., _, _, _, _ | .expr _, _, _, _, _ | .init .., _, _, _, _ | .goto _, _, _, _, _
  | .break, _, _, _, _ | .continue, _, _, _, _ | .ret _, _, _, _, _ | .null, _, _, _, _
  | .vlaBound .., _, _, _, _ | .vlaAlloc .., _, _, _, _ | .vlaFree _, _, _, _, _ | .vmDecl _, _, _, _, _
  | .vmStatic .., _, _, _, _ | .asm .., _, _, _, _ | .pragma _, _, _, _, _ | .computedGoto _, _, _, _, _ => by
    simp only [Typed.caseRanges]; exact CasesIn.nil

theorem casesList_of : ∀ (ss : List Stmt) {Γ : Env} {k : IntKind}, StmtsWT Γ ss → Γ.switchKind = some k →
    CasesIn Γ k (Typed.caseRangesList ss)
  | [], _, _, _, _ => CasesIn.nil
  | s :: ss, _, _, hw, hk => by
    simp only [Typed.caseRangesList]
    cases hw with
    | cons h1 h2 => exact (cases_of s h1 hk).append (show CasesIn _ _ _ from (casesList_of ss h2 hk :))
    | free _ _ => simp only [Typed.caseRanges, Typed.caseRangesList]; exact CasesIn.nil
    | bound _ _ _ _ _ _ _ h => simp only [Typed.caseRanges, List.nil_append]; exact (casesList_of ss h hk :)
    | alloc _ _ _ _ _ _ _ _ _ h => simp only [Typed.caseRanges, List.nil_append]; exact (casesList_of ss h hk :)
    | vmDecl _ _ _ _ _ h => simp only [Typed.caseRanges, List.nil_append]; exact (casesList_of ss h hk :)
    | vmStatic _ _ _ _ _ _ _ h => simp only [Typed.caseRanges, List.nil_append]; exact (casesList_of ss h hk :)
end

/-! ### Labels -/

mutual
/-- The judgement's labels of a statement (`labelsAcc`) are `Typed`'s
(`Typed.labelNames`), in another order. -/
theorem labelsAcc_perm : ∀ (s : Stmt) (live : Live) (acc : List (String × Live)),
    ((labelsAcc live acc s).map Prod.fst).Perm (Typed.labelNames s ++ acc.map Prod.fst)
  | .label n b, live, acc => by
    simp only [labelsAcc, Typed.labelNames]
    refine ((labelsAcc_perm b live _).trans ?_)
    simp only [List.map_cons, List.cons_append]
    exact List.perm_middle
  | .block _ ⟨ss⟩, live, acc => by
    simp only [labelsAcc, Typed.labelNames, Typed.labelNamesArr]; exact labelsList_perm ss live acc
  | .ite _ a b, live, acc => by
    simp only [labelsAcc, Typed.labelNames]
    refine (labelsAcc_perm b live _).trans ?_
    refine ((List.Perm.append_left _ (labelsAcc_perm a live acc)).trans ?_)
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | .while _ b, live, acc | .doWhile b _, live, acc | .for _ _ b _, live, acc | .switch _ b, live, acc
  | .case _ _ b, live, acc | .default b, live, acc => by
    simp only [labelsAcc, Typed.labelNames]; exact labelsAcc_perm b live acc
  | .expr _, _, _ | .init .., _, _ | .goto _, _, _ | .break, _, _ | .continue, _, _ | .ret _, _, _
  | .null, _, _ | .vlaBound .., _, _ | .vlaAlloc .., _, _ | .vlaFree _, _, _ | .vlaExit .., _, _
  | .vmDecl _, _, _ | .vmStatic .., _, _ | .asm .., _, _ | .pragma _, _, _ | .computedGoto _, _, _ => by
    simp only [labelsAcc, Typed.labelNames, List.nil_append]; exact List.Perm.refl _

theorem labelsList_perm : ∀ (ss : List Stmt) (live : Live) (acc : List (String × Live)),
    ((labelsList live acc ss).map Prod.fst).Perm (Typed.labelNamesList ss ++ acc.map Prod.fst)
  | [], _, _ => by simp only [labelsList, Typed.labelNamesList, List.nil_append]; exact List.Perm.refl _
  | s :: ss, live, acc => by
    simp only [labelsList, Typed.labelNamesList]
    refine (labelsList_perm ss _ _).trans ?_
    refine ((List.Perm.append_left _ (labelsAcc_perm s live acc)).trans ?_)
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

/-- The labels of a function body (`Env.ofFunction`'s) are its
`Typed.labelNames`, in another order. -/
theorem labelsOf_perm (body : Stmt) :
    ((labelsOf [] [body]).map Prod.fst).Perm (Typed.labelNames body) := by
  have := labelsAcc_perm body [] []
  simp only [List.map_nil, List.append_nil] at this
  simpa [labelsOf, labelsList] using this

mutual
/-- **The `goto`s of a well-typed statement name labels of its
environment**, which entering a block, a loop or a `switch` keeps. -/
theorem gotos_of : ∀ (s : Stmt) {Γ : Env}, StmtWT Γ s → ∀ l ∈ Typed.gotoNames s, l ∈ Γ.labels.map Prod.fst
  | .goto n, _, hw => by
    cases hw with
    | goto h _ =>
      intro l hl
      simp only [Typed.gotoNames, List.mem_singleton] at hl
      subst hl
      exact List.mem_map.2 ⟨_, h, rfl⟩
  | .label _ b, _, hw => by
    cases hw with
    | label hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .case _ _ b, _, hw => by
    cases hw with
    | case _ _ _ _ hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .default b, _, hw => by
    cases hw with
    | default _ hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .block _ ⟨ss⟩, _, hw => by
    cases hw with
    | block _ h => simp only [Typed.gotoNames, Typed.gotoNamesArr]; exact (gotosList_of ss h :)
  | .ite _ t e, _, hw => by
    cases hw with
    | ite _ _ ht he =>
      intro l hl
      simp only [Typed.gotoNames, List.mem_append] at hl
      exact hl.elim ((gotos_of t ht :) l) ((gotos_of e he :) l)
  | .while _ b, _, hw => by
    cases hw with
    | «while» _ _ hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .doWhile b _, _, hw => by
    cases hw with
    | doWhile _ _ hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .for _ _ b _, _, hw => by
    cases hw with
    | «for» _ _ _ hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .switch _ b, _, hw => by
    cases hw with
    | switch _ _ _ _ hb => simp only [Typed.gotoNames]; exact (gotos_of b hb :)
  | .vlaExit _ j, _, hw => by
    cases hw with
    | vlaExit _ _ _ hj => simp only [Typed.gotoNames]; exact (gotos_of j hj :)
  | .expr _, _, _ | .init .., _, _ | .break, _, _ | .continue, _, _ | .ret _, _, _ | .null, _, _
  | .vlaBound .., _, _ | .vlaAlloc .., _, _ | .vlaFree _, _, _ | .vmDecl _, _, _ | .vmStatic .., _, _
  | .asm .., _, _ | .pragma _, _, _ | .computedGoto _, _, _ => by simp [Typed.gotoNames]

theorem gotosList_of : ∀ (ss : List Stmt) {Γ : Env}, StmtsWT Γ ss →
    ∀ l ∈ Typed.gotoNamesList ss, l ∈ Γ.labels.map Prod.fst
  | [], _, _ => by simp [Typed.gotoNamesList]
  | s :: ss, _, hw => by
    intro l hl
    simp only [Typed.gotoNamesList, List.mem_append] at hl
    cases hw with
    | cons h1 h2 => exact hl.elim ((gotos_of s h1 :) l) ((gotosList_of ss h2 :) l)
    | free _ _ => simp [Typed.gotoNames, Typed.gotoNamesList] at hl
    | bound _ _ _ _ _ _ _ h => exact hl.elim (by simp [Typed.gotoNames]) ((gotosList_of ss h :) l)
    | alloc _ _ _ _ _ _ _ _ _ h => exact hl.elim (by simp [Typed.gotoNames]) ((gotosList_of ss h :) l)
    | vmDecl _ _ _ _ _ h => exact hl.elim (by simp [Typed.gotoNames]) ((gotosList_of ss h :) l)
    | vmStatic _ _ _ _ _ _ _ h => exact hl.elim (by simp [Typed.gotoNames]) ((gotosList_of ss h :) l)
end

/-- **The labels of a well-typed function body are `Typed.labelsOk`.** -/
theorem labelsOk_of {t : Target} {p : Program} {f : FunctionDecl} {b : FunctionBody}
    (h : FunctionBodyWT t p f b) : Typed.labelsOk b.body = true := by
  have hp := labelsOf_perm b.body
  simp only [Typed.labelsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨hp.nodup_iff.1 h.labelsUnique, fun l hl => ?_⟩
  exact hp.subset ((gotos_of b.body h.body :) l hl)

end VerifiedCC.Proof.WellTyped
