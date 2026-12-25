/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Compound

/-!
# The forms of an evaluation, at the level of its redexes

`Forms L a F μ`: the partly evaluated expressions `r` with their memories
`M` that satisfy `F r M` are an evaluation's states. Each such state that
is not done has no conflict (`nc`), every position a step may take in it
is inert (`inert`, `inertRet`), each step at a position (`Plug`, `Red`)
goes to another such state with a smaller measure `μ` (`step`), and there
is one such step (`ex`). The obligations are at the level of a redex, not
of a `Step`, so the forms of an operand lift to those of a node over it
(`Comma.lean`: the comma). `Forms.hstep` and `Forms.hex` give the
`Step`-level facts, and `Forms.exec` an `Exec` to the done forms.

`Inc.forms`: the forms of `++`/`--` on an integer variable (`IS`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **The forms of an evaluation** (module documentation). -/
structure Forms (L : Linked) (a : Act) (F : RExpr → Mem → Prop) (μ : RExpr → Nat) : Prop where
  nc : ∀ {r M}, F r M → r.done = none → ¬ ExprConflict r
  inert : ∀ {r M}, F r M → r.done = none → ∀ {r₀ x r'}, Plug r r₀ x r' → Inert L a M r₀
  inertRet : ∀ {r M}, F r M → r.done = none → ∀ {r₀ x r'}, PlugRet r r₀ x r' → Inert L a M r₀
  step : ∀ {r M}, F r M → r.done = none → ∀ {r₀ x r' M'}, Plug r r₀ x r' → Red ⟨L, a⟩ r₀ M x M' →
    F r' M' ∧ μ r' < μ r
  ex : ∀ {r M}, F r M → r.done = none →
    ∃ r₀ x r' M', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false

section
variable {L : Linked} {a : Act} {F : RExpr → Mem → Prop} {μ : RExpr → Nat}

/-- **The steps of a form**: silent, to a form of smaller measure. -/
theorem Forms.hstep (h : Forms L a F μ) {E : EnvSpec} {log : List Event} {r : RExpr} {M : Mem} (hF : F r M)
    (hd : r.done = none) {c : ExprCont} (hc : NotAsm c) {k : Cont} {stk : List Frame} {l : Option Event}
    {s : State} (hs : Step L E log (.expr r c k a stk M) l s) :
    l = none ∧ ∃ r' M', s = .expr r' c k a stk M' ∧ F r' M' ∧ μ r' < μ r := by
  obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hF hd hp)
    (fun _ _ _ hp => h.inertRet hF hd hp) (h.nc hF hd) hd hc hs
  exact ⟨rfl, r', M', rfl, h.step hF hd hp hred⟩

/-- **A form not done has a step.** -/
theorem Forms.hex (h : Forms L a F μ) {E : EnvSpec} {log : List Event} {r : RExpr} {M : Mem} (hF : F r M)
    (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ s, Step L E log (.expr r c k a stk M) none s := by
  obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := h.ex hF hd
  exact step_of_red (h.nc hF hd) hb hp hred

/-- **The evaluation from a form runs silently to a done form.** -/
theorem Forms.exec (h : Forms L a F μ) {E : EnvSpec} {log : List Event} {c : ExprCont} (hc : NotAsm c) {k : Cont}
    {stk : List Frame} :
    ∀ r M, F r M → Exec L E log (fun s => ∃ r M, s = .expr r c k a stk M ∧ F r M ∧ r.done.isSome)
      (.expr r c k a stk M) := by
  intro r
  induction hw : μ r using Nat.strongRecOn generalizing r with
  | ind w ih =>
    intro M hF
    cases hd : r.done with
    | some _ => exact .done ⟨r, M, rfl, hF, by simp [hd]⟩
    | none =>
      refine .step (h.hex hF hd) (fun l s hs => (h.hstep hF hd hc hs).1) ?_
      intro s hs
      obtain ⟨-, r', M', rfl, hF', hlt⟩ := h.hstep hF hd hc hs
      exact ih _ (hw ▸ hlt) r' rfl M' hF'

end

/-! ### `++` and `--` on an integer variable -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType}
  {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

/-- **The forms of `++`/`--`** on an integer variable (`IS`). -/
theorem Inc.forms (ha : Inc ⟨L, a⟩ m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} :
    Forms L a (IS ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b n (incVal L.target pre kl x r) (convInt L.target kl r))
      (incW lhs) where
  nc := by
    intro e M h hd
    cases h with
    | src => exact not_exprConflict_src
    | node hl => exact not_exprConflict_single hl
    | pend => exact not_exprConflict_pend
    | done => simp [RExpr.done] at hd
  inert := by
    intro e M h hd r₀ x' r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | node hl =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    | pend =>
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  inertRet := by
    intro e M h hd r₀ x' r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | node hl =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
    | pend =>
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  step := by
    intro e M h hd r₀ x' r' M' hp hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      have hl : Good ⟨L, a⟩ m lhs := by
        obtain ⟨rr, t, l, rfl, hb, -⟩ := ha.var
        exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.node (.src hl), by simp [incW, Wl, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @node kk hl =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
      · rcases ha.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [incW]⟩
        · exact ⟨.pend, by simp [incW]⟩
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.node (back hx), by simp [incW, Wl]; omega⟩
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := ha.red_pend hred
        exact ⟨.done, by simp [incW]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  ex := by
    intro e M h hd
    cases h with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @node kk hl =>
      cases hdl : kk.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨r', m'', hred⟩ := ha.red_exists (pre := pre) (fe := fe) (ty := ty) hl (by simp [hdl]) ha.cell
        exact ⟨_, _, _, _, .here, hred, rfl⟩
    | pend =>
      obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal ha.cell
      exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
    | done => simp [RExpr.done] at hd

/-- The done forms of `++`/`--`: its value, the store made. -/
theorem IS.done_inv {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {v w : Int} {e : RExpr} {M : Mem}
    (h : IS ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b n v w e M) (hd : e.done.isSome) :
    ∃ fp, e = .val (.int v) fp ∧ M = storeMem m b n w := by
  cases h with
  | done => exact ⟨_, rfl, rfl⟩
  | _ => simp [RExpr.done] at hd

end

end VerifiedCC.Logic
