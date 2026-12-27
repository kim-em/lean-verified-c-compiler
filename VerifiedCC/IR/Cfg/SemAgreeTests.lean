/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Lts
import VerifiedCC.IR.Cfg.SemTests

/-!
# The test rules of `Cfg/SemTests.lean` agree with the shared rules

`Cfg/SemTests.lean` imports only `Cfg.Sem`, so its runs are of
`Cfg.ltsWith SemTests.R`, at test instruction rules: an evaluator of
temporaries, constants, integer additions, symbols and slots, the one
instruction `x := e`, and no volatile access. This module shows that
those runs are runs of `Cfg.lts`, the semantics at the shared rules
(`IR.instrSem`), whenever they do not end at `.wrong`.

* `InstrSem.Refines R R'`: whatever `R` evaluates, `R'` evaluates to
  the same value, and every step of `R`'s instructions, volatile or
  not, is one of `R'`'s.
* `step_refine`, `star_refine`: under `Refines R R'`, a step of
  `Cfg.Step R` that does not go to `.wrong` is a step of `Cfg.Step R'`,
  and a run of `ltsWith R` that does not end at `.wrong` is a run of
  `ltsWith R'`. Every rule whose premise denies a step of `R` (the
  `…UB` rules) goes to `.wrong`, and `.wrong` has no step, so no other
  rule depends on what `R` cannot do.
* `R_refines`: `SemTests.R` refines `instrSem`, so `star_R_lts` turns
  each run of `SemTests` at `R` that does not end at `.wrong` into a run
  of `Cfg.lts` (for example `alloca_fresh_from_startup_lts` and
  `dynAlloc_fresh_across_callback_lts`).

`SemTests.RAll` (whose `exec` offers every instruction a no-op step; Cfg's dispatch still
governs calls and volatile accesses, so a volatile access under it goes
wrong) and `SemTests.RVol`
(a volatile access with any given event) are not refinements of the
shared rules and are not covered: they stand for arbitrary rules in the
tests that use them.
-/

namespace VerifiedCC.IR.Cfg.SemAgreeTests

open VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.C (Val Mem Event EnvSpec)
open VerifiedCC.Sem

/-- `R'` does what `R` does: every value `R` evaluates an expression to,
`R'` evaluates it to, and every step of `R`'s instructions is one of
`R'`'s. -/
structure InstrSem.Refines (R R' : InstrSem) : Prop where
  eval : ∀ c ρ {t} (e : Expr t) v, R.eval c ρ e = some v → R'.eval c ρ e = some v
  exec : ∀ c ρ m i ρ' m', R.exec c ρ m i ρ' m' → R'.exec c ρ m i ρ' m'
  vexec : ∀ c ρ m i ev ρ' m', R.vexec c ρ m i ev ρ' m' → R'.vexec c ρ m i ev ρ' m'
  avexec : ∀ c ρ m i ev ρ' m', R.avexec c ρ m i ev ρ' m' → R'.avexec c ρ m i ev ρ' m'

section

variable {R R' : InstrSem} (h : InstrSem.Refines R R')
include h

theorem evalDims_refine {c ρ} : ∀ {dims : List (Expr .size)} {ds}, evalDims (R.eval c ρ) dims = some ds →
    evalDims (R'.eval c ρ) dims = some ds
  | [], _, hd => hd
  | e :: es, ds, hd => by
    simp only [evalDims] at hd ⊢
    split at hd
    · rename_i v vs h1 h2
      rw [h.eval _ _ _ _ h1, evalDims_refine h2]; exact hd
    · cases hd

theorem evalList_refine {c ρ} : ∀ {es : List AExpr} {vs}, evalList R c ρ es = some vs → evalList R' c ρ es = some vs
  | [], vs, hv => hv
  | e :: es, vs, hv => by
    simp only [evalList, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv ⊢
    obtain ⟨v, hv1, vs', hv2, rfl⟩ := hv
    exact ⟨v, h.eval _ _ _ _ hv1, vs', evalList_refine hv2, rfl⟩

theorem calleeVal_refine {c ρ} {f : Callee} {v} (hv : calleeVal R c ρ f = some v) : calleeVal R' c ρ f = some v := by
  cases f with
  | direct => exact hv
  | indirect p => exact h.eval _ _ _ _ hv

theorem retVal_refine {gs a} {r : Option AExpr} {v} (hv : retVal R gs a r = some v) : retVal R' gs a r = some v := by
  cases r with
  | none => exact hv
  | some e => exact h.eval _ _ _ _ hv

theorem take_refine {gs a e blk a'} (ht : Take R gs a e blk a') : Take R' gs a e blk a' := by
  obtain ⟨h1, vs, h2, h3, h4⟩ := ht
  exact ⟨h1, vs, evalList_refine h h2, h3, h4⟩

theorem callStep_refine {gs log a dst f sig args body term stk m l s}
    (hc : CallStep R gs log a dst f sig args body term stk m l s) : CallStep R' gs log a dst f sig args body term stk m l s := by
  cases hc with
  | internal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    exact .internal (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | external h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .external (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11
  | placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    exact .placeRefused (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

theorem callMemStep_refine {gs log a dst f sig n al args body term stk m l s}
    (hc : CallMemStep R gs log a dst f sig n al args body term stk m l s) :
    CallMemStep R' gs log a dst f sig n al args body term stk m l s := by
  cases hc with
  | internal h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .internal (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | external h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .external (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | placeRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    exact .placeRefused (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | placeMemRefused h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .placeMemRefused (calleeVal_refine h h1) (evalList_refine h h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

/-- A step at `R` that does not go to `.wrong` is a step at `R'`. -/
theorem step_refine {gs E log s l s'} (hs : Step R gs E log s l s') (hw : s' ≠ .wrong) : Step R' gs E log s l s' := by
  cases hs with
  | op h1 h2 h3 => exact .op h1 h2 (h.exec _ _ _ _ _ _ h3)
  | vaArgPlacedUB => exact absurd rfl hw
  | vol h1 h2 h3 => exact .vol h1 h2 (h.vexec _ _ _ _ _ _ _ h3)
  | atomVol h1 h2 h3 => exact .atomVol h1 h2 (h.avexec _ _ _ _ _ _ _ h3)
  | call h1 => exact .call (callStep_refine h h1)
  | callMem h1 => exact .callMem (callMemStep_refine h h1)
  | endFull => exact .endFull
  | alloc h1 => exact .alloc h1
  | free => exact .free
  | dynAlloc h1 h2 h3 h4 h5 => exact .dynAlloc (h.eval _ _ _ _ h1) h2 (evalDims_refine h h3) h4 h5
  | alloca h1 h2 => exact .alloca (h.eval _ _ _ _ h1) h2
  | jump h1 => exact .jump (take_refine h h1)
  | branch h1 h2 h3 => exact .branch (h.eval _ _ _ _ h1) h2 (take_refine h h3)
  | retInternal h1 h2 => exact .retInternal (retVal_refine h h1) h2
  | retOut h1 h2 h3 h4 h5 h6 => exact .retOut h1 (retVal_refine h h2) h3 h4 h5 h6
  | retOutRefused h1 h2 h3 h4 h5 => exact .retOutRefused h1 (retVal_refine h h2) h3 h4 h5
  | trap => exact .trap
  | extRet h1 h2 h3 => exact .extRet h1 h2 h3
  | callIn h1 h2 h3 h4 h5 h6 h7 => exact .callIn h1 h2 h3 h4 h5 h6 h7
  | callInUB h1 h2 h3 h4 h5 h6 => exact .callInUB h1 h2 h3 h4 h5 h6
  | exit h1 h2 => exact .exit h1 h2
  | abort h1 h2 => exact .abort h1 h2
  | envIdle => exact .envIdle
  | envStep h1 => exact .envStep h1
  | envBad h1 => exact .envBad h1
  | opUB | volUB | callUB | callMemUB | allocUB | dynAllocUB | allocaUB | branchUB | edgeUB | branchEdgeUB | retIndetUB
  | retOutUB | retUB => exact absurd rfl hw

/-- A run of `ltsWith R` that does not end at `.wrong` is a run of
`ltsWith R'`: `.wrong` has no step, so no state before the end is
`.wrong` either. -/
theorem star_refine {gs E c tr c'} (hs : Star (ltsWith R gs E) c tr c') (hw : c'.1 ≠ .wrong) :
    Star (ltsWith R' gs E) c tr c' := by
  induction hs with
  | refl => exact .refl _
  | @step s s₁ s₂ l tr h1 _ ih =>
    have hw₁ : s₁.1 ≠ .wrong := by
      intro he
      cases hr : s₁ with
      | mk st lg =>
        subst hr
        cases ‹Star _ _ _ _› with
        | refl => exact hw he
        | step h' _ => simp only at he; subst he; cases h'.1
    exact .step ⟨step_refine h h1.1 hw₁, h1.2⟩ (ih hw)

end

/-- `SemTests.ev` evaluates as `Expr.eval` on what it evaluates. -/
theorem ev_eval (c : Ctx) (ρ : Temps) : ∀ {t : Sty} (e : Expr t) (v : Val), SemTests.ev c ρ e = some v → e.eval c ρ = some v
  | _, .temp _, _, hv => hv
  | _, .const _, _, hv => hv
  | _, @Expr.bin w s op a b, v, hv => by
    cases op
    case add =>
      simp only [SemTests.ev] at hv
      split at hv
      · rename_i x y hx hy
        simp only [Expr.eval, ev_eval c ρ a _ hx, ev_eval c ρ b _ hy, asInt]
        exact hv
      · cases hv
    all_goals simp [SemTests.ev] at hv
  | _, .sym _, _, hv => hv
  | _, .slot _, _, hv => hv
  | _, .shift .., _, hv | _, .un .., _, hv | _, .cmp .., _, hv | _, .lnot .., _, hv | _, .conv .., _, hv
  | _, .null, _, hv | _, .fconst .., _, hv | _, .fneg .., _, hv | _, .fcmp .., _, hv | _, .ftruth .., _, hv
  | _, .itof .., _, hv | _, .ftoi .., _, hv => by simp [SemTests.ev] at hv

/-- `SemTests.R` refines the shared rules. -/
theorem R_refines : InstrSem.Refines SemTests.R instrSem where
  eval c ρ _ e v hv := ev_eval c ρ e v hv
  exec c ρ m i ρ' m' hx := by
    cases hx with
    | set hv => exact InstrStep.set (ev_eval _ _ _ _ hv)
  vexec _ _ _ _ _ _ _ hx := hx.elim
  avexec _ _ _ _ _ _ _ hx := hx.elim

/-- A run of `SemTests` at `R` that does not end at `.wrong` is a run of
`Cfg.lts`. -/
theorem star_R_lts {gs E c tr c'} (hs : Star (ltsWith SemTests.R gs E) c tr c') (hw : c'.1 ≠ .wrong) :
    Star (lts gs E) c tr c' :=
  star_refine R_refines hs hw

/-- `SemTests.alloca_fresh_from_startup` at the shared rules. -/
theorem alloca_fresh_from_startup_lts :
    ∃ tr a m log, Star (lts [SemTests.unitStale] EnvSpec.any) (.wait [] SemTests.memS, []) tr
        (.run [.alloca SemTests.xp (SemTests.sz 4)] (.ret none) a [] m, log) ∧
      tr = [SemTests.cinG] ∧ log = [SemTests.cinG] ∧ m.next = 5 ∧ a.slots 0 = some 3 ∧ a.slots 3 = some 4 ∧
      a.live = [3] ∧ m.aliveB 4 = false ∧ m.next ∉ a.live ∧ ∀ y, a.slots y ≠ some m.next := by
  obtain ⟨tr, a, m, log, hs, rest⟩ := SemTests.alloca_fresh_from_startup
  exact ⟨tr, a, m, log, star_R_lts hs (by simp), rest⟩

/-- `SemTests.dynAlloc_fresh_across_callback` at the shared rules. -/
theorem dynAlloc_fresh_across_callback_lts :
    ∃ tr a m log a' m', Star (lts [SemTests.unitLoopK] EnvSpec.any) (.wait [] SemTests.memS, []) tr
        (.run SemTests.loopBody (.jump ⟨0, []⟩) a [] m, log) ∧
      Step instrSem [SemTests.unitLoopK] EnvSpec.any log (.run SemTests.loopBody (.jump ⟨0, []⟩) a [] m) none
        (.run (SemTests.loopBody.drop 1) (.jump ⟨0, []⟩) a' [] m') ∧
      tr = [SemTests.cinG, SemTests.callH, SemTests.cinK, SemTests.retK, SemTests.retH] ∧ log = tr ∧
      a.slots 3 = some 3 ∧ a.instances [3] = [] ∧ m.aliveB 3 = false ∧ a'.slots 3 = some 4 ∧ a'.live = [4] := by
  obtain ⟨tr, a, m, log, a', m', hs, h1, rest⟩ := SemTests.dynAlloc_fresh_across_callback
  exact ⟨tr, a, m, log, a', m', star_R_lts hs (by simp), step_refine R_refines h1 (by simp), rest⟩

end VerifiedCC.IR.Cfg.SemAgreeTests
