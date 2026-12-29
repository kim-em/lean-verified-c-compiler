/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDone

/-!
# Full-expression steps once the operand's code has run

Toward `StepPartsAt.done`: the operand match has no code left (`MRAt … []`).
C catches up on the operand (`MRAt.catchUp`) or goes wrong; after a
successful catch-up:

* `done_discard`: an expression statement hands off to the
  continuation (C's `discardV`);
* `done_cond`: a condition. For an integer, and for a floating one at
  the flag (`CondRAt.flt`: the lowered `ftruth` of the value), no
  separate truth instruction runs: when the value has a truth value,
  the condition's is ready at once (`ready_step`; for a floating one
  `ready_ftruth`); when it has none (an indeterminate value, `.undef`
  or `.mixed`, the repository's rule, `docs/C-SEMANTICS.md`; or the
  missing result `.void` of a call that reached the `}` of a non-`void`
  function, C17 6.9.1p12), C's branch is undefined (`reach_condUBD`). For a pointer, a successful lowered
  `ptrTruth` leads to the ready state, and C waits (a smaller index).
  For all three, a value with no truth value (`C.truth … = none`: an
  indeterminate value, a call's missing result, and for a pointer also
  one to an object whose lifetime has ended, C17 6.2.4p2) makes C's
  branch undefined (`reach_condUBD`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}
variable {bf : Bool}

/-- C catches up on an operand whose lowered code has run. -/
theorem done_cuD {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e c k a stk m P X n r n'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n') : CU (srcL ps) a (a'.ctx us) a'.temps e m r := by
  have hA := hx.act.atomR hS.lower
  rw [← hx.ctx] at hA
  exact hinv.cu hA hmr

/-- **An expression statement**: after a successful catch-up it hands
off to the continuation; or C goes wrong. -/
theorem done_discard {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e k a stk m P X n r n' l t'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X .discard) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e .discard k a stk m) bf)
    (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n') (hk : LowKAt fl X k (cfg S K).1 (cfg S K).2) :
    StepOutAt fl ps us E i e .discard k a stk m log S K a' stk' m' l t' := by
  rcases full_discard (E := E) (stk := stk) (log := log) (done_cuD hS hx hinv hmr) with h | h
  · refine .inr ⟨_, h.star, .stmt hx.act hx.ctx hx.vars (.run (n := 0) .null hk (by simp [flatS]) hx.mem) hx.meas hx.stk hx.dst,
      ⟨_, _, _, _, _, rfl⟩, ?_⟩
    simp [CMeas, cMeas]
  · exact .inl (.inl h)

/-- A value of an integer type with a truth value is an integer. -/
theorem int_of_truthD {w s} {v : C.Val} {m : C.Mem} {b : Bool} (hv : TyOK (.int w s) v) (ht : C.truth m v = some b) :
    ∃ z, v = .int z := by
  cases v with
  | int z => exact ⟨z, rfl⟩
  | ptr p => exact absurd rfl (hv.notPtr p)
  | f32 x => exact absurd rfl (hv.2.2.1 x)
  | f64 x => exact absurd rfl (hv.2.2.2.1 x)
  | c32 x y => exact absurd rfl (hv.2.2.2.2.1 x y)
  | c64 x y => exact absurd rfl (hv.2.2.2.2.2 x y)
  | _ => simp [C.truth] at ht

/-- The truth value's code and the test after it. -/
theorem fullR_condD {G : Cfg.Ctx} {X : SCtx} {c k r n tail B} {rt : Option Sty} (h : FullRAt fl G rt X c k (some r) n tail B) (hc : IsCond c) :
    ∃ cc cv n₁ rest, CondRAt fl r n cc cv n₁ ∧ tail = cc ++ rest := by
  cases h with
  | discard | forStep | ret | init | switchCond => simp [IsCond] at hc
  | ite hc' => exact ⟨_, _, _, _, hc', List.append_assoc _ _ _⟩
  | whileCond _ hc' => exact ⟨_, _, _, _, hc', rfl⟩
  | doCond _ _ hc' => exact ⟨_, _, _, _, hc', rfl⟩
  | forCond _ hc' => exact ⟨_, _, _, _, hc', List.append_assoc _ _ _⟩

section
variable {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **A floating condition is ready**: `ftruth x` is the C truth value
of `x`'s value, 1 or 0 (C17 6.3.1.2, 6.8.4.1p2: `-0.0` is false, and a
quiet NaN true, Annex F.9.3; the dialect takes every NaN as true,
`docs/PROFILE.md`). -/
theorem eval_ftruth {f : C.FFmt} {x : Expr (.flt f)} {w : C.Val} {b : Bool}
    (hv : ValR G ρ w (some ⟨.flt f, x⟩)) (ht : C.truth m w = some b) :
    (Expr.ftruth x).eval G ρ = some (.int (if b then 1 else 0)) := by
  obtain ⟨he, hty⟩ := hv
  simp only [Expr.eval, he]
  cases w <;> simp_all [C.truth, TyOK, isFltOf]

/-- The value of `ftruth x` is the C truth value of `x`'s. -/
theorem ftruth_eval {f : C.FFmt} {x : Expr (.flt f)} {w val : C.Val} (hx : x.eval G ρ = some w)
    (he : (Expr.ftruth x).eval G ρ = some val) : ∃ b, C.truth m w = some b ∧ val = .int (if b then 1 else 0) := by
  simp only [Expr.eval, hx] at he
  split at he
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨b, ?_, rfl⟩
    cases w <;> simp_all [C.truth, C.fltTruth]
  · cases he

theorem ready_ftruth {f : C.FFmt} {x : Expr (.flt f)} {w : C.Val} {b : Bool}
    (hv : ValR G ρ w (some ⟨.flt f, x⟩)) (ht : C.truth m w = some b) : Ready G ρ m w ⟨.b32, true, .ftruth x⟩ :=
  ⟨if b then 1 else 0, b, eval_ftruth hv ht, by cases b <;> rfl, ht⟩

end

/-- **A condition whose operand's code has run.** -/
theorem done_cond {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e c k a stk m P X n r n' l t'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hns : NoStutter S K) (hcond : IsCond c) (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] (some r) n')
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k (some r) n' (cfg S K).1 (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  obtain ⟨cc, cv, n₁, rest, hc, htl⟩ := fullR_condD hf hcond
  rcases CU.run (E := E) (K := fun x => x) IsCtx.id (c := c) (kk := k) (stk := stk) (log := log)
    (done_cuD hS hx hinv hmr) with ⟨v, fp, hv, hs⟩ | hb
  rotate_left
  · exact .inl (.inl hb)
  refine stepOut_preD hs ?_
  cases hc with
  | @int _ w s ev =>
    cases ht : C.truth m v with
    | none => exact .inl (reach_condUBD hcond ht)
    | some b =>
      obtain ⟨z, rfl⟩ := int_of_truthD hv.2 ht
      exact .inl (ready_step hx hns ⟨z, b, hv.1, ht, ht⟩ .int hcond (by simpa using hf) hst)
  | @ptr _ p =>
    simp only [List.singleton_append] at htl
    obtain ⟨rfl, hK⟩ := cfg_consD htl hns
    have hm₀ := hx.meas
    have hst₀ := hst
    cases hst with
    | instr hi =>
      cases hi with
      | @ptrTruth _ _ _ v₀ b₀ he htr =>
        rw [hv.1] at he; cases he
        rw [← truth_memEqC hx.mem] at htr
        refine .inl (.inr ⟨meas .skip K, _, .inr ⟨.refl _, by simp only [meas, stSize] at hm₀ ⊢; omega⟩, .inl ?_⟩)
        refine .expr (hx.stepAct hst₀) hx.ctx hx.vars (.inl ⟨.inr (.inr ⟨v, fp, ⟨.ptr, p⟩, n', _, _, _, rfl,
          ⟨if b₀ then 1 else 0, b₀, eval_temp_set, by cases b₀ <;> rfl, htr⟩, .ptr, hcond, ?_⟩), hx.mem⟩)
          (Nat.le_refl _) hx.stk hx.dst hx.retRes
        have hc₁ : (cfg .skip K).1 = rest := by simpa [cfg, flatS] using hK
        rw [hc₁]
        rw [htl] at hf; exact hf
    | instrUB _ _ hno =>
      cases ht : C.truth m v with
      | none => exact .inl (reach_condUBD hcond ht)
      | some b =>
        rw [truth_memEqC hx.mem] at ht
        exact absurd ⟨_, _, .ptrTruth hv.1 ht⟩ hno
    | vaArgPlacedUB hv' => cases hv'
    | call hc => cases hc
    | callUB hcall => simp [Cfg.isCall] at hcall
    | vol hs => cases hs
    | volUB hv => cases hv
    | atomVol hs => cases hs
  | @flt f x =>
    cases ht : C.truth m v with
    | none => exact .inl (reach_condUBD hcond ht)
    | some b => exact .inl (ready_step hx hns (ready_ftruth hv ht) .flt hcond (by simpa using hf) hst)

end VerifiedCC.Proof.Lower
