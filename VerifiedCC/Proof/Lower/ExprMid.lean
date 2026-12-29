/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StepParts
import VerifiedCC.Proof.Lower.MidStep
import VerifiedCC.Proof.Lower.ExprDone
import VerifiedCC.Proof.Lower.MatchSeqEq

/-!
# The target's steps from a combined redex between its load and store

`midStep`, at either flag: from a state whose expression match is
`MidMAt fl` (a combined
redex between its lowered load and store), the target's step is the next
instruction of the redex's stage (`MidHAt.step`). A `set` or `ptrAdd`,
and with the floats slice a format conversion (`fconv`) or a floating
operation (`farith`), keeps C where it is, and the match is `MidMAt`
again, at a smaller index. At the `store`, either C takes its combined
step (`C.Red`, in the context of the redex) and the match is `FullMAt`
again, with the memories equal but for `extCalls` (at a bit-field's
`bfstore`, its read-back `bfload` still to run, `BfReadBack.mrat`), or C silently goes
wrong, the store succeeding in the target all the same. Two checks can
fail: the redex's own, when it conflicts with an unsettled write in its
operand's footprint or its operands conflict with each other or with its
read (C17 6.5p2; `C.CompoundNoConflict`, `C.BFCompoundNoConflict`, as
`s[(i = 0)].b += i`; `MatchTests`' unsettled-write example),
and, once a local `C.Red` is found, the whole expression's, on the
expression before the step (`RStepA.plus`'s `ExprConflict`), when it
already holds conflicting unsequenced accesses (6.5p2). A conflict the
redex's own step creates, as in `x++ + (x += 1.0)`, is not one of these:
the match is `FullMAt` again, and a later C step finds it
(`exprConflictUB`).
An instruction with no step gives an undefined execution of the redex,
the one with the intermediate values the target's steps chose (as a NaN
sum from a signalling-NaN operand, which the conversion back to `int`
cannot take: 6.3.1.4p1 covers finite values only, and C17 4p2 leaves the
rest undefined, the dialect not adopting Annex F.4, `FLOATS.md`
section 5), so C silently goes wrong along it, though another execution
may complete. That covers a store that fails with no conflict too, as
through a pointer to a `const` object (6.7.3p6, `instrUB`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend
variable {bf : Bool}

/-- **The target's step from a combined redex between its load and
store.** -/
theorem midStep {am : Bool} {fl vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {E log i S K a' stk' m' e c k a stk m l t' P X}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hi : meas S K ≤ i) (hstk : StkRAt (exprMatchAt fl us) ps us fl stk stk') (hdc : DstChain a'.fn.sig.ret stk')
    (hrn : c = .ret → a.resDest = none) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf) (_hnc : NotCall S) (hns : NoStutter S K)
    (hrs : ActRes a'.fn S K) (hmid : MidMAt fl us X e c k m m' (cfg S K).1 (cfg S K).2 a')
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  obtain ⟨n, _, r, n', tail, ⟨Kc, hd, ρ₀, n₀, cs, r₀, n₀', tail₀, hK, rfl, rfl, hH, hctx⟩, hcode, hfull⟩ := hmid
  obtain ⟨i₀, rest, rfl, hic, hiv, hiva⟩ := hH.head
  obtain ⟨rfl, hkf⟩ := cfg_consD (by rw [hcode]; rfl) hns
  have hw : C.MInv m := hinv.sinv.1.1
  have hpos : ObjPos m := hinv.pos m rfl
  have hE : (srcL ps).enums a.unit = X.E.P.enums := by rw [CStep.enums_of_unit hA.prog, hX]; rfl
  have hcs : (srcL ps).comps a.unit = X.E.P.composites := by rw [CStep.comps_of_unit hA.prog, hX]; rfl
  have hstep := MidHAt.step (L := srcL ps) (A := a) hS.units.target hw hpos ((hinv.volAcc hS.novol).ctx hK)
    (hcs ▸ hE ▸ hH)
  have hcfg : (cfg .skip K).1 = rest ++ tail₀ ++ tail := by simp [cfg, flatS, hkf]
  have hcfg2 : (cfg .skip K).2 = (cfg (.instr i₀) K).2 := rfl
  have hlt : meas .skip K < meas (.instr i₀) K := by simp [meas, stSize]
  cases hst with
  | instr hs =>
    rcases hstep.1 _ _ hs with ⟨hr, hH'⟩ | ⟨v, fp, mC', hred, hmC, hdone, hrb, hle, hag⟩ | hwr
    · refine .inl (.inr ⟨meas .skip K, _, .inr ⟨.refl _, by omega⟩, .inl ?_⟩)
      refine .expr (hA.temps _ (hA.stepStk_resTemp hrs (Lc.Step.instr (E := E) (log := log) (stk := stk') hs))) hX hV (.inr (.inl ⟨n, rest ++ tail₀, r, n', tail,
        ⟨Kc, hd, ρ₀, n₀, rest, r₀, n₀', tail₀, hK, rfl, rfl, hE ▸ hcs ▸ hH', hctx⟩, hcfg, ?_⟩)) (Nat.le_refl _) hstk hdc hrn
      rw [hcfg2]; exact hfull
    · obtain ⟨e₁, hs₁, hse⟩ := RStepA.ctx hK (RStepA.red hred)
      -- No code left, or a bit-field's read-back still to run (`BfReadBack`).
      have hmr := (hctx _ mC' (.val v fp) rest (by
        rcases hdone with ⟨rfl, hv⟩ | hbr
        · exact .val hv hrb hle
        · exact hbr.mrat) hag).seqEq hse
      rcases hs₁.plus (E := E) (c := c) (k := k) (stk := stk) (log := log) with
        hp | hb
      · refine .inl (.inr ⟨meas .skip K, _, .inl hp, .inl ?_⟩)
        refine .expr (hA.temps _ (hA.stepStk_resTemp hrs (Lc.Step.instr (E := E) (log := log) (stk := stk') hs))) hX hV (.inl ⟨.inl ⟨n, rest ++ tail₀, r, n', tail, hmr, by rw [hcfg], ?_⟩, hmC⟩)
          (Nat.le_refl _) hstk hdc hrn
        rw [hcfg2]; exact hfull
      · exact .inl (.inl hb)
    · exact .inl (.inl (silentBad_of_redWrong hK .refl (.inl hwr)))
  | instrUB _ _ hn => exact .inl (.inl (silentBad_of_redWrong hK .refl (.inl (hstep.2 hn))))
  | atomVol h => exact absurd h.isAtomic (by rw [hH.head_nonAtomic rfl]; decide)
  | vaArgPlacedUB hv => rw [hiva] at hv; cases hv
  | call hc => cases hc <;> simp [Cfg.isCall] at hic
  | callUB hc => rw [hic] at hc; cases hc
  | vol hs => exact absurd (VolInstrStep.isVol hs) (by rw [hiv]; decide)
  | volUB hv => rw [hiv] at hv; cases hv

/-- **The seam `MidStepAt`**, proved at either flag (a premise of
`exprMatch_step_of` apart from `StepPartsAt`). -/
theorem midStep_holds (fl : Bool) : MidStepAt fl bf := fun hS => midStep hS

end VerifiedCC.Proof.Lower
