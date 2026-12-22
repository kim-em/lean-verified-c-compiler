/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SInvAtTests
import VerifiedCC.IR.Lc.LowerTestsVolatile

/-!
# Progress at a volatile load, at `vol := true`

The load progress part of the cstep test (docs/design/VOLATILE.md,
c-2a-iii-2b). The state evaluates the volatile read `v` of
`C.SemTestsVolatile.vload`, discarded, in the activation `dblAct` of
`double f(void) { return 1.0; }` (`dblUnit`), over the memory where `v`
holds 7 (`mem 8 seven vI2`):

- the state has the progress invariant at the floats flag and at
  `vol := true` (`SInvAt true true`) and the jump facts (`JInv`), both
  proved: the read is a volatile scalar load (`VolOK`) whose operand is
  a designator (`VolKids`);
- so progress (`SInvAt.progress`) holds of it: it is not stuck;
- its step is `Step.vol`, the read of 7 with its event, and it is not a
  silent step;
- and the invariant holds at `vol := false` too, where `GR` admits the
  read as well (`GR`'s volatile cases do not depend on the flag).

Owner: the volatile lane (c-2a-iii-2b).
-/

namespace VerifiedCC.Proof.Lower.VolProgressTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower VerifiedCC.Proof.Lower.TInvTests
open VerifiedCC.C.SemTestsVolatile VerifiedCC.IR.Lc.LowerTests VerifiedCC.IR.Lc.LowerTestsVolatile.E2E VerifiedCC.Proof.Lower.SInvAtTests

/-- The linked unit `dblUnit`. -/
abbrev LD : C.Linked := srcL [dblUnit]

/-- The state: the volatile read `v`, discarded, at the bottom of `f`'s
body, with `v` holding 7. -/
def vState : C.State := .expr vload .discard (.endBlock [] .stop) dblAct [] (mem 8 seven vI2)

/-- The read is a volatile scalar load (`VolOK`). -/
theorem vload_volOK : Progress.VolOK LD.target (.conv .lvalue (lv vintTy) false false []) C.SemTestsVolatile.intTy :=
  ⟨rfl, rfl, rfl, id⟩

/-- It has the runtime expression facts (`GR`, through `NodeOK`'s
volatile disjunct). -/
theorem vload_gr : Progress.GR LD dblAct vload :=
  .op (.inr (.inr (.inr (.inr vload_volOK)))) (fun e h => by simp [Progress.seqRest] at h)
    (fun k hk => by simp only [List.mem_singleton] at hk; subst hk; exact .loc)
    (fun _ _ h => by cases h) (fun _ => .loc)

/-- `f`'s activation has its facts in the memory. -/
theorem act_ok : Progress.ActOK LD dblAct (mem 8 seven vI2) where
  sizes v hv := by simp [dblAct, jumpBody] at hv
  bound _ _ h := by cases h
  defn := ⟨dblFn.symbol, by simp [C.Linked.funDefIn, dblUnit, dblFn, dblAct]⟩
  inj _ _ _ h := by cases h
  resDest := rfl
  vaLive b hb := by simp [Progress.vaBlocks, dblAct] at hb
  vaLocal _ _ h := by cases h

/-- **The state has the progress invariant at `vol := true`** (and at
the floats flag), proved. -/
theorem vState_sInv {vo : Bool} : Progress.SInvAt true vo LD vState :=
  ⟨⟨minv7, ⟨List.nodup_nil, fun _ h => by simp [Progress.stkScopes, C.Cont.scopes] at h⟩, fun _ h => by cases h⟩,
    act_ok, dblUnit, [], rfl, .inl vload_gr, rfl, .inl rfl, trivial,
    ⟨[], [], rfl, (fun _ h => by cases h), Or.inl ⟨rfl, rfl, rfl, fun _ h => by cases h⟩⟩⟩

/-- And the jump facts. -/
theorem vState_jInv : Progress.JInv vState :=
  ⟨trivial, trivial, fun _ h => by cases h⟩

/-- **Progress at the volatile load, at `vol := true`**: with the
invariant proved, `SInvAt.progress` applies, and the state is not final,
undefined, a bad environment or a trap, so it steps. -/
theorem vState_steps (E : C.EnvSpec) (log : List C.Event) : ∃ l s', C.Step LD E log vState l s' := by
  rcases Progress.SInvAt.progress (E := E) (log := log) dblUnit_unitsAt (vState_sInv (vo := true)) vState_jInv with
    h | h | h | h | h
  · cases h
  · cases h
  · cases h
  · cases h
  · exact h

/-- `v` holding 7 reads 7, with the event of address 20, in this
activation (`VolStep` asks only the target). -/
theorem vState_volStep :
    C.VolStep LD vload (mem 8 seven vI2) (.vol false 20 (.mk 32 7))
      (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) (mem 8 seven vI2) :=
  .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (by simp [C.WriteClash]) (reveal16 (off := 4))
    (.int rfl)

/-- **Its step is `Step.vol`**: the read of 7, with its event. -/
theorem vState_step_vol (E : C.EnvSpec) (log : List C.Event) :
    C.Step LD E log vState (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) .discard (.endBlock [] .stop) dblAct []
        (mem 8 seven vI2)) :=
  .vol (noConflict_le1 _ (by decide)) .here vState_volStep

/-- No silent redex rule steps it (`Red` asks a non-volatile lvalue for
a load): its step is the volatile one. -/
example (r' : C.RExpr) (m' : C.Mem) : ¬ C.Red ⟨LD, dblAct⟩ vload (mem 8 seven vI2) r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load hv => revert hv; decide
  | loadNullptr hv => revert hv; decide
  | loadAgg hv => revert hv; decide

/-- The invariant at `vol := false` too: `GR`'s volatile cases do not
depend on the flag. -/
example : Progress.SInvAt true false LD vState := vState_sInv

end VerifiedCC.Proof.Lower.VolProgressTests
