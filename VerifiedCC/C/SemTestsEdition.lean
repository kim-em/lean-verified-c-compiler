/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.C.RevealSharedFacts

/-!
# Tests of the edition-indexed library clauses

Definitions-only tests, like `SemTests.lean` (whose fixtures they reuse),
of the edition of each unit (`Profile.std`) and the library clauses that
read it (`Contract.pre`, `Contract.allowed`; docs/C-SEMANTICS.md,
*Edition-indexed library clauses*). The fixture is `SemTests.L2`'s two
units linked with mixed editions, unit 0 (which defines `main`) C99 and
unit 1 C17 (`Lmix`), and with the editions exchanged at the same
indices (`Lswap`); `Lrev` and `Lrev17` reverse the units' order, so that
`main` is in unit 1. All are under a contract whose clauses tell the
editions apart (`editionSpec`):

* a response to a pending call is judged at the edition of the unit the
  call was made from, which the pending frame keeps (`ContractOK`):
  `response_c99_caller_checked`, `response_c17_caller_free`, and the
  step it makes, `response_c99_caller_envBad` and
  `response_c99_caller_envBad_step`, and no violation from the C17 unit,
  `response_c17_caller_no_violation`;
* the call of `exit` that returning from `main` is, at `main`'s unit's
  edition (`CStep.mainRet`, `CStep.mainRetUB`): `main_return_c99_ub`,
  `main_return_c17_calls_exit`, and neither the other:
  `main_return_c99_no_exit`, `main_return_c17_no_ub`;
* the environment's operations during a call, at the call's edition
  (`Step.envStep`): `envStep_c17_caller_steps`,
  `envStep_c99_caller_envBad`, `envStep_c99_caller_envBad_step`,
  `envStep_c17_caller_no_violation`;
* `main` in a later unit (`Lrev`, `Lrev17`): `main_return_unit1_c99_ub`,
  `main_return_unit1_c17_calls_exit`, `main_return_unit1_c99_no_exit`,
  `main_return_unit1_c17_no_ub`;
* the edition `Profile.ofStd` sets, and `Profile.base`'s:
  `ofStd_std`, `base_is_c17`.
-/

namespace VerifiedCC.C.SemTestsEdition

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

/-- An integer's ABI value changes no memory. -/
private theorem toAbi_int_mem {T : Target} {cs es m t v m' a} (h : ToAbi T cs es m t v m' a) :
    ∀ n, v = .int n → m' = m := by
  induction h with
  | int => intro _ _; rfl
  | enum _ _ _ ih => exact ih
  | _ => intro _ hv; cases hv

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-- `SemTests.L2`'s units, unit 0 (`main`'s) C99 and unit 1 C17. -/
def Lmix : Linked :=
  { target := T, profile := fun u => if u = 0 then Profile.ofStd .c99 else Profile.base, units := [unitA, unitB] }

/-- The same units, unit 0 C17 and unit 1 C99. -/
def Lswap : Linked :=
  { target := T, profile := fun u => if u = 0 then Profile.base else Profile.ofStd .c99, units := [unitA, unitB] }

/-- A contract whose clauses differ by edition: under C99, `f` may only
return 0 and `exit` may not be called; under C17, both are
unconstrained. -/
def editionSpec : EnvSpec :=
  { contract := fun f =>
      if f = "f" then { allowed := fun std _ _ _ _ _ ev => std = .c17 ∨ ev = .extRet (some (.mk 32 0)) [] }
      else if f = "exit" then { pre := fun std _ _ _ => std = .c17 }
      else Contract.any }

/-- An activation of unit 1 (`add`'s). -/
def actB : Act := Act.start 1 (fd "add" .external .external none) addBody

theorem ofStd_std (e : Std) : (Profile.ofStd e).std = e := rfl

theorem base_is_c17 : Profile.base.std = .c17 ∧ Profile.ofStd .c99 ≠ Profile.base := by
  refine ⟨rfl, fun h => ?_⟩
  cases congrArg Profile.std h

/-- A response the C99 clause forbids, to a call made from the C99
unit, is not allowed. -/
theorem response_c99_caller_checked (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame) (V : Mem) :
    ¬ ContractOK Lmix editionSpec log V (.pending "f" [] [] intTy e c k actA :: stk) (.extRet (some (.mk 32 1)) []) := by
  simp [ContractOK, editionSpec, Lmix, actA, Act.start, Profile.ofStd]

/-- The same response, to the same call made from the C17 unit, is
allowed: in the same link (`actB`), and with the editions swapped
(`actA` under `Lswap`). -/
theorem response_c17_caller_free (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame) (V : Mem) :
    ContractOK Lmix editionSpec log V (.pending "f" [] [] intTy e c k actB :: stk) (.extRet (some (.mk 32 1)) []) ∧
    ContractOK Lswap editionSpec log V (.pending "f" [] [] intTy e c k actA :: stk) (.extRet (some (.mk 32 1)) []) := by
  simp [ContractOK, editionSpec, Lmix, Lswap, actA, actB, Act.start, Profile.base, Profile.ofStd]

/-- And the step that response makes from the C99 unit's call is the
environment's violation, and nothing else. -/
theorem response_c99_caller_envBad (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem) (s' : State) :
    Step Lmix editionSpec log (.wait [.pending "f" [] [] intTy e c k actA] m) (some (.extRet (some (.mk 32 1)) [])) s' →
      s' = .envWrong := by
  intro h
  cases h with
  | extRet hal | extRetNoreturnUB hal =>
    simp [editionSpec, Lmix, actA, Act.start, Profile.ofStd] at hal
  | envBad => rfl
  | asmBad h => simp [AsmViolation] at h
  | envPlaceUB hops _ _ hf => simp [envRespOps] at hops; subst hops; cases hf

/-- That step exists: the response is the environment's violation
(`EnvViolation`'s `extRet` case, by the C99 clause), not an impossible
one. -/
theorem response_c99_caller_envBad_step (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem) :
    Step Lmix editionSpec log (.wait [.pending "f" [] [] intTy e c k actA] m) (some (.extRet (some (.mk 32 1)) []))
      .envWrong :=
  .envBad ⟨rfl, .inr ⟨m, .nil, .inr (.inl (response_c99_caller_checked log e c k [] m))⟩⟩

/-- The same response from the C17 unit's call is no violation. -/
theorem response_c17_caller_no_violation (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem)
    (hbr : ¬ RetBreach log m) :
    ¬ EnvViolation Lmix editionSpec log [.pending "f" [] [] intTy e c k actB] m (.extRet (some (.mk 32 1)) []) := by
  rintro ⟨-, hb | ⟨m₁, hops, hno | hc | ⟨f, args, hist, rt, e', c', k', a, stk', heq, hno⟩ | hr⟩⟩
  · cases hb
  · exact hno "f" [] [] intTy e c k actB [] rfl
  · exact hc (response_c17_caller_free log e c k [] m₁).1
  · cases hops
    cases heq
    exact hno ⟨_, _, .val (.int (k := .int) (n := 4) (by decide) rfl rfl)⟩
  · cases hops
    exact hbr hr

/-- The return of `main`'s step to the environment, in either link. -/
theorem main_ret_step (profile : Nat → Profile) (E : EnvSpec) :
    Step { target := T, profile, units := [unitA, unitB] } E log (.ret (.int 0) .stop actA [] Mem.empty)
      (some (.retOut (some (.mk 32 0)) (fun _ => none))) (.wait [] Mem.empty.recordRet) :=
  .retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
    (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
    (.done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb))
      (s := fun _ => none) (fun _ _ _ _ ⟨hb, _⟩ => by simp [Mem.empty] at hb)

/-- Returning from `main` in the C99 unit is a call of `exit` that its
C99 clause forbids: undefined. -/
theorem main_return_c99_ub :
    CStep Lmix editionSpec (.run (.ret (.int 0) .stop actA [] Mem.empty) log) none (.run .wrong log) :=
  .mainRetUB (main_ret_step log Lmix.profile editionSpec)
    (by simp [editionSpec, Lmix, actA, Act.start, Profile.ofStd])

/-- Nor does it call `exit`: the C99 clause forbids the call. -/
theorem main_return_c99_no_exit (sp : Nat) (s' : CState) :
    ¬ CStep Lmix editionSpec (.run (.ret (.int 0) .stop actA [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0] sp)) s' := by
  intro h
  cases h with
  | step hs => cases hs
  | mainRet _ hpre => simp [editionSpec, Lmix, actA, Act.start, Profile.ofStd] at hpre

/-- In the C17 unit, the same return calls `exit`. -/
theorem main_return_c17_calls_exit :
    CStep Lswap editionSpec (.run (.ret (.int 0) .stop actA [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0] 0))
      (.run (.wait [exitFrame (.mk 32 0) actA] { Mem.empty with handoffViews := Mem.empty.sharedView :: Mem.empty.sharedView :: Mem.empty.handoffViews.tail }) (log ++ [.extCall "exit" [.mk 32 0] 0])) :=
  .mainRet (main_ret_step log Lswap.profile editionSpec)
    (by simp [editionSpec, Lswap, actA, Act.start, Profile.base, Profile.ofStd])

/-- And it has no silent step there, to undefined behaviour or other. -/
theorem main_return_c17_no_ub (s' : CState) :
    ¬ CStep Lswap editionSpec (.run (.ret (.int 0) .stop actA [] Mem.empty) log) none s' := by
  intro h
  cases h with
  | step hs =>
    cases hs with
    | retOutUB _ _ _ _ hno => exact hno ⟨_, _, _, ToAbiRet.withAddrs_none (.val (.int rfl))⟩
    | retOutShareUB _ _ _ _ hno =>
      exact hno ⟨_, _, _, _, ToAbiRet.withAddrs_none (.val (.int rfl)),
        .done fun _ _ _ hb => by simp [Mem.freeAll, Mem.empty, Cont.scopes] at hb⟩
    | retOutRefused _ _ _ _ hno =>
      exact hno ⟨_, _, _, _, .val (.int rfl), .done fun _ _ _ hb => by simp [Mem.freeAll, Mem.empty, Cont.scopes] at hb,
        .done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)⟩
    | retNoreturnUB hn => exact (show ¬ Lswap.NoreturnFn actA.fn by unfold Linked.NoreturnFn; decide) hn
    | retOutMemShareUB _ hd | retOutMemGone _ hd | retOutMemRefused _ hd => cases hd
  | mainRetUB _ hpre => exact hpre (by simp [editionSpec, Lswap, actA, Act.start, Profile.base, Profile.ofStd])
  | mainRetCompUB hs _ =>
    cases hs with
    | retOutRefused _ _ _ _ hno =>
      exact hno ⟨_, _, _, _, .val (.int rfl), .done fun _ _ _ hb => by simp [Mem.freeAll, Mem.empty, Cont.scopes] at hb,
        .done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)⟩
    | retOutMemRefused _ hd => cases hd

/-- The environment's operations during the call (`Step.envStep`), with
the same operations: allowed from the C17 unit's call, where the history
grows, and the environment's violation from the C99 unit's. -/
theorem envStep_c17_caller_steps (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem) :
    Step Lmix editionSpec log (.wait [.pending "f" [] [] intTy e c k actB] m) (some (.envStep []))
      (.wait [.pending "f" [] [.envStep []] intTy e c k actB] m) :=
  .envStep (by simp [editionSpec, Lmix, actB, Act.start, Profile.base, Profile.ofStd]) .nil

theorem envStep_c99_caller_envBad (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem) (s' : State) :
    Step Lmix editionSpec log (.wait [.pending "f" [] [] intTy e c k actA] m) (some (.envStep [])) s' →
      s' = .envWrong := by
  intro h
  cases h with
  | envStep hal => simp [editionSpec, Lmix, actA, Act.start, Profile.ofStd] at hal
  | envBad => rfl
  | asmBad h => simp [AsmViolation] at h
  | envPlaceUB hops _ _ hf => simp [envRespOps] at hops; subst hops; cases hf

/-- That step exists: the operations are the environment's violation
(`EnvViolation`'s `envStep` case, by the C99 clause). -/
theorem envStep_c99_caller_envBad_step (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem) :
    Step Lmix editionSpec log (.wait [.pending "f" [] [] intTy e c k actA] m) (some (.envStep [])) .envWrong :=
  .envBad (.inr ⟨m, .nil, .inr (by simp [ContractOK, editionSpec, Lmix, actA, Act.start, Profile.ofStd])⟩)

/-- The same operations from the C17 unit's call are no violation. -/
theorem envStep_c17_caller_no_violation (e : RExpr) (c : ExprCont) (k : Cont) (m : Mem) :
    ¬ EnvViolation Lmix editionSpec log [.pending "f" [] [] intTy e c k actB] m (.envStep []) := by
  rintro (hb | ⟨m₁, -, hno | hc⟩)
  · cases hb
  · exact hno "f" [] [] intTy e c k actB [] rfl
  · exact hc (by simp [ContractOK, editionSpec, Lmix, actB, Act.start, Profile.base, Profile.ofStd])

/-- `SemTests.L2`'s units in the other order, so that `main` is in unit
1, C99, and unit 0 is C17: the implicit `exit` reads `main`'s unit, not
unit 0. -/
def Lrev : Linked :=
  { target := T, profile := fun u => if u = 1 then Profile.ofStd .c99 else Profile.base, units := [unitB, unitA] }

/-- An activation of `main` in unit 1 of `Lrev`: synthetic, as
`SemTests.actA` is (its body is `addBody`, not the linked `mainBody`);
at its return only the unit, the function and the result matter. -/
def actMain1 : Act := Act.start 1 (fd "main" .external .external none) addBody

theorem main_return_unit1_c99_ub :
    CStep Lrev editionSpec (.run (.ret (.int 0) .stop actMain1 [] Mem.empty) log) none (.run .wrong log) :=
  .mainRetUB (.retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
      (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
      (.done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb))
      (s := fun _ => none) (fun _ _ _ _ ⟨hb, _⟩ => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb))
    (by simp [editionSpec, Lrev, actMain1, Act.start, Profile.ofStd])

theorem main_return_unit1_c99_no_exit (sp : Nat) (s' : CState) :
    ¬ CStep Lrev editionSpec (.run (.ret (.int 0) .stop actMain1 [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0] sp)) s' := by
  intro h
  cases h with
  | step hs => cases hs
  | mainRet _ hpre => simp [editionSpec, Lrev, actMain1, Act.start, Profile.ofStd] at hpre

/-- The same units with `main`'s unit 1 C17 and unit 0 C99: the implicit
`exit` is called, as `main`'s unit's edition, not unit 0's, allows. -/
def Lrev17 : Linked :=
  { target := T, profile := fun u => if u = 1 then Profile.base else Profile.ofStd .c99, units := [unitB, unitA] }

theorem main_return_unit1_c17_calls_exit :
    CStep Lrev17 editionSpec (.run (.ret (.int 0) .stop actMain1 [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0] 0))
      (.run (.wait [exitFrame (.mk 32 0) actMain1] { Mem.empty with handoffViews := Mem.empty.sharedView :: Mem.empty.sharedView :: Mem.empty.handoffViews.tail }) (log ++ [.extCall "exit" [.mk 32 0] 0])) :=
  .mainRet (.retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
      (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
      (.done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb))
      (s := fun _ => none) (fun _ _ _ _ ⟨hb, _⟩ => by simp [Mem.empty] at hb))
    (by simp [editionSpec, Lrev17, actMain1, Act.start, Profile.base, Profile.ofStd])

theorem main_return_unit1_c17_no_ub (s' : CState) :
    ¬ CStep Lrev17 editionSpec (.run (.ret (.int 0) .stop actMain1 [] Mem.empty) log) none s' := by
  intro h
  cases h with
  | step hs =>
    cases hs with
    | retOutUB _ _ _ _ hno => exact hno ⟨_, _, _, ToAbiRet.withAddrs_none (.val (.int rfl))⟩
    | retOutShareUB _ _ _ _ hno =>
      exact hno ⟨_, _, _, _, ToAbiRet.withAddrs_none (.val (.int rfl)),
        .done fun _ _ _ hb => by simp [Mem.freeAll, Mem.empty, Cont.scopes] at hb⟩
    | retOutRefused _ _ _ _ hno =>
      exact hno ⟨_, _, _, _, .val (.int rfl), .done fun _ _ _ hb => by simp [Mem.freeAll, Mem.empty, Cont.scopes] at hb,
        .done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)⟩
    | retNoreturnUB hn => exact (show ¬ Lrev17.NoreturnFn actMain1.fn by unfold Linked.NoreturnFn; decide) hn
    | retOutMemShareUB _ hd | retOutMemGone _ hd | retOutMemRefused _ hd => cases hd
  | mainRetUB _ hpre => exact hpre (by simp [editionSpec, Lrev17, actMain1, Act.start, Profile.base, Profile.ofStd])
  | mainRetCompUB hs _ =>
    cases hs with
    | retOutRefused _ _ _ _ hno =>
      exact hno ⟨_, _, _, _, .val (.int rfl), .done fun _ _ _ hb => by simp [Mem.freeAll, Mem.empty, Cont.scopes] at hb,
        .done (Mem.sharedResolved_of_noShared fun _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)⟩
    | retOutMemRefused _ hd => cases hd

end VerifiedCC.C.SemTestsEdition
