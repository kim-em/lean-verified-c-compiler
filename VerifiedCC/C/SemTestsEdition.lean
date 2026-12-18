/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Tests of the edition-indexed library clauses

Definitions-only tests, like `SemTests.lean` (whose fixtures they reuse),
of the edition of each unit (`Profile.std`) and the library clauses that
read it (`Contract.pre`, `Contract.allowed`; docs/C-SEMANTICS.md,
*Edition-indexed library clauses*). The fixture is `SemTests.L2`'s two
units linked with mixed editions, unit 0 (which defines `main`) C99 and
unit 1 C17 (`Lmix`), and in the other order (`Lswap`), under a
contract whose clauses tell the editions apart (`editionSpec`):

* a response to a pending call is judged at the edition of the unit the
  call was made from, which the pending frame keeps (`ContractOK`):
  `response_c99_caller_checked`, `response_c17_caller_free`, and the
  step it makes, `response_c99_caller_envBad`;
* the call of `exit` that returning from `main` is, at `main`'s unit's
  edition (`CStep.mainRet`, `CStep.mainRetUB`): `main_return_c99_ub`,
  `main_return_c17_calls_exit`;
* the environment's operations during a call, at the call's edition
  (`Step.envStep`): `envStep_c17_caller_steps`,
  `envStep_c99_caller_envBad`;
* `main` in a later unit (`Lrev`): `main_return_unit1_c99_ub`;
* the edition `Profile.ofStd` sets, and `Profile.base`'s:
  `ofStd_std`, `base_is_c17`.
-/

namespace VerifiedCC.C.SemTestsEdition

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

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
      if f = "f" then { allowed := fun std _ _ _ ev => std = .c17 ∨ ev = .extRet (some (.mk 32 0)) [] }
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
theorem response_c99_caller_checked (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ¬ ContractOK Lmix editionSpec log (.pending "f" [] [] intTy e c k actA :: stk) (.extRet (some (.mk 32 1)) []) := by
  simp [ContractOK, editionSpec, Lmix, actA, Act.start, Profile.ofStd]

/-- The same response, to the same call made from the C17 unit, is
allowed: in the same link (`actB`), and with the editions swapped
(`actA` under `Lswap`). -/
theorem response_c17_caller_free (e : RExpr) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ContractOK Lmix editionSpec log (.pending "f" [] [] intTy e c k actB :: stk) (.extRet (some (.mk 32 1)) []) ∧
    ContractOK Lswap editionSpec log (.pending "f" [] [] intTy e c k actA :: stk) (.extRet (some (.mk 32 1)) []) := by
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

/-- The return of `main`'s step to the environment, in either link. -/
theorem main_ret_step (profile : Nat → Profile) (E : EnvSpec) :
    Step { target := T, profile, units := [unitA, unitB] } E log (.ret (.int 0) .stop actA [] Mem.empty)
      (some (.retOut (some (.mk 32 0)))) (.wait [] Mem.empty) :=
  .retOut (fun _ _ _ _ _ h => by cases h) (.val (.int rfl))
    (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)

/-- Returning from `main` in the C99 unit is a call of `exit` that its
C99 clause forbids: undefined. -/
theorem main_return_c99_ub :
    CStep Lmix editionSpec (.run (.ret (.int 0) .stop actA [] Mem.empty) log) none (.run .wrong log) :=
  .mainRetUB (main_ret_step log Lmix.profile editionSpec)
    (by simp [editionSpec, Lmix, actA, Act.start, Profile.ofStd])

/-- In the C17 unit, the same return calls `exit`. -/
theorem main_return_c17_calls_exit :
    CStep Lswap editionSpec (.run (.ret (.int 0) .stop actA [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0]))
      (.run (.wait [exitFrame (.mk 32 0) actA] Mem.empty) (log ++ [.extCall "exit" [.mk 32 0]])) :=
  .mainRet (main_ret_step log Lswap.profile editionSpec)
    (by simp [editionSpec, Lswap, actA, Act.start, Profile.base, Profile.ofStd])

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

/-- `SemTests.L2`'s units in the other order, so that `main` is in unit
1, C99, and unit 0 is C17: the implicit `exit` reads `main`'s unit, not
unit 0. -/
def Lrev : Linked :=
  { target := T, profile := fun u => if u = 1 then Profile.ofStd .c99 else Profile.base, units := [unitB, unitA] }

/-- `main`'s activation in `Lrev`. -/
def actMain1 : Act := Act.start 1 (fd "main" .external .external none) addBody

theorem main_return_unit1_c99_ub :
    CStep Lrev editionSpec (.run (.ret (.int 0) .stop actMain1 [] Mem.empty) log) none (.run .wrong log) :=
  .mainRetUB (.retOut (fun _ _ _ _ _ h => by cases h) (.val (.int rfl))
      (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb))
    (by simp [editionSpec, Lrev, actMain1, Act.start, Profile.ofStd])

end VerifiedCC.C.SemTestsEdition
