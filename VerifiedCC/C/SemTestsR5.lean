/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR4

/-!
# Regression tests of the C semantics: the third review of PR 21

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse); `scripts/mutation_check.py` checks that they reject their
mutations.

* the top-level caller's contract (`EnvSpec.topLevel`, `ContractOK`):
  for an exported `int f(int x) { return 1 / x; }`, an environment whose
  top-level caller never passes `0` makes the call `f(0)` its own
  contract violation (`toplevel_zero_envBad`: the step to `envWrong`
  exists and is the only one, so it is neither undefined behaviour of the
  units nor a stuck state), while the most general environment may make
  it, into the body whose division is undefined (`toplevel_zero_any`),
  and the restricted one still may call `f(1)` (`toplevel_nonzero_ok`).
-/

namespace VerifiedCC.C.SemTestsR5

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

variable (log : List Event)

/-! ### The top-level caller's contract: `int f(int x) { return 1 / x; }` -/

/-- `int f(int)`. -/
def fTy : FunType := .mk intTy [intTy] false true

/-- `1 / x`. -/
def divNode : ExprNode :=
  .arith .div (.signed 32) (ex (.intConst 1)) (ex (.conv .lvalue (.mk (.var (.local "x")) intTy .lvalue default) false false)) false

def divBody : FunctionBody := { params := #[param "x"], locals := #[], body := .ret (some (ex divNode)) }

def fDecl : FunctionDecl := { fd "f" .external .external (some divBody) with type := fTy }

def unitDiv : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fDecl]

def LD : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitDiv] }

/-- `f`'s block, shared with the environment, at 64. -/
def mD : Mem := mem1 (blk0 1 1 (.function (some 0) "f") .unit (some 64) true)

/-- The environment's top-level caller never passes `0`. -/
def divSpec : EnvSpec := { topLevel := fun _ _ ev => ∀ fa args ops lo top, ev = .callIn fa args ops lo top → args ≠ [.mk 32 0] }

/-- `f(0)` from the top level. -/
def call0 : Event := .callIn 64 [.mk 32 0] [] 0 0

theorem callIn_f : CallInTarget LD mD 64 0 fDecl divBody :=
  ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A top-level call the top-level caller's contract forbids is the
environment's violation**: the step to `envWrong` exists, and every step
on that event goes there (not to `wrong`, through `callInUB`, nor into
`f`'s body). -/
theorem toplevel_zero_envBad :
    Step LD divSpec log (.wait [] mD) (some call0) .envWrong ∧
      ∀ s', Step LD divSpec log (.wait [] mD) (some call0) s' → s' = .envWrong := by
  have hc : ¬ ContractOK LD divSpec log mD.sharedView [] call0 := fun h => h 64 _ [] _ _ rfl rfl
  refine ⟨.envBad (.inr ⟨mD, .nil, .inr ⟨0, _, _, callIn_f, by decide, rfl⟩, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | callIn h => exact absurd h hc
  | callInVol h => exact absurd h hc
  | callInUB h => exact absurd h hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **In the most general environment the call is permitted**, into `f`,
whose body divides by `0`: the safe-program corollary needs the
top-level contract for this `f`. -/
theorem toplevel_zero_any : ContractOK LD EnvSpec.any log mD.sharedView [] call0 ∧ CallInTarget LD mD 64 0 fDecl divBody :=
  ⟨trivial, callIn_f⟩

/-- **The restricted caller may still call `f(1)`.** -/
theorem toplevel_nonzero_ok : ContractOK LD divSpec log mD.sharedView [] (.callIn 64 [.mk 32 1] [] 0 0) := by
  intro fa args ops lo top h
  cases h
  decide

end VerifiedCC.C.SemTestsR5
