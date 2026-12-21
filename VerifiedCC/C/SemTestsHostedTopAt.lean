/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCCSpec.C.Libc

/-!
# Regression tests of the C semantics: `Libc.hostedTopAt`

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse); `scripts/mutation_check.py` checks that they reject their
mutations.

A unit exports two functions of the same shape, `int main(void)` (its
block at 64) and `int helper(void)` (at 80). In the environment whose
top-level caller is `Libc.hostedTopAt 64`:

* the call in at `helper`'s address is the environment's violation: the
  step to `envWrong` exists and is the only one (`at_helper_envBad`), so
  it is neither undefined behaviour of the units nor a call into
  `helper`;
* `Libc.hostedTop` itself permits that call (`hostedTop_helper_ok`), so
  the address is what refuses it;
* the call in at `main`'s address is permitted (`at_main_ok`), a second
  call in at `main` is not (`at_main_twice`), and the `.exit` after
  `main`'s return is `hostedTop`'s (`at_exit_ok`, `at_exit_wrong`);
* the address is the parameter's, not a constant: `hostedTopAt 96`
  admits 96 and refuses both 64 and 80, an address below it
  (`at_other_entry`).
-/

namespace VerifiedCC.C.SemTestsHostedTopAt

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

/-- `int (void)`. -/
def vTy : FunType := .mk intTy [] false true

/-- `return k;` with no parameters. -/
def retBody (k : Int) : FunctionBody := { params := #[], locals := #[], body := .ret (some (ex (.intConst k))) }

def mainDecl : FunctionDecl := { fd "main" .external .external (some (retBody 0)) with type := vTy }
def helperDecl : FunctionDecl := { fd "helper" .external .external (some (retBody 1)) with type := vTy }

def unitTwo : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[mainDecl, helperDecl]

def LT : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitTwo] }

/-- `main`'s block 0 at 64 and `helper`'s block 1 at 80, both shared. -/
def mT : Mem :=
  { mem1 (blk0 .untyped 1 1 (.function (some 0) "main") .unit (some 64) true) with
    blocks := fun b =>
      if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "main") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 1 1 (.function (some 0) "helper") .unit (some 80) true)
      else none,
    next := 2 }

/-- The top-level caller entering at `main`'s address, 64. -/
def atSpec : EnvSpec := { topLevel := Libc.hostedTopAt 64 }

/-- The unrestricted hosted caller. -/
def anySpec : EnvSpec := { topLevel := Libc.hostedTop }

/-- The call in at `helper`, with no arguments. -/
def callHelper : Event := .callIn 80 [] [] 0 0

theorem callIn_helper : CallInTarget LT mT 80 0 helperDecl (retBody 1) :=
  ⟨1, _, "helper", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A call in at another function of `main`'s shape is the environment's
violation**: the step to `envWrong` exists, and every step on that event
goes there (not into `helper`'s body). -/
theorem at_helper_envBad :
    Step LT atSpec [] (.wait [] mT) (some callHelper) .envWrong ∧
      ∀ s', Step LT atSpec [] (.wait [] mT) (some callHelper) s' → s' = .envWrong := by
  have hc : ¬ ContractOK LT atSpec [] mT [] callHelper := fun h => by
    simp [ContractOK, atSpec, Libc.hostedTopAt, callHelper] at h
  refine ⟨.envBad (.inr ⟨mT, .nil, .inr ⟨0, _, _, callIn_helper, by decide, rfl⟩, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | callIn h => exact absurd h hc
  | callInVol h => exact absurd h hc
  | callInUB h => exact absurd h hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **`hostedTop` permits the call in at `helper`**: the restriction is
`hostedTopAt`'s address alone. -/
theorem hostedTop_helper_ok : ContractOK LT anySpec [] mT [] callHelper := by
  simp [ContractOK, anySpec, Libc.hostedTop, callHelper, Libc.NoReads, Mem.histView, histViewOf]

/-- **The call in at `main`'s address is permitted.** -/
theorem at_main_ok : ContractOK LT atSpec [] mT [] (.callIn 64 [] [] 0 0) := by
  simp [ContractOK, atSpec, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads, Mem.histView, histViewOf]

/-- **No second call in, even at `main`.** -/
theorem at_main_twice (sn : Snapshot) :
    ¬ Libc.hostedTopAt 64 [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] mT.sharedView mT.sharedView (.callIn 64 [] [] 0 0) := by
  simp [Libc.hostedTopAt, Libc.hostedTop]

/-- **`exit` with `main`'s value after its return** is allowed, as by
`hostedTop`. -/
theorem at_exit_ok (sn : Snapshot) :
    Libc.hostedTopAt 64 [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] mT.sharedView mT.sharedView (.exit 0 []) := by
  simp only [Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]
  exact ⟨⟨[.callIn 64 [] [] 0 0], sn, rfl⟩, by simp⟩

/-- **`exit` with another value is not.** -/
theorem at_exit_wrong (sn : Snapshot) :
    ¬ Libc.hostedTopAt 64 [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] mT.sharedView mT.sharedView (.exit 1 []) := by
  rintro ⟨⟨pre, sn', h⟩, -⟩
  have h2 := congrArg List.getLast? h
  simp at h2

/-- **The address is `fm`'s**: entering at 96, the call in at 96 is
allowed, and those at 64 and 80, below it, are not. -/
theorem at_other_entry (V : SharedView) :
    Libc.hostedTopAt 96 [] V V (.callIn 96 [] [] 0 0) ∧ ¬ Libc.hostedTopAt 96 [] V V (.callIn 64 [] [] 0 0) ∧
      ¬ Libc.hostedTopAt 96 [] V V (.callIn 80 [] [] 0 0) := by
  simp [Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

end VerifiedCC.C.SemTestsHostedTopAt
