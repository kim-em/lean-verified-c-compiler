/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.Libc.Stdio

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

`Libc.noEntryAlloc` (docs/design/TRACKER-THEOREMS.md, section 3.5), alone
over `hostedTopAt 64` and composed with `hostedTopS 64 200`'s `stdout`
restriction:

* a read-free call in that allocates is admitted by `hostedTopAt` and
  refused by `noEntryAlloc` (`at_entry_alloc_ok`, `noEntry_alloc_refused`),
  whatever the other operations (`noEntry_alloc_late_refused`: the
  allocation after an output);
* a call in with no allocation is admitted, outputs and writes included
  (`noEntry_ok`), and the address and the single entry are still
  `hostedTopAt`'s (`noEntry_other_entry`);
* the restriction is the entry's only: an `.exit` whose operations
  allocate is admitted as by `hostedTopAt`, which still restricts it
  otherwise (`noEntry_exit_alloc_ok`);
* composed with `hostedTopS`, both restrictions hold: the entry's
  allocation is refused, and so is its write to `stdout`, while a write
  elsewhere with no allocation is admitted (`noEntryS_alloc_refused`,
  `noEntryS_stdout_refused`, `noEntryS_ok`); `hostedTopS` alone admits
  the allocation (`hostedTopS_alloc_ok`); at the `.exit` after `main`'s
  return, an allocation is admitted and a write to `stdout` still refused
  (`noEntryS_exit_alloc_ok`, `noEntryS_exit_stdout_refused`).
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

/-! ### No allocation at the entry -/

/-- **`hostedTopAt` admits a read-free entry that allocates.** -/
theorem at_entry_alloc_ok (V : SharedView) : Libc.hostedTopAt 64 [] V V (.callIn 64 [] [.alloc 4096 16] 0 0) := by
  simp [Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

/-- **`noEntryAlloc` refuses it.** -/
theorem noEntry_alloc_refused (V : SharedView) :
    ¬ Libc.noEntryAlloc (Libc.hostedTopAt 64) [] V V (.callIn 64 [] [.alloc 4096 16] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.NoAllocs]

/-- An allocation after other operations is refused too. -/
theorem noEntry_alloc_late_refused (V : SharedView) :
    ¬ Libc.noEntryAlloc (Libc.hostedTopAt 64) [] V V (.callIn 64 [] [.output 1 65, .alloc 4096 16] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.NoAllocs]

/-- **An entry with no allocation is admitted.** -/
theorem noEntry_ok (V : SharedView) :
    Libc.noEntryAlloc (Libc.hostedTopAt 64) [] V V (.callIn 64 [] [.output 1 65, .write 300 0] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.NoAllocs, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

/-- The address and the single entry are `hostedTopAt`'s. -/
theorem noEntry_other_entry (V : SharedView) (sn : Snapshot) :
    ¬ Libc.noEntryAlloc (Libc.hostedTopAt 64) [] V V (.callIn 80 [] [] 0 0) ∧
      ¬ Libc.noEntryAlloc (Libc.hostedTopAt 64) [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] V V
        (.callIn 64 [] [] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.hostedTopAt, Libc.hostedTop]

/-- **`noEntryAlloc` does not restrict the `.exit`**: one whose
operations allocate is admitted, as by `hostedTopAt`. -/
theorem noEntry_exit_alloc_ok (sn : Snapshot) :
    Libc.noEntryAlloc (Libc.hostedTopAt 64) [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] mT.sharedView
      mT.sharedView (.exit 0 [.alloc 4096 16]) := by
  simp only [Libc.noEntryAlloc, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]
  exact ⟨⟨[.callIn 64 [] [] 0 0], sn, rfl⟩, by simp⟩

/-- `hostedTopS` alone admits an entry that allocates. -/
theorem hostedTopS_alloc_ok (V : SharedView) : Libc.hostedTopS 64 200 [] V V (.callIn 64 [] [.alloc 4096 16] 0 0) := by
  simp [Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]

/-- **Composed with `hostedTopS`, the entry's allocation is refused**. -/
theorem noEntryS_alloc_refused (V : SharedView) :
    ¬ Libc.noEntryAlloc (Libc.hostedTopS 64 200) [] V V (.callIn 64 [] [.alloc 4096 16] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.NoAllocs]

/-- **and so is its write to `stdout`**. -/
theorem noEntryS_stdout_refused (V : SharedView) :
    ¬ Libc.noEntryAlloc (Libc.hostedTopS 64 200) [] V V (.callIn 64 [] [.write 203 0] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.hostedTopS, Libc.StdoutRange]

/-- A write elsewhere, with no allocation, is admitted. -/
theorem noEntryS_ok (V : SharedView) :
    Libc.noEntryAlloc (Libc.hostedTopS 64 200) [] V V (.callIn 64 [] [.write 300 0] 0 0) := by
  simp [Libc.noEntryAlloc, Libc.NoAllocs, Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads,
    Libc.StdoutRange]

/-- At the `.exit` after `main`'s return, the composed caller admits an
allocation … -/
theorem noEntryS_exit_alloc_ok (sn : Snapshot) :
    Libc.noEntryAlloc (Libc.hostedTopS 64 200) [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn] mT.sharedView
      mT.sharedView (.exit 0 [.alloc 4096 16]) := by
  simp only [Libc.noEntryAlloc, Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads]
  exact ⟨⟨⟨[.callIn 64 [] [] 0 0], sn, rfl⟩, by simp⟩, by simp⟩

/-- … and still refuses a write to `stdout` there. -/
theorem noEntryS_exit_stdout_refused (sn : Snapshot) :
    ¬ Libc.noEntryAlloc (Libc.hostedTopS 64 200) [.callIn 64 [] [] 0 0, .retOut (some (.mk 32 0)) sn]
      mT.sharedView mT.sharedView (.exit 0 [.write 203 0]) := by
  simp [Libc.noEntryAlloc, Libc.hostedTopS, Libc.StdoutRange]

end VerifiedCC.C.SemTestsHostedTopAt
