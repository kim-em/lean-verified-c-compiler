/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ClosedAtTests

/-!
# Tests of the lowering that keeps retained declarations

`LowersAt` with retained lists that are not empty (`Profiles.retained`,
`lowerKAt`), on units the intake accepts. Unused declarations stand in
for the retained ones, since the intake still refuses commons. An unused
declaration of `x` with no initialiser and the storage-class specifier
for external declarations is no definition (C17 6.9.2p2).

* **Which unit retains.** Unit 0 declares `x`, unused, then has `int a;`.
  Unit 1 declares `x`, unused, then has `int b;`.
  - When unit 1 retains `x`, the linked static objects are `a, x, b`.
    The lowered units' symbols match them (`lower_symsAt`; `one_statics`,
    `one_lc_syms`), and `b` of unit 1 is block 2 on both sides
    (`one_resolve_b`, `one_resolve_b_eq`). Unit 1's lowering has the
    global `x` (`one_globals`).
  - When unit 0 retains `x` instead, `x` comes before `a`, and `a` is
    block 1 (`zero_statics`, `zero_resolve_a`).
  - When nothing is retained, the symbols are `a, b`, and `b` is block 1
    (`nil_statics`, `nil_resolve_b`).
* **The intake comes first.** `ClosedAtTests.cUnit` with the incomplete
  an unused declaration of the incomplete array `int arr[]` added. Retaining `arr` without the floats
  slice, the intake refuses the unit (`.rejected`), before the lowering
  could fail on the array's size (`keep_refused_false`). With the floats
  slice the intake accepts the unit, and lowering the retained
  incomplete array fails (`keep_size_true`). Without the retention the
  unit lowers (`nokeep_true`).
-/

namespace VerifiedCC.Proof.Lower.RetainedTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem
open VerifiedCC.Proof.Lower.ClosedAtTests (pos0 intTy cUnit)

/-- An `int` object of external linkage at status `st`. -/
def gI (n : String) (st : DefStatus) : GlobalVar :=
  { name := n, symbol := n, type := intTy, linkage := .external, status := st, threadLocal := false, align := 4,
    loc := pos0 }

def U0 : Program := { (default : Program) with target := "x86_64-linux", globals := #[gI "x" .declaration, gI "a" .tentative] }
def U1 : Program := { (default : Program) with target := "x86_64-linux", globals := #[gI "x" .declaration, gI "b" .tentative] }

/-- The lowering of a unit, retaining `k`, or no unit. -/
def low (k : List String) (p : Program) : Lc.Unit := match lowerKAt true k p with
  | .ok U => U
  | .error _ => { target := "", syms := [], strs := [], globals := [], decls := [], funcs := [] }

theorem low_ok (k : List String) (p : Program) (h : (lowerKAt true k p).isOk = true) :
    lowerKAt true k p = .ok (low k p) := by
  unfold low; revert h; cases lowerKAt true k p with
  | ok U => intro _; rfl
  | error e => intro h; cases h

/-- The units, unit `u` retaining `R u`, and their lowering. -/
def lows (R : Nat → List String) : List Lc.Unit := [low (R 0) U0, low (R 1) U1]

theorem lowers (R : Nat → List String) (h0 : (lowerKAt true (R 0) U0).isOk = true)
    (h1 : (lowerKAt true (R 1) U1).isOk = true) : LowersAt true false R [U0, U1] (lows R) :=
  .cons (low_ok _ _ h0) (.cons (low_ok _ _ h1) .nil)

/-! ### Unit 1 retains `x` -/

def R1 : Nat → List String := fun u => if u = 1 then ["x"] else []

instance P1 : Profiles [U0, U1] := { profile := fun _ => C.Profile.base, retained := R1 }

theorem one_lowers : LowersAt true false (Profiles.retained [U0, U1]) [U0, U1] (lows R1) :=
  lowers R1 (by decide +kernel) (by decide +kernel)

theorem one_statics : (srcL [U0, U1]).statics = [⟨none, "a"⟩, ⟨none, "x"⟩, ⟨none, "b"⟩] := by decide +kernel

/-- The lowered units' symbols are the link's static objects (`lower_symsAt`). -/
theorem one_lc_syms : Lc.syms (lows R1) = (srcL [U0, U1]).statics :=
  lower_symsAt one_lowers

theorem one_globals : (low (R1 1) U1).globals.map (·.name.name) = ["x", "b"] := by decide +kernel

theorem one_resolve_b : Lc.resolve (lows R1) 1 { name := "b" } = some 2 := by decide +kernel

/-- `b` resolves to the C semantics' block (`resolve_refOfAt`). -/
theorem one_resolve_b_eq : Lc.resolve (lows R1) 1 (Lower.refOf "b" .external) = (srcL [U0, U1]).resolve 1 "b" :=
  resolve_refOfAt (T := Target.x86_64_linux) one_lowers (u := 1) rfl (by decide +kernel)

theorem one_resolve_b_c : (srcL [U0, U1]).resolve 1 "b" = some 2 := by decide +kernel

/-! ### Unit 0 retains `x`, and nothing is retained -/

def R0 : Nat → List String := fun u => if u = 0 then ["x"] else []

theorem zero_statics :
    ({ target := Target.x86_64_linux, units := [U0, U1], profile := fun _ => C.Profile.base, retained := R0 } :
      C.Linked).statics = [⟨none, "x"⟩, ⟨none, "a"⟩, ⟨none, "b"⟩] := by decide +kernel

theorem zero_resolve_a : Lc.resolve (lows R0) 0 { name := "a" } = some 1 := by decide +kernel

theorem nil_statics :
    ({ target := Target.x86_64_linux, units := [U0, U1], profile := fun _ => C.Profile.base } : C.Linked).statics =
      [⟨none, "a"⟩, ⟨none, "b"⟩] := by decide +kernel

theorem nil_resolve_b : Lc.resolve (lows fun _ => []) 1 { name := "b" } = some 1 := by decide +kernel

/-! ### The intake comes first -/

/-- A declaration of `arr`, an incomplete array of `int`, unused. -/
def gArr : GlobalVar :=
  { gI "arr" .declaration with type := .mk (.array intTy .incomplete) {} none }

def cArr : Program := { cUnit with globals := #[gArr] }

/-- The kind of a lowering's result: `0` for a lowering, `1` for the
intake's refusal, `2` for another error. -/
def kind : Except CompileError Lc.Unit → Nat
  | .ok _ => 0
  | .error (.rejected _) => 1
  | .error _ => 2

theorem keep_refused_false : kind (lowerKAt false ["arr"] cArr) = 1 := by decide +kernel
theorem keep_size_true : kind (lowerKAt true ["arr"] cArr) = 2 := by decide +kernel
theorem nokeep_true : kind (lowerKAt true [] cArr) = 0 := by decide +kernel

end VerifiedCC.Proof.Lower.RetainedTests
