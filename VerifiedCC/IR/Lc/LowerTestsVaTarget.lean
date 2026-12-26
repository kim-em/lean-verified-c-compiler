/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTestsRetMem

/-!
# The variadic record at the lowering's target (docs/design/AARCH64.md, R7-ii)

`Lower.vaOf` computes a variadic definition's initial `gp_offset`,
`fp_offset` and overflow offset past its named parameters by `C.vaFixed`
at the lowering's target, as `C.CallStep.internalVa` does at the
program's (`C.vaFixed L.target`), not at x86-64's whatever the target.

* At x86-64 and at AArch64, `int f(int a, double d, ...)` takes one
  general register (8) and one vector register (`48 + 16 = 64`), with no
  stack bytes: the two targets class these types alike.
* A fixture target (`T16`: x86-64's with a 16-byte `int`, not a real
  target) classes the named `int` in two general registers, so `vaOf`
  gives `gp_offset` 16 there and 8 at x86-64: `vaOf` reads its target.
* A lowered variadic definition at x86-64 records `vaOf`'s offsets
  (`Proof.Lower.func_va` proves this for every target).
-/

namespace VerifiedCC.IR.Lc.LowerTestsVaTarget

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.IR.Lc.LowerTestsRetMem

def srcV : String := "int f(int a, double d, ...) { return a; }"

/-- The variadic record of `f` of a source at the target `T`. -/
def vaAt (T : Target) (src : String) : Option (Except CompileError (Option (Nat × Nat × Nat))) :=
  (defOf src "f").map fun (p, d, b) => Lower.vaOf T p.enums d b

/-- x86-64's target with a 16-byte `int` (a test fixture). -/
def T16 : Target :=
  { Target.x86_64_linux with
    intLayout := fun k => match k with
      | .int | .uint => ⟨16, 16⟩
      | k => Target.x86_64_linux.intLayout k }

-- x86-64, AArch64, and the fixture target.
#guard (vaAt Target.x86_64_linux srcV).bind (·.toOption) = some (some (8, 64, 0))
#guard (vaAt Target.aarch64_linux srcV).bind (·.toOption) = some (some (8, 64, 0))
#guard (vaAt T16 srcV).bind (·.toOption) = some (some (16, 64, 0))

-- The lowered `f` at x86-64 (without the floats flag, so an integer
-- source) records `vaOf`'s offsets.
#guard (vaAt Target.x86_64_linux "int f(int a, long b, ...) { return a; }").bind (·.toOption) = some (some (16, 48, 0))
#guard (funcOf "int f(int a, long b, ...) { return a; }" "f").map (·.va) = some (some (16, 48, 0))

-- A definition that is not variadic has no record, at any target.
#guard (vaAt T16 "int f(int a) { return a; }").bind (·.toOption) = some none

end VerifiedCC.IR.Lc.LowerTestsVaTarget
