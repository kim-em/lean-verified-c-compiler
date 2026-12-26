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

The cursors are the System V ones `C.vaFixed` computes (the trusted
entry rule `C.CallStep.internalVa` requires a System V `va_list`); the
target supplies the parameters' classes (`C.vaClass T`). At another
target these are the System V algorithm over that target's classes, not
that target's own `va_list` (AAPCS64's is F3's).

* At x86-64 and at `aarch64_linux`, `int f(int a, double d, ...)` has
  one parameter of the INTEGER class and one of the SSE class, so (8,
  `48 + 16 = 64`, 0): the two targets class these types alike.
* Test-only fixture targets, which are not real targets: `T16`
  (x86-64's with a 16-byte `int`) classes a named `int` in two general
  registers, so `vaOf` gives `gp_offset` 16 there and 8 at x86-64; four
  named `int`s spill the fourth to the overflow area at `T16` (48, 48,
  16) and not at x86-64 (32, 48, 0); `T24` (a 24-byte `int`) gives the
  `int` no class, so `vaOf` is an error there and not at x86-64.
* The lowering passes its target to `vaOf` (`funcScalar`): at `TP16`
  (x86-64's with a 16-byte pointer), `int f(int *p, ...)` records (16,
  48, 0), and (8, 48, 0) at x86-64 (`Proof.Lower.func_va` proves the
  agreement for every target).
-/

namespace VerifiedCC.IR.Lc.LowerTestsVaTarget

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.IR.Lc.LowerTestsRetMem

def srcV : String := "int f(int a, double d, ...) { return a; }"

/-- The variadic record of `f` of a source at the target `T`. -/
def vaAt (T : Target) (src : String) : Option (Except CompileError (Option (Nat × Nat × Nat))) :=
  (defOf src "f").map fun (p, d, b) => Lower.vaOf T p.enums d b

/-- x86-64's target with a 16-byte `int` (a test-only fixture, not a
real target). -/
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

-- The overflow cursor: the fourth `int` spills at `T16` only.
def src4 : String := "int f(int a, int b, int c, int d, ...) { return a; }"
#guard (vaAt Target.x86_64_linux src4).bind (·.toOption) = some (some (32, 48, 0))
#guard (vaAt T16 src4).bind (·.toOption) = some (some (48, 48, 16))

/-- x86-64's target with a 24-byte `int` (a test-only fixture): no
INTEGER-class layout for it (`C.vaWords`). -/
def T24 : Target :=
  { Target.x86_64_linux with
    intLayout := fun k => match k with
      | .int | .uint => ⟨24, 8⟩
      | k => Target.x86_64_linux.intLayout k }

/-- `vaOf`'s result is an error (the source parsed and has `f`). -/
def vaErr (T : Target) (src : String) : Bool :=
  match vaAt T src with
  | some (.error _) => true
  | _ => false

-- A named `int` of no class at `T24`: an error there, offsets at x86-64.
#guard vaErr T24 srcV
#guard !vaErr Target.x86_64_linux srcV

/-- x86-64's target with a 16-byte pointer (a test-only fixture). -/
def TP16 : Target := { Target.x86_64_linux with pointer := ⟨16, 16⟩ }

-- The lowering's target reaches `vaOf`: a named pointer takes two
-- general registers at `TP16`, one at x86-64.
def srcP : String := "int f(int *p, ...) { return 0; }"
#guard ((defOf srcP "f").bind fun (p, d, b) => (Lower.func TP16 p.view d b).toOption).map (·.va) =
  some (some (16, 48, 0))
#guard ((defOf srcP "f").bind fun (p, d, b) => (Lower.func Target.x86_64_linux p.view d b).toOption).map (·.va) =
  some (some (8, 48, 0))

-- A definition that is not variadic has no record, at any target.
#guard (vaAt T16 "int f(int a) { return a; }").bind (·.toOption) = some none

end VerifiedCC.IR.Lc.LowerTestsVaTarget
