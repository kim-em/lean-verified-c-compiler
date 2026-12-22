/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Emit

/-!
# Tests of emission's call checks (`Backend/X64/Emit.lean`)

Definition-only regression tests, independent of the proofs
(`Proof/Emit`). `callArgsOk` bounds a call's arguments by class: at
most `maxArgs` (22) INTEGER ones, six in registers and 16 eightbytes on
the stack, in the 128-byte outgoing area, and at most `maxSse` (8) SSE
ones, all in registers. A variadic callee's overflow area is at the
caller's stack pointer, in that outgoing area, so these caps keep it
within 16 eightbytes (`Proof.Emit.va_osz_le`, varargs-defs 1a-ii):

* `callArgsOk_int_caps`: a direct call with 22 INTEGER arguments passes
  and one with 23 (17 stack eightbytes) does not, and likewise through a
  pointer;
* `callArgsOk_sse_caps`: 8 SSE arguments beside 22 INTEGER ones pass,
  9 do not;
* `unitChecks_vaFixed`: `unitChecks` (through `vaFixedOk`) accepts a
  unit whose variadic function `void vf(int, ...)` records the fixed
  offsets of its named `int`, `(8, 48, 0)`, and refuses the same unit
  recording `(8, 32, 0)` (`IR/Cfg/SemTests.gVaBad`'s offsets); a
  function that is not variadic passes;
* `stackParams_seventh`: the seventh named INTEGER parameter is the
  first stack parameter.
-/

namespace VerifiedCC.Backend.X64.EmitTests

open VerifiedCC.IR VerifiedCC.Backend.X64

/-- `n` INTEGER arguments (`int`s), in registers `0..n-1`. -/
def intArgsN (n : Nat) : List Mx.Arg :=
  (List.range n).map fun i => { w := .b32, signed := true, reg := ⟨i⟩, flt := false }

/-- `n` SSE arguments (`double`s), in registers `100..100+n-1`. -/
def sseArgsN (n : Nat) : List Mx.Arg :=
  (List.range n).map fun i => { w := .b64, signed := true, reg := ⟨100 + i⟩, flt := true }

/-- The callee: a variadic function's symbol (the check is by the
arguments alone). -/
def vf : SymRef := { name := "vf" }

theorem callArgsOk_int_caps :
    callArgsOk (.call vf (intArgsN 22) (some (.b32, true, some ⟨200⟩))) = true ∧
      callArgsOk (.call vf (intArgsN 23) (some (.b32, true, some ⟨200⟩))) = false ∧
      callArgsOk (.callInd ⟨300⟩ (intArgsN 22) none) = true ∧
      callArgsOk (.callInd ⟨300⟩ (intArgsN 23) none) = false := by
  decide

theorem callArgsOk_sse_caps :
    callArgsOk (.call vf (intArgsN 22 ++ sseArgsN 8) none) = true ∧
      callArgsOk (.call vf (intArgsN 2 ++ sseArgsN 9) none) = false := by
  decide

/-- `void vf(int, ...) { }` at Mx, recording the variadic offsets `va`. -/
def vfM (va : Option (Nat × Nat × Nat)) : Mx.Func :=
  { name := { name := "vf" }, sig := { params := [.cint], ret := none }, slots := [], params := [(.b32, ⟨0⟩)],
    entry := 0, blocks := [(0, { params := [], body := [], term := .ret none })], va := va }

/-- A unit of `vfM va` alone. -/
def vaU (va : Option (Nat × Nat × Nat)) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [], funcs := [vfM va] }

theorem unitChecks_vaFixed :
    unitChecks (vaU (some (8, 48, 0))) [] = true ∧ unitChecks (vaU (some (8, 32, 0))) [] = false ∧
      unitChecks (vaU none) [] = true := by
  decide

/-- `void vf7(int, int, int, int, int, int, int, ...) { }` at Mx: the
seventh named `int` is a stack argument, so its fixed offsets are
`gp_offset` 48, `fp_offset` 48 and overflow offset 8 (`fvaFix`). -/
def vf7M (va : Option (Nat × Nat × Nat)) : Mx.Func :=
  { name := { name := "vf7" }, sig := { params := List.replicate 7 .cint, ret := none }, slots := [],
    params := (List.range 7).map (fun i => (.b32, ⟨i⟩)),
    entry := 0, blocks := [(0, { params := [], body := [], term := .ret none })], va := va }

/-- A unit of `vf7M va` alone. -/
def va7U (va : Option (Nat × Nat × Nat)) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [], funcs := [vf7M va] }

/-- **Each cursor of the recorded offsets is checked** (`vaFixedOk`):
for `vf7`, `(48, 48, 8)` passes, and a wrong `gp_offset` (40) or a wrong
overflow offset (0, as if the seventh named `int` were not on the
stack) is refused, each with the other cursors right. -/
theorem unitChecks_vaFixed_cursors :
    unitChecks (va7U (some (48, 48, 8))) [] = true ∧ unitChecks (va7U (some (40, 48, 8))) [] = false ∧
      unitChecks (va7U (some (48, 48, 0))) [] = false := by
  decide

/-- **The seventh named INTEGER parameter arrives on the stack**, in the
caller's first outgoing eightbyte (`stackParams`, whose `j`-th is at entry
`rsp + 8 + 8 j`): for seven `int`s and a `double`, the seventh `int` alone,
as the flat entry's `.ovf 0` (`FlatTests.va_overflow_after_named_stack`),
so a variadic callee's trailing INTEGER arguments start one eightbyte up. -/
theorem stackParams_seventh :
    stackParams ((List.range 7).map (fun i => (Bits.b32, (⟨i⟩ : Mx.VReg))) ++ [(.b64, ⟨7⟩)])
      (List.replicate 7 false ++ [true]) = [(.b32, ⟨6⟩)] := by
  decide

end VerifiedCC.Backend.X64.EmitTests
