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
  9 do not.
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

end VerifiedCC.Backend.X64.EmitTests
