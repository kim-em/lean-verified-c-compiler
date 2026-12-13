/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Alloc
import VerifiedCC.Backend.X64.Obj
import VerifiedCC.Bridge.Layout
import VerifiedCC.Compile.Error

/-!
# Emission: frames, calls, and the asm library's program

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Emission*). Given
an `Mx` unit and an assignment per function, emission lays out each
frame (`frameOf`: slots, spill slots, the return address; a
`Bridge.FrameLayout`), writes the prologue (stack growth with a probe of
each new page, as the spike does, so exhaustion faults in the guard),
the epilogue, the System V call sequences (arguments in `rdi`, `rsi`,
`rdx`, `rcx`, `r8`, `r9`, the stack 16-byte aligned at each call, the
result in `rax`) and each instruction's Kraken sequence, and builds the
asm library's program and its model (`Obj`). The frame and call
sequences move to the asm library's proved building blocks when they are
on its `main` (kim-em/lean-x86-64-asm#5).

The only error branch is the final run of the asm library's checker
(`Program.check`), which a proof (`emit_check`, lane E) shows always
passes; so `emit` fails only with an `internal` error proved
unreachable.

**PLACEHOLDER (lane E).** The body returns an internal error.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.Compile

/-- The frame layout emission gives a function under an assignment.
PLACEHOLDER (lane E): an empty frame. -/
def frameOf (_f : Mx.Func) (_a : Assignment) : Bridge.FrameLayout :=
  { size := 0, slotOff := fun _ => none }

/-- Emit one unit. -/
def emit (_o : Opts) (_u : Mx.Unit) (_alloc : Mx.Func → Assignment) : Except CompileError Obj :=
  -- PLACEHOLDER (lane E): emission.
  .error (.internal "emit" "milestone-3 emission is not implemented yet")

end VerifiedCC.Backend.X64
