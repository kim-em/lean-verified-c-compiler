/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types

/-!
# The flat layout: the contract between the memory bridge and the back end

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The memory
bridge*). The flat semantics of `Cfg` (lane C) and the semantics of the
machine language `Mx` (lane D) are parameterised by a `FlatLayout`: where
the globals are, and for each function the shape of its frame. The
memory bridge is proved for every layout satisfying its well-formedness
condition (`FlatLayout.WF`, lane C: frames whole words and aligned,
slots inside the frame, aligned to their alignment, disjoint from each
other, from the return address and from the frame's other contents);
the back end (lane E) computes the layout of the code it emits and
proves it well formed. This is the spike's arrangement
(`Spike.Flat.Layout`, `L.overhead = out.frame` in `spike_correct`),
generalised from a per-function overhead with dynamically carved
objects to static slot offsets.

Frame of a function, from its frame base `B` (a multiple of 16: the
caller's stack pointer at the call, rounded down as in the spike):

```
B - 8                 return address
[B - off s, B - off s + size s)
                      slot s, below the return address, inside the frame
B - size              the stack pointer during the body
```

The bytes of the frame that are not slots (spill slots, saved registers,
outgoing arguments in later slices) are the back end's own: the flat
semantics treats them as reserved, so neither the units nor the
environment may access them (the spike's `StackReserved`).

Owner: lane C (types and `WF`); lane E produces values of these types.
-/

namespace VerifiedCC.Bridge

open VerifiedCC.IR

/-- The frame of one function. -/
structure FrameLayout where
  /-- Bytes from the frame base to the stack pointer during the body. -/
  size : Nat
  /-- The offset below the frame base of the start of each slot's range
  (`B - off s` is the slot's address). -/
  slotOff : SlotId → Option Nat

/-- The layout of a linked program in flat memory. Symbols are named as
in the linked image (unit-qualified for internal symbols). -/
structure FlatLayout where
  /-- The address of each object and function symbol. -/
  symAddr : String → Option Nat
  /-- The frame of each function defined by the units. -/
  frame : String → Option FrameLayout
  /-- The lowest address of the stack (`Image.stackLo`); the guard is
  below it. -/
  stackLo : Nat

end VerifiedCC.Bridge
