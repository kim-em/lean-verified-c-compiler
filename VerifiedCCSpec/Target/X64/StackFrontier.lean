/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open

/-!
# The stack frontier (milestone 11, S1b2)

PLAN.md, *Hardening options*: under `-fstack-clash-protection` "the
probes provably never skip the guard page the stack premise assumes".
The stack premise is the modelled stack `[stackLo, top)` with the guard
`[guardLo, stackLo)` below it, at least `guardMin` bytes wide
(`Open.Boundary.guard`) and unmapped (`X64.Loaded.guard` of the initial
state).

`StackFrontier I s ctl h` is the guarantee at one running state of the
open process (docs/design/HARDENING.md, section 3, in plan PR #758): every step from it to
a running state leaves `%rsp` at or above `stackLo`, or in the guard at
an instruction of our code that has a step and every step of which is
the permitted guard fault (`Open.Step.guard`: a refused access whose
first unmapped byte is in the guard, by a stack access, and, for a
write, whose whole refused span contains no address of an image
read-only range, `SpanWritable`; otherwise the write is `failHw`). A step that
faults, traps or fails reaches no running state, and nothing is claimed
of it. So compiled code never moves `%rsp` below `stackLo` and continues
from there: either `%rsp` stays at or above `stackLo` (a step to a
running state, so not one that faults), or the very next instruction
faults in the guard.

`CodeAt I ctl j ds` says where the guarantee is asked: the directives
`ds` (a code section's model, `ObjSection.dirs`) are the executable's at
indices `[j, j + ds.length)`, and each instruction among them is sized
and runs there as an instruction of our code (`Fetch`, `OurCode`, and
not, when `ctl`'s head is a pending call in's frame, that frame's
return address: `InnerRet`). The statement
about the compiler (`Main.StackFrontierStatement`,
`VerifiedCCSpec/Hardening.lean`) asks `StackFrontier` at every state at
an instruction of a code section of a compiled object placed so, with
the guard at least `guardMin` bytes wide, the memory canonical
(`X64.Canonical`: without it `top` could be `2 ^ 64 - 1`, and an `add`
from `%rsp = 2 ^ 64 - 8` would wrap below the guard), `%rsp` in
`[stackLo, top]` and the guard unmapped in the state's own memory (the
guard's width alone is not enough, and `X64.Loaded.guard` speaks of the
initial state only); `VerifiedCCSpec/Hardening.lean` lists them all.
-/

namespace VerifiedCC.Target.Open

open VerifiedCC.Target.X64

/-- **Code placed and runnable in the open image**: the directives `ds`
are the executable's at indices `[j, j + ds.length)`; the executable ends
in the canonical lower half (its start address plus the sum of its
directives' sizes is at most `2 ^ 47`, as `X64.Loaded.extent` asks), so
distinct sized positions have distinct addresses; and each instruction
among `ds` has a positive size, and at its address the directives may be
fetched (`Fetch`), the address is in our code (`OurCode`) and it is not
the return address of `ctl`'s head when that head is a pending call in's
frame (`InnerRet`). So the
open process runs each such instruction by `Step.exec` and its fault
rules, and the instruction run after one that falls through is the next
instruction of `ds` when no directive of positive size lies between. -/
structure CodeAt (I : Image) (ctl : List Ctl) (j : Nat) (ds : List (Kraken.Sized Directive)) : Prop where
  placed : ∀ m, m < ds.length → I.base.exe.program[j + m]? = ds[m]?
  extent : I.base.exe.startAddr.toBitVec.toNat + (I.base.exe.program.map (·.size)).sum ≤ 2 ^ 47
  instr : ∀ m c i, ds[m]? = some c → c.directive = .instr i →
    0 < c.size ∧ Fetch I.base (I.base.exe.addrOf (j + m)) ∧ OurCode I (I.base.exe.addrOf (j + m)) ∧
      ¬ InnerRet ctl (I.base.exe.addrOf (j + m))

/-- **The stack frontier at a running state** `s` (with control stack
`ctl` and heap `h`): every step of the open process from it to a running
state `s'` leaves `%rsp` (as an unsigned address) at or above `stackLo`,
or in the guard `[guardLo, stackLo)` at an address of our code from
which a step to the permitted fault (`Step.guard`) exists and every step
is to it. -/
def StackFrontier (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) : Prop :=
  ∀ l s' ctl' h', Step I (.run s ctl h) l (.run s' ctl' h') →
    I.base.stackLo ≤ s'.data.regs.rsp.toNat ∨
    (I.base.guardLo ≤ s'.data.regs.rsp.toNat ∧ s'.data.regs.rsp.toNat < I.base.stackLo ∧
      OurCode I s'.pc ∧ (∃ l', Step I (.run s' ctl' h') l' .fault) ∧
      ∀ l' t, Step I (.run s' ctl' h') l' t → t = .fault)

end VerifiedCC.Target.Open
