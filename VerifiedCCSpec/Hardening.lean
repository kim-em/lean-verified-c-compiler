/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Target.X64.StackFrontier

/-!
# The hardening guarantees: their statements (milestone 11)

PLAN.md, *Hardening options*, asks for the guarantee of each hardening
option as a theorem about the compiled code. This file states them for
an arbitrary compiler (`Main.Compiler`), as `Correctness.lean` states the
main theorems, which it leaves unchanged; the compiler proves them of
itself (`Main/Hardening.lean`, as `Main/Theorems.lean` proves the main
theorems), and `scripts/main-statements.txt` lists
them.

## `-fstack-clash-protection`: the stack frontier (S1b2)

`StackFrontierStatement compile`: for every object `compile` produces and
every code section of it, placed and runnable in any open image
(`Open.CodeAt`) whose guard is at least `Open.guardMin` (4096) bytes wide
(`Open.Boundary.guard`), the stack frontier (`Open.StackFrontier`) holds
at every running state at an instruction of the section, with the memory
canonical (`X64.Canonical`: the code and the stack's top at most
`2 ^ 47`, nothing mapped at or above it), the guard unmapped in that
state's memory, and `%rsp` (as an unsigned address) in `[stackLo, top]`
(the top included: from `%rsp = top`, an `add` of a nonnegative 64-bit
immediate cannot wrap, as `top ≤ 2 ^ 47`).

Its domain is that of today's compiler, the static frames: emission
has no dynamic allocation (a function's frame size is fixed when it is
compiled), and every frame is probed whatever the setting of
`-fstack-clash-protection`, which changes no emitted code (docs/DRIVER.md,
*The rule*). Since milestone 9's 7a the driver records the setting in
both unit notes (`UnitRecord.Record.stackClash`, `FrozenNote.stackClash`)
and the AST record, and under it refuses a unit with a dynamic
allocation by a driver check every compile and replay path re-runs
(`Driver.CUnit.dynAllocRefusal`, which the ordinary compile calls
directly, and its `Except` wrapper `Driver.CUnit.dynAllocGate`; not a
refusal of the compiler's, so this statement is unchanged). The dynamic allocations (variable-length
arrays, `alloca`) are milestone 11's S2.
The statement is about one state: whether the states of an execution
satisfy its premises (`%rsp` in the stack, the guard still unmapped) is
not part of it.
It makes no claim about an access below the guard that does not move
`%rsp`. Under the main theorems' premises, the accesses of a related,
defined source execution are valid (an evaluated indirection through an
invalid pointer is undefined, C17 6.5.3.2p4; `&*p` evaluates none,
6.5.3.2p3); a prefix ending in undefined behaviour certifies no access.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Compile

/-- **The stack-frontier guarantee of `-fstack-clash-protection`, its
statement** (milestone 11, S1b2). See the module documentation. -/
def StackFrontierStatement (compile : Compiler) : Prop :=
  ∀ (o : Opts) (p : Ast.Program) (obj : Backend.X64.Object), compile o p = .ok obj →
    ∀ sec ∈ obj.sections, sec.kind = .text →
    ∀ (I : Open.Image) (ctl : List Open.Ctl) (h : Open.Heap) (j : Nat), Open.CodeAt I ctl j sec.dirs →
    I.base.guardLo + Open.guardMin ≤ I.base.stackLo →
    ∀ (s : MachineState) (n : Nat) (c : Kraken.Sized Directive) (i : Instr),
      sec.dirs[n]? = some c → c.directive = .instr i → s.pc = I.base.exe.addrOf (j + n) →
      Canonical I.base s.data.dmem →
      (∀ a, I.base.guardLo ≤ a → a < I.base.stackLo → byte s.data.dmem a = none) →
      I.base.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat ≤ I.base.top →
      Open.StackFrontier I s ctl h

end VerifiedCC.Main
