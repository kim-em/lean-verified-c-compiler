/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Program
import TrackerTheorems.Statements

/-!
# fib: the last line it prints, and what its machine code prints

The tracker's `fib` (`scripts/tracker/classics/fib.c`, built with
`-DFIB_MAX=38` as its bench workload is, docs/TRACKER.md, *Theorems*)
prints `fib 0`, …, `fib 38` in decimal, one per line, with `putchar`.
Its sample theorems state one fact about that output: **line 38
(counting from 0) is `39088169`**, which is `fib 38`. Getting it means
running the whole loop, and every call of the recursive `fib` and of
`print_ulong`, as the C semantics says.

* **The C theorem** (`CSpec`, proved by `c_spec`): in the open semantics
  of the unit (`program`, `TrackerTheorems/Fib/Program.lean`), in an
  environment with `putchar`'s contract and a hosted program's top-level
  caller (`Common.env`), from every initial state, no execution has
  undefined behaviour, and every behaviour `Says` that line 38 is
  `39088169` (`Common.Piece`): what the program passes to `putchar` has
  that line, or, where the environment broke its contract or idled in a
  call of `putchar` first, is a prefix of a text that has it.
* **The machine-code corollary** (`MachineSpec`, proved by
  `machine_spec`): for every link of the object `Compile.compileObj`
  makes of the unit, every behaviour of the machine is, through the
  boundary relation, a source behaviour with that property, or extends a
  prefix after which the environment broke its contract, or is a
  stack-exhaustion fault after a prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `program` and the fact, which
`scripts/tracker/theorem-proofs.py` checks. The proofs derive the fact
from the full description of the program's behaviours, every one a run
or a prefix of the run writing `output` (`Common.Outcome`; `c_run`,
`TrackerTheorems/Fib/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Fib/Machine.lean`).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- The Fibonacci numbers. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- `FIB_MAX`, as the tracker builds the program. -/
def fibMax : Nat := 38

/-- The output the program is meant to write, the characters it passes
to `putchar`: `fib 0`, …, `fib fibMax` in decimal, each followed by a
newline. The proofs' full description (`c_run`) is of this output; the
statements state its line 38. -/
def output : String := String.join ((List.range (fibMax + 1)).map fun i => toString (fib i) ++ "\n")

/-- The linked program of the unit, compiled with options `o`. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 38 of what it prints is `39088169`. -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 38 "39088169"))

/-- **The machine-code corollary's statement**: line 38 of what every
link of the compiled program prints is `39088169`. -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 38 "39088169"))

end TrackerTheorems.Fib
