/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# fib: the model

The Fibonacci numbers and the output the program is meant to write,
with no C semantics (docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Fib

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

end TrackerTheorems.Fib
