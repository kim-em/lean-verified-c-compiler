/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Model
import TrackerTheorems.Text

/-!
# fib: the fact about the model

Line 38 of `output` is `fib 38`, `39088169` (`output_line38`), and
`output`'s characters are bytes (`output_bytes`), both computed with
`fib` two at a time (`fibPair`). The module imports only the model and
`TrackerTheorems/Text.lean` (docs/design/TRACKER-THEOREMS.md, section
10.1).
-/

namespace TrackerTheorems.Fib

/-- `fib`, two at a time: `fibPair n = (fib n, fib (n + 1))`. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

theorem fibPair_eq : ∀ n, fibPair n = (fib n, fib (n + 1))
  | 0 => rfl
  | n + 1 => by rw [fibPair, fibPair_eq n]; simp only [fib, Nat.add_comm]

/-- **Line 38 of `output` is `fib 38`, `39088169`.** -/
theorem output_line38 : Text.Piece '\n' 38 "39088169" output.toList := by
  have : fib = fun n => (fibPair n).1 := funext fun n => by rw [fibPair_eq]
  simp only [Text.Piece, output, fibMax, this]
  decide +kernel

/-- `output`'s characters are bytes (ASCII digits and newlines). -/
theorem output_bytes : Text.Bytes output.toList := by
  have : fib = fun n => (fibPair n).1 := funext fun n => by rw [fibPair_eq]
  simp only [Text.Bytes, output, fibMax, this]
  decide +kernel

end TrackerTheorems.Fib
