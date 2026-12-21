/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# hanoi: the model

The moves of the recursive solution of the towers of Hanoi, the
checksum the program folds them into, and the output the program is
meant to write, with no C semantics (docs/design/TRACKER-THEOREMS.md,
section 10.1).
-/

namespace TrackerTheorems.Hanoi

/-- The moves of the recursive solution that moves `n` discs from peg
`src` to peg `dst` by way of peg `via` (distinct pegs, for a solution),
in order, each `(from, to)`. -/
def moves : Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _, _ => []
  | n + 1, src, dst, via => moves n src via dst ++ [(src, dst)] ++ moves n via dst src

/-- One move folded into the checksum: `check * 31 + (from * 3 + to)`,
modulo `2 ^ 64`. -/
def step (check : Nat) (mv : Nat × Nat) : Nat := (check * 31 + (mv.1 * 3 + mv.2)) % 2 ^ 64

/-- `DISCS`, as the tracker builds the program. -/
def discs : Nat := 27

/-- The moves the program makes: `discs` discs from peg 0 to peg 2. -/
def run : List (Nat × Nat) := moves discs 0 2 1

/-- The output the program is meant to write, the characters it passes
to `putchar`: the number of moves and the checksum of the moves, from 0,
in decimal, separated by a space, then a newline. The proofs' full
description (`c_run`) is of this output; the statements state its first
number. -/
def output : String := toString run.length ++ " " ++ toString (run.foldl step 0) ++ "\n"

end TrackerTheorems.Hanoi
