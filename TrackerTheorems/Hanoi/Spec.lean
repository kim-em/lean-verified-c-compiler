/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Program
import TrackerTheorems.Statements

/-!
# hanoi: the first number it passes to `putchar`, in C and in machine code

The tracker's `hanoi` (`scripts/tracker/classics/hanoi.c`, built with
`-DDISCS=27` as its bench workload is, docs/TRACKER.md, *Theorems*)
moves `discs` discs from peg 0 to peg 2 by the recursive solution of the
towers of Hanoi, counting the moves and folding each move `(from, to)`
into a checksum, `check * 31 + (from * 3 + to)` modulo `2 ^ 64`; it then
attempts to print, with `putchar`, the number of moves and the checksum
in decimal, separated by a space and followed by a newline, and returns
0. Its sample theorems state one fact about the characters it passes to
`putchar` (attempts, which a call may fail with `EOF`): **the first
number, the text up to the first space (or the end), is `134217727`**, which is
`2 ^ 27 - 1`, the number of moves for 27 discs. (The checksum after it,
and the newline, are in the full description below, not the
statements.) Getting it means running every call of the recursive
`hanoi`, and of `print_ull` up to the number's last digit, as the C
semantics says; the full description (`c_run`) covers the whole run.

* **The C theorem** (`CSpec`, proved by `c_spec`): in the open semantics
  of the unit (`program`, `TrackerTheorems/Hanoi/Program.lean`), in an
  environment with `putchar`'s contract and a hosted program's top-level
  caller (`Common.env`), from every initial state under the C17
  profile, no execution has undefined behaviour, and every behaviour
  `Says` that the text up to the first space (or the end) is
  `134217727` (`Common.Piece`): what the program passes to `putchar`
  has that field; or the environment stopped before calling the program
  in (the empty trace); or, where the environment broke its contract,
  what the program passed before the breaching event, or, where it idled
  for ever in a call of `putchar`, what it passed up to and including
  that call's character, is a prefix of a text that has it.
* **The machine-code corollary** (`MachineSpec`, proved by
  `machine_spec`): for every link of the object `Compile.compileObj`
  makes of the unit under the C17 profile, from every loaded state
  (`Open.LinkLoaded`), with an image area covering its footprint, every
  behaviour of the machine is, through the boundary relation, a source
  behaviour with that property, or extends a prefix after which the
  environment broke its contract, or is a stack-exhaustion fault after a
  prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `program` and the fact, which
`scripts/tracker/theorem-proofs.py` checks. The proofs derive the fact
from the full description of the program's behaviours (`Common.Outcome
output`).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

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

/-- The source-level linked unit, under the options `o` (their profile). -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- **The C theorem's statement**: the program has no undefined
behaviour, and the first number of the characters it passes to
`putchar`, the text up to the first space (or the end), is `134217727` (as far as
it gets, where the environment cuts it short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece ' ' 0 "134217727"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, is,
through the boundary relation, a source behaviour that `Common.Says` the
text up to the first space (or the end) of the characters passed to `putchar` is
`134217727` (that field, or, where the environment stopped before the
call in, breached its contract or idled in a call of `putchar`, a prefix
of a text with it), or extends a prefix of one after which the
environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece ' ' 0 "134217727"))

end TrackerTheorems.Hanoi
