/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Program
import TrackerTheorems.Statements

/-!
# heapsort: a heap sort keeps every record, in C and in machine code

The tracker's `heapsort` (`scripts/tracker/classics/heapsort.c`,
docs/TRACKER.md, *Theorems*) runs on its frozen unit's target, x86-64
Linux. It fills a static array of 5000 `(key, serial)` records:
- the keys are below 1000, from a linear congruential generator;
- the serials are the records' first indices, 0 to 4999.

It heap-sorts the array by key, building the heap with `sift` and copying
records by structure assignment (C17 6.5.16.1). It then checks that the
keys are in order, returning 1 if they are not. With `putchar`, it
attempts to print:
- every 500th key, separated by spaces, then a newline (line 0);
- the sum of the serials, a space, a 32-bit fingerprint of the keys, and
  a newline (line 1).

It returns 0. Its sample theorems state one fact about the characters it
passes to `putchar` (attempts, which a call may fail with `EOF`): **word
0 of line 1 is `12497500`**. The sort only moves records, so every serial
survives, and 0 + 1 + ... + 4999 is 12497500.

* **The C theorem** (`CSpec`): take the open semantics of the unit
  (`program`, `TrackerTheorems/Heapsort/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`). From every initial state under the C17 profile, no
  execution has undefined behaviour. Every behaviour `Says` that word 0
  of line 1 of the text, cutting lines at newlines and words at spaces,
  is `12497500` (`Common.Word`), as far as the environment lets the
  program get.
* **The machine-code corollary** (`MachineSpec`): take every link of the
  object `Compile.compileObj` makes of the unit under the C17 profile,
  from every loaded state, with an image area covering its footprint.
  Through the boundary relation, every behaviour of the machine is one
  of three things:
  - a source behaviour with that property;
  - an extension of a prefix after which the environment broke its
    contract;
  - a stack-exhaustion fault after a prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `program` and the fact.
`scripts/tracker/theorem-proofs.py` checks:
- the shape: the template, `program`, a fact `Common.Says P`, and the
  same fact in both statements;
- the named proofs and their axioms.

The script does not check which `P` it is. Here it is the literal above,
for the reader to compare with the tracker's summary.
-/

namespace TrackerTheorems.Heapsort

/-- **The C theorem's statement**: the program has no undefined
behaviour, and word 0 of line 1 of the characters it passes to `putchar`
is `12497500`. This holds as far as the program gets, where the
environment cuts it short (`Common.Says`). -/
def CSpec : Prop :=
  Common.CSpecOf program (Common.Says (Common.Word '\n' 1 ' ' 0 "12497500"))

/-- **The machine-code corollary's statement**: take every link of the
program compiled under the C17 profile, from a loaded state and with an
image area covering its footprint. Through the boundary relation, each of
its behaviours is one of three things (`Common.MachineSpecOf`):
- a source behaviour that `Common.Says` word 0 of line 1 of the
  characters passed to `putchar` is `12497500`;
- an extension of a prefix of one, after which the environment broke its
  contract;
- a stack-exhaustion fault after a prefix of one. -/
def MachineSpec : Prop :=
  Common.MachineSpecOf program (Common.Says (Common.Word '\n' 1 ' ' 0 "12497500"))

end TrackerTheorems.Heapsort
