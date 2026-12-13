/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The main theorems

PLAN.md requires the refinement and totality theorems to be stated here,
in a form a reader can audit without reading the proofs.

They do not exist yet: the milestone-3 compiler is being built (its
architecture is `docs/design/COMPILER-ARCH.md`). No placeholder statement
is given, because a vacuous statement here would be worse than none.
Meanwhile `scripts/main-theorems.txt`, the list the proof-hygiene checks
read (docs/design/HYGIENE.md), names the milestone-2 spike's end-to-end
theorems in `VerifiedCC/Spike/EndToEnd.lean`.

## Milestone 3: the planned statements

The exact statements, their premises and how they compose from the
per-pass lemmas are in `docs/design/COMPILER-ARCH.md`, section 4. In
outline, for the compiler `VerifiedCC.Compile.compileUnit`:

* `compile_total`: every unit satisfying the frontend's `WellTyped`,
  `Slice1.InSlice1` and `Bounds1` compiles to the asm library's checked
  program (`Backend.X64.Obj`).
* `compile_refines` (separate compilation with foreign components, the
  primary form): for every list of compiled units, placed and linked
  with foreign components by `Target.Link.link` into a linked program
  whose image is loaded (`Target.Link.LinkLoaded`), there is a startup
  memory of the source units (`C.InitMem`) from which the machine
  (`Target/Open.lean`, the X64 lifting with the C semantics' events)
  refines the open C semantics of the linked units (`C.openLTS`) in every
  environment specified by contracts (`C.EnvSpec`).
* `compile_no_stuck`: moreover the permitting source behaviour is never
  `.stuck`.
* The whole-program corollary over `C.closedLTS`, and the safe-program
  corollary.

Lane G of the architecture adds them here, through a `needs-human-review`
PR, together with `scripts/main-theorems.txt`.
-/
