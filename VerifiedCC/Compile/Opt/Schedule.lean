/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Compile.Opt.PromoteRw

/-!
# The schedule

docs/design/OPT.md, section 2. `schedule` is the one global order the
passes run in (section 8: landing order is not run order), each pass
naming the levels that run it (`Pass.levels`). `run o` runs, in that
order, the passes of the unit's level `o.optLevel`, and returns each
one's outcome counts (section 2.3, *Reporting*). Since PR 1c it has had
constant folding (M1, `fold`), since PR 2b-ii compare-and-branch (B3,
`cmpbr`) last, and since M3-c-3b slot promotion (M3, `promote`) first, at
every level but `-O0`, which runs no pass (`passesAt_schedule_O0`).

The schedule is its own module, apart from the framework
(`Compile/Opt/Pass.lean`), so that a pass's module can use the framework
and the schedule can import every pass.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR

/-- **The schedule**: every middle-end pass, in the one global order
they run in. Slot promotion first: it needs SSA of its input, which the
middle end gives it, and the passes after it see the temporaries it
puts in place of loads, and the conversions of written values it adds
(`roundExpr`), which constant folding folds where the value is a
constant. Constant folding next: compare-and-branch needs nothing of
it, and sees its constants. Compare-and-branch last: no pass creates an
assignment of a comparison and a branch on it (folding rewrites
expressions in place, and promotion's added assignments are temporary
reads, integer conversions and pointer expressions, none a comparison),
so it sees every candidate the others leave. -/
def schedule : List Pass := [promote, fold, cmpbr]

/-- **`-O0` runs no pass** (docs/design/OPT.md, F3): an invariant of the
schedule, separate from each pass's proof, so that registering a pass
with `.O0` among its levels fails here, by evaluation. -/
theorem passesAt_schedule_O0 : passesAt schedule .O0 = [] := rfl

/-- **The middle end's passes for a unit compiled with options `o`**:
the schedule's passes of its level, in order, with their counts. -/
def run (o : Opts) (g : Cfg.Unit) : Cfg.Unit × List (String × Nat × Nat × Nat) :=
  runPasses (passesAt schedule o.optLevel) g

end VerifiedCC.Compile.Opt
