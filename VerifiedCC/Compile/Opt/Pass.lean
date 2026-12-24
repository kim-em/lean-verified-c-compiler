/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg
import VerifiedCC.Compile.Opt.Fold
import VerifiedCC.Compile.Opt.CmpBranch
import VerifiedCCSpec.Compile.Error
import Std.Data.HashSet

/-!
# Middle-end passes

docs/design/OPT.md, section 2. A pass (`Pass`) works function by
function on a `Cfg` unit after SSA construction, with read access to its
unit through a context computed once per unit (`Pass.prep`). Its result
on a function (`Result`, F6) is a changed body, no change, or a refusal
of its own candidate (a fallback to the input): only `changed` carries a
function, and one that differs from the input, so "no change" and
"fallback" return the input by construction.

This module is the passes' code. What a pass must prove to join the
schedule (its contract, `Opt.Pass.Correct`) is in
`VerifiedCC/Proof/Opt/Pass.lean`, and `Opt.schedule_correct`
(`VerifiedCC/Proof/Opt/Schedule.lean`) proves it of every pass of
`schedule`.

**The schedule.** `schedule` is the one global order the passes run in
(section 8: landing order is not run order), each pass naming the levels
that run it (`Pass.levels`). `run o` runs, in that order, the passes of
the unit's level `o.optLevel`, and returns each one's outcome counts
(section 2.3, *Reporting*). Since PR 1c it is constant folding (M1,
`fold`), and since PR 2b-ii compare-and-branch (B3, `cmpbr`) after it, at
every level but `-O0`, which runs no pass (`passesAt_schedule_O0`).
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR

/-- A pass's result on one function (docs/design/OPT.md, F6). -/
inductive Result (f : Cfg.Func) where
  /-- A changed body, which differs from the input. -/
  | changed (f' : Cfg.Func) (ne : f' ≠ f)
  /-- Nothing to change. -/
  | noChange
  /-- The pass's own candidate failed its checks: the input is kept. -/
  | fallback

/-- The body a result commits: the changed one, else the input. -/
def Result.body {f : Cfg.Func} : Result f → Cfg.Func
  | .changed f' _ => f'
  | .noChange => f
  | .fallback => f

/-- One function's outcome as counts `(changed, noChange, fallback)`. -/
def Result.counts {f : Cfg.Func} : Result f → Nat × Nat × Nat
  | .changed _ _ => (1, 0, 0)
  | .noChange => (0, 1, 0)
  | .fallback => (0, 0, 1)

/-- A designated reference of the witness plan of the kept imports
(docs/design/OPT.md, section 2.1, *Imports are kept*): the foreign key it
witnesses (the symbol, and whether the reference is a direct call or a
named address), and where: the function, the block, and the position in
its body (the body's length for its terminator). One site can hold
references of several keys (`f(&g)`), so a witness names its key. -/
structure Witness where
  sym : SymRef
  call : Bool
  func : SymRef
  label : Label
  index : Nat
  deriving DecidableEq, Repr

deriving instance Hashable for SymRef
deriving instance Hashable for Witness

/-- What a pass's `run` receives from its unit, computed once per unit:
the unit itself (for passes that read callees) and the witness plan, as
a set (`Compile/Opt/Plan.lean`, `UnitCtx.ofUnit`). -/
structure UnitCtx where
  unit : Cfg.Unit
  plan : Std.HashSet Witness := ∅

/-- A middle-end pass: its code. Its proof obligations are
`Opt.Pass.Correct` (`VerifiedCC/Proof/Opt/Pass.lean`). -/
structure Pass where
  /-- The name in the outcome report and in `opt-timer`. -/
  name : String
  /-- Unit-wide inputs, computed once per unit. -/
  prep : Cfg.Unit → UnitCtx
  /-- The pass on one function of the unit. -/
  run : UnitCtx → (f : Cfg.Func) → Result f
  /-- Whether the pass's correctness may assume SSA of the non-floating
  temporaries of a unit it transforms. -/
  needsSsa : Bool
  /-- The optimisation levels whose schedule runs the pass. -/
  levels : List OptLevel

/-- The pass's body for function `f` of unit `g`. -/
def Pass.func (P : Pass) (g : Cfg.Unit) (f : Cfg.Func) : Cfg.Func :=
  (P.run (P.prep g) f).body

/-- The pass applied to every function of unit `g`. -/
def Pass.unit (P : Pass) (g : Cfg.Unit) : Cfg.Unit :=
  { g with funcs := g.funcs.map (P.func g) }

/-- The pass applied to unit `g` with its outcome counts: the context is
computed once, and the unit is `P.unit g` (`Pass.apply_fst`). -/
def Pass.apply (P : Pass) (g : Cfg.Unit) : Cfg.Unit × (String × Nat × Nat × Nat) :=
  let u := P.prep g
  let rs := g.funcs.map fun f => let r := P.run u f; (r.body, r.counts)
  ({ g with funcs := rs.map (·.1) },
   (P.name, (rs.map (·.2.1)).sum, (rs.map (·.2.2.1)).sum, (rs.map (·.2.2.2)).sum))

/-- A pass carries the unit's import witnesses (`Cfg.Unit.imports`). -/
@[simp] theorem Pass.unit_imports (P : Pass) (g : Cfg.Unit) : (P.unit g).imports = g.imports := rfl

theorem Pass.apply_fst (P : Pass) (g : Cfg.Unit) : (P.apply g).1 = P.unit g := by
  simp only [Pass.apply, Pass.unit, List.map_map]
  rfl

/-- **Constant folding (M1)** (`Compile/Opt/Fold.lean`): each function
folded, counted as changed when folding made it smaller (`funcSize`),
which it does exactly when something folded. It needs no unit-wide input
and no SSA, and runs at every level but `-O0` (F3). -/
def fold : Pass where
  name := "fold"
  prep g := { unit := g }
  run _ f :=
    if h : funcSize (foldFunc f) < funcSize f then
      .changed (foldFunc f) fun e => by rw [e] at h; exact Nat.lt_irrefl _ h
    else .noChange
  needsSsa := false
  levels := [.O1, .O2, .O3, .Os, .Og]

/-- **Compare-and-branch (B3)** (`Compile/Opt/CmpBranch.lean`): each
function's blocks that end `x := cmp op a b; branch x`, with `x` read
only there, rewritten to `branch (cmp op a b)`; counted as changed when
the function got smaller (`funcSize`), which it does exactly when a
block was rewritten. It needs no unit-wide input and no SSA. It runs at
`-O1`, `-O2`, `-O3`, `-Os` and `-Og` (not at `-O0`, F3), the same five
levels at which selection's compare-and-branch mode (`X64.cmpBrFor`) is
on. -/
def cmpbr : Pass where
  name := "cmpbr"
  prep g := { unit := g }
  run _ f :=
    let g := cbFunc f
    if h : funcSize g < funcSize f then
      .changed g fun e => by rw [e] at h; exact Nat.lt_irrefl _ h
    else .noChange
  needsSsa := false
  levels := [.O1, .O2, .O3, .Os, .Og]

/-- **The schedule**: every middle-end pass, in the one global order
they run in. Constant folding first: it needs nothing of the others, and
the passes after it see its constants. Compare-and-branch last: no pass
creates an assignment and a branch on it (folding rewrites expressions in
place), so it sees every candidate the others leave. -/
def schedule : List Pass := [fold, cmpbr]

/-- The passes of the schedule that level `l` runs, in order. -/
def passesAt (ps : List Pass) (l : OptLevel) : List Pass :=
  ps.filter (·.levels.contains l)

/-- **`-O0` runs no pass** (docs/design/OPT.md, F3): an invariant of the
schedule, separate from each pass's proof, so that registering a pass
with `.O0` among its levels fails here, by evaluation. -/
theorem passesAt_schedule_O0 : passesAt schedule .O0 = [] := rfl

/-- Run passes `ps` in order on unit `g`, with each one's counts. -/
def runPasses : List Pass → Cfg.Unit → Cfg.Unit × List (String × Nat × Nat × Nat)
  | [], g => (g, [])
  | P :: ps, g =>
    let (g₁, c) := P.apply g
    let (g₂, cs) := runPasses ps g₁
    (g₂, c :: cs)

/-- **The middle end's passes for a unit compiled with options `o`**:
the schedule's passes of its level, in order, with their counts. -/
def run (o : Opts) (g : Cfg.Unit) : Cfg.Unit × List (String × Nat × Nat × Nat) :=
  runPasses (passesAt schedule o.optLevel) g

/-- The unit `run` gives is the passes' units in order. -/
theorem runPasses_fst (ps : List Pass) (g : Cfg.Unit) :
    (runPasses ps g).1 = ps.foldl (fun g P => P.unit g) g := by
  induction ps generalizing g with
  | nil => rfl
  | cons P ps ih => simp only [runPasses, List.foldl_cons]; rw [ih, Pass.apply_fst]

end VerifiedCC.Compile.Opt
