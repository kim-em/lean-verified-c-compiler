# Optimisations (milestone 8): the pass framework, the repertoire and the measurements

Status: **design for milestone 8**. Nothing here is in Lean yet. It fixes
where an optimisation can live in the pipeline, the contract every
optional pass meets and how it joins the chain of refinements that
proves the main theorems, the first ordered repertoire with each
optimisation's expected benefit and proof approach, the measurement plan,
the compile-time budget for passes and validators, and the order of the
pull requests. Each optimisation's expected benefit, and later its measured
benefit, is recorded in `docs/OPTIMISATIONS.md` (PLAN.md, *The compiler*,
*Optimisations*).

It is designed from PLAN.md (*The compiler*, *Testing* items 5, 7 and 9,
milestones 7 to 11), `docs/design/COMPILER-ARCH.md` (sections 1, 3, 4
and 6), `docs/design/SSA.md`, `docs/BENCHMARKS.md`, `docs/TRACKER.md` and
the code of this repository. The algorithms are textbook ones, from the
sources recorded in `docs/SOURCES.md`: Wegman and Zadeck for sparse
conditional constant propagation, Granlund and Montgomery for division by
constants, and Muchnick, Cooper and Torczon, and Rastello and Bouchez
Tichadou for copy propagation, dead code elimination, value numbering,
loop-invariant code motion, strength reduction, inlining and tail calls.
No other compiler, verified compiler, formal semantics, or paper about a
verified compiler was consulted. GCC is used only as a black box, as the
baseline (`gcc -O0`, `gcc -O1`) and to estimate the effect of keeping
locals in memory (section 3.1).

**No statement change.** The statements in
`VerifiedCCSpec/Correctness.lean` are unchanged by everything planned
here. Two trusted definitions change, each in its own PR:

* `Compile.Opts` (`VerifiedCCSpec/Compile/Error.lean`) gains the
  optimisation level (decision F2, PR 1). The statements already quantify
  over every unit's `Opts`, so the main theorems then cover every level,
  and every mixture of levels in one link, with unchanged text.
* The object model (`VerifiedCCSpec/Target/X64/Obj.lean`) admits branches
  with a fixed 32-bit displacement (B2, section 3.3). That PR is
  `TRUSTED`.

The C semantics and the totality premises are unchanged. If a later step
finds that it needs a change to statement text, it stops and asks first;
such a change waits for Kim's review.

Statements marked *(to prove)* are not in Lean yet. Each is owed by the
PR named in section 8. Lean names are provisional until that PR.

## 1. Where an optimisation lives

```
 Lc.Unit
   │  linearise, then ssa                         (milestone 7: Compile.middle)
   ▼
 Cfg.Unit in SSA form, block memory
   │  ── Cfg passes (section 2), O1 and above ──   new: Compile/Opt/*.lean, Proof/Opt/*
   │     each Cfg → Cfg, proved on Cfg.lts:
   │     constant folding, slot promotion, SCCP, DCE, GVN, LICM, inlining, …
   │  checkLinearised (ShapeExtra, progExtra)       unchanged, after the last pass
   │  (memory bridge, on the passes' output)
   ▼
 Cfg.Unit, flat memory
   │  select (baseline rules; optional rules at O1 and above)
   ▼
 Mx.Unit
   │  ── Mx passes, O1 and above ──                 new, proved on Mx.lts
   │  alloc, destruct, emit (emission changes apply at every level)
   ▼
 Obj
```

An improvement to the generated code lives in one of three places, each
with its own kind of proof:

1. **A `Cfg` pass** (`Cfg.Unit → Cfg.Unit`, between SSA construction and
   the pipeline's checks): one new `Refines` link on `Cfg.lts`, above the
   memory bridge, where the C memory model justifies changes to memory
   accesses (COMPILER-ARCH.md, D2, D3 and section 6). The middle-end
   repertoire lives here.
2. **An `Mx` pass** (`Mx.Unit → Mx.Unit`, between selection and
   allocation): one new `Refines` link on `Mx.lts`, as allocation and
   destruction are today. Machine-level clean-ups that need no memory
   model live here.
3. **An optional selection rule, a selection case, or a change to
   emission**: no new link. An optional rule is proved by `RuleSound`
   (flat `Cfg` against straight-line `Mx`) and covered by `Select.correct` over rules (SSA.md, section
   6). A new case of selection's terminator lowering is proved inside
   `Select.correct`. A change to an emitted sequence is proved inside
   `Emit.correct` (SSA.md, section 5.6). Identity conversions, fused
   compare-and-branch, strength reduction, addressing modes and direct
   branches live here.

Below the bridge there are no indeterminate values (`Cfg.flatLTS`
evaluates on bit vectors, and an integer conversion between equal types
is the identity there, `Expr.feval`). Above it, an operation on an
indeterminate value is undefined (`Expr.eval`, through `asInt`). A
rewrite that is exact below the bridge can therefore remove undefined
behaviour above it, which is why such rewrites go in the third place
rather than the first.

### Decisions

* **F1. Passes go between SSA construction and the checks after the
  middle end.** `Compile.middle o lc = Opt.run o (ssa (linearise lc))`.
  `checkLinearised` stays where it is, after the last pass, so its row in
  `docs/COMPLETENESS.md` is unchanged and totality owes its two checks
  through every pass (section 2.4).
* **F2. The optimisation level is part of `Opts`.** PLAN.md asks that
  `-O0` run no optional optimisation, and that the driver accept `-O`,
  `-O1` and `-O2` (docs/DRIVER.md, the `optLevel` row). The driver already
  records the level (`Driver/Flags.lean`, `Codegen.optLevel`, `O0` by
  default as in GCC), but the compiler cannot see it.
  `Compile.compileUnit` is the function the theorems are about, so a
  level that chose another function would put the compiled code outside
  the theorems. PR 1 therefore adds `optLevel : OptLevel` to
  `Compile.Opts` in `VerifiedCCSpec/Compile/Error.lean`, a compiler-side
  option like `unitTag`. `OptLevel` has one value for each level the
  driver accepts (`O0`, `O1`, `O2`, `O3`, `Os`, `Og`), so that no level is
  silently identified with another in the trusted type. The statements
  take one `Opts` per unit, so `Correctness.lean`'s text is unchanged and
  the proofs must cover every level and every mixture of levels in a link
  (section 2.1; settled ruling 3, and the same holds for the code-model
  field of PR #266). Until a level gets its own pass list, every level
  other than `O0` runs the same passes. `Opts.TagOk` does not mention the
  level. The level also selects predefined macros in GCC (`__OPTIMIZE__`
  at `-O1` and above, `__NO_INLINE__` when no inlining is done), which the
  frontend's profile fixes today (docs/DRIVER.md). PR 1 records which
  macro profile each level gets, matching GCC where the backend's
  behaviour matches (so `__NO_INLINE__` stays defined until M9), and
  docs/DRIVER.md is updated with it.
* **F3. `-O0` means no `Cfg` pass, no `Mx` pass and baseline rules
  only.** The optional selection rules (`Rules.opt`, SSA.md's PR 6c,
  #292, and the rules here) are optional optimisations, so at `O0` the
  tiler gets an empty list of optional rules. Since #292 the pipeline
  uses `Rules.opt` at every level, the driver's default `-O0` included,
  so this changes the code `-O0` emits: PR 1 measures that change on its
  own, as its own row, and not as part of M1's benefit. Changes to emission (direct branches, operands
  in place) are not optional: they change the one emission that every
  level uses, as the milestone-7 emission with registers did. Because
  `O0` is the driver's default, every test that is meant to exercise the
  passes passes `-O1` (or higher) explicitly (section 6).
* **F4. Backward simulations throughout** (COMPILER-ARCH.md, D6). Every
  `Cfg` and `Mx` pass is proved by a `Sem.BSim` from the output to the
  input, then `BSim.refines`. A forward simulation would need determinism
  of the target, and `Cfg.lts` is not deterministic: the environment's steps and the
  memory model's placement choices are choices. (A `Cfg` block runs its
  instructions in list order; the source's evaluation-order choices are
  resolved before `Cfg`.) There
  is no determinacy or receptiveness lemma to flip a forward simulation,
  and none is planned.
* **F5. A pass is proved, or checked by a proved validator, never
  trusted.** Section 2.3 gives the shape of each.
* **F6. Three outcomes, no error branch.** Every pass is a total function
  with three outcomes, which it reports separately:
  * **changed**: it returns its result;
  * **no change**: it found nothing to do, and returns its input (the
    explicit "no change" decision of PLAN.md, *Verified optimisation*);
  * **fallback**: it attempted a change that a check refused (a
    validator's rejection, a failed slot-discipline check, or an output
    that would not keep `Opt.Pre`), and returns its input.

  A fallback is not an error, but PLAN.md's *Testing* item 7 counts every
  one as a failure (section 6). A malformed certificate is made
  unrepresentable by the certificate's type, for every pass: the
  certificate's type indexes it by the function it describes, so that no
  shape check remains to fail. A pass whose certificate cannot be typed
  so is redesigned before it lands; if one ever needs a residual shape
  check, its `run` returns a separate internal-error result with a row in
  `docs/COMPLETENESS.md` and a proof that it is unreachable, as PLAN.md
  asks, and that PR changes this contract explicitly.
* **F7. Passes keep the units' headers, with one named exception.** The
  headers are the target, the ordered symbol list, the globals and the
  declarations, and for each function its name, signature, slots and
  parameters, in order. `Cfg.funcIn`, the bridge's `InitRel`,
  `FuncSymsUnique` and the layout, the interface and the data image
  (`Main/Compose.lean`, `Main/DataImage.lean`, `Proof/Iface/*`) are stated
  through these headers (`middleFunc_name`, `middleFunc_slots`,
  `syms_middle`, …). If a pass keeps them, those lemmas carry over
  unchanged. One planned pass changes a function's slots: inlining (M9),
  where a caller gains its callee's slots. It generalises the header
  contract to "the same names, signatures and parameters, and slots whose
  layout facts the frame lemmas re-prove", and the frame, layout and
  interface lemmas with it. It cannot implement `Opt.Pass.header` as
  stated below.
* **F8. Passes and validators are deterministic.** The output depends
  only on the input unit and `Opts`. No iteration order depends on
  addresses or on hashing anything but the IR's own indices, so output
  stays byte-identical for identical inputs (PLAN.md, *Reproducibility*).

## 2. The pass contract

### 2.1 A `Cfg` pass

A pass works function by function, with read access to its unit (inlining
reads its callees). Provisionally (`Compile/Opt/Pass.lean`,
`Proof/Opt/Pass.lean`):

```lean
/-- What every pass may assume of its input and must establish of its
output: the target-independent facts the rest of the chain and
totality need. -/
structure Opt.Pre (g : Cfg.Unit) : Prop where
  ok     : Cfg.Ok g                                    -- selection, the bridge
  nodup  : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup   -- Ssa.correct, selection
  prog   : Opt.ProgCommon g                            -- Bridge.ProgOk, without alignments
  slots  : Opt.SlotDisc g                              -- section 2.2

/-- A pass applied to some of the units of a link: each unit is either
left as it is or transformed. -/
def Opt.Pass.Some (P : Opt.Pass) (gs gs' : List Cfg.Unit) : Prop :=
  List.Forall₂ (fun g g' => g' = g ∨ g' = P.unit g) gs gs'

-- `P.func g f := (P.run g f).body`, and `P.unit g` maps `P.func g` over
-- the functions: defined outside the structure, so the body the compiler
-- uses and the outcome the report counts come from one `run`.

/-- A pass's result on one function (F6). Only `changed` carries a
function, so "no change" and "fallback" return the input by
construction. -/
inductive Opt.Result (f : Cfg.Func) where
  | changed (f' : Cfg.Func)
  | noChange
  | fallback

def Opt.Result.body {f} : Opt.Result f → Cfg.Func
  | .changed f' => f' | .noChange => f | .fallback => f

structure Opt.Pass where
  name   : String
  run    : Cfg.Unit → (f : Cfg.Func) → Opt.Result f
  /-- F7: the header of every function is kept. -/
  header : ∀ g f, Opt.Header (run g f).body = Opt.Header f
  pre    : ∀ g, Opt.Pre g → Opt.Pre (unit g)
  /-- Emission's checks read only references the input already had. -/
  refs   : ∀ g, Opt.Refs (unit g) ⊆ Opt.Refs g
  /-- The checked link still sees every foreign reference. -/
  imports : ∀ g, Opt.Foreign g ⊆ Opt.Foreign (unit g)
  /-- Whether `correct` may assume SSA of the non-floating temporaries. -/
  needsSsa : Bool
  /-- The new link of the chain, for every mixture of levels. -/
  correct : ∀ gs gs' E m₀, (∀ g ∈ gs, Opt.Pre g ∧ (needsSsa → Cfg.SsaInt g)) →
    Opt.Start gs m₀ → Some gs gs' →
    Sem.Refines (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])
```

**Mixed levels.** The statements take an `Opts` for each unit
(`RefinesAt`'s `units : List (Opts × Ast.Program)`), so in one link some
units may be compiled at `-O0` and others at `-O1` or `-Os`. `correct`
is therefore stated for **any** choice of the units to transform
(`Some`), not for all of them. A pass's simulation is per activation, and
an activation of an untransformed unit is related to itself, so this is
no harder than the uniform case. `Opt.run o` runs, in one global order,
the passes of `o.optLevel` (`[]` at `O0`). A unit at a level that skips a
pass is one that `Some` leaves as it is. `Opt.run_refines` *(to prove,
PR 1)* composes the links over the global order by `Sem.Refines.trans`,
for the units' own levels, and so covers every mixture. A later PR adds
a pass by adding it to the order and to the levels' lists, with no
change to `Main/Compose.lean`.

**Startup facts.** `Opt.Start gs m₀` collects the facts about the
startup memory that `Main/Compose.lean` already has from `C.InitMem`:
each symbol's block is the one symbol resolution gives, and a function
block's kind names its unit and function, and every symbol's block is
below `m₀.next` (the symbol-range bound of `C.InitMem`), so no `alloc`
can reuse a block that `.sym g` names, and no block exists at or above
`m₀.next` (`C.InitMem.noOther`), so no object the environment could
hand back through a callback (`Cfg.OfAbi`) shares an identifier with a
later allocation. PR 1 derives `Opt.Start` from
`C.InitMem` in `Main/Compose.lean`, and it contains only facts that are
derivable now. Most passes do not use it.

Slot promotion (M3) needs one more fact, which is its own PR's
obligation, not part of `Opt.Start` in PR 1: every pointer fragment in
the bytes that `Cfg` can read at startup (the in-bounds bytes of object
blocks, not function blocks' contents or a foreign object's bytes out of
its bounds) names a block below `m₀.next`. Without it, a global could
hold a pointer to the block that the first `alloc` will create, and an
indirect access through it would read the slot's bytes before
write-back. `C.InitMem` constrains only some startup bytes, so PR 5
derives the fact from what it does constrain and adds it to
`Opt.Start`. If it cannot, M3 narrows promotion to what can be derived;
no premise is added to the statements.
Inlining (M9) does: `Cfg.CallStep.internal` finds the callee through the
function block in memory, so without this fact a direct call could run
another body than the one inlined.

**Emission's facts.** Totality needs more than `Pre`: emission checks
every selected call against the unit's declarations (`Emit.callDeclared`)
and the names (`NamesOk`), on the bodies. `Opt.Refs g` is the set of
references a unit's bodies make: every call, direct or indirect, with
its signature (argument count and types, which `Emit.callArgsOk` bounds)
and the presence and width of its result destination, and each symbol
and slot named. The result matters because selection takes the machine
call's result from the destination and `Emit.callDeclared` compares it
with the declaration: a pass that dropped an unused result of a non-void
call would make emission reject the unit, so a dead result is kept. A
pass cannot introduce a call, even an indirect one through an existing
temporary, that its input did not make. A pass's output refers to
nothing its input did not (`refs`), so every body-dependent fact that
emission's totality takes of the selected unit carries over through
lemmas about `Refs` *(to prove, PR 1)*. One emission fact is not about
references: every emitted instruction must be placeable
(`X64.unitChecks`), which `Main.total_intake` today derives from the
lowered program (`unitChecks_of_lower`, with
`Placeable.emitUnit_placeable'`). PR 1 lists it as its own obligation
and re-derives it for the passes' output, through selection, allocation,
destruction and emission, from `Placeable.emitUnit_placeable'`, which
holds for every emitted unit; a later PR that adds an emitted form
re-proves it for that form.


The one planned exception is inlining (M9): the
caller's body then names the callee's slots, renamed into fresh slots of
the caller, and the callee's own direct callees. For it `refs` is stated
modulo the function: every new slot reference is to a slot of the
caller's new declarations (F7's exception), and every new symbol or
callee reference was already a reference of the same unit, so
`callDeclared` and `NamesOk` still hold. Linkage references are kept
exactly.

**Imports are kept.** The reverse inclusion matters too, for foreign
symbols. The linked-image check requires each foreign function the
source names (`CUnit.foreignOf`), and GNU `ld` makes no PLT entry for a
symbol the object does not use, so a pass that deleted the last call to
a shared-library function (SCCP removing `if (0) putchar(65)`) could
turn an accepted link into a `foreignMissing` failure. So every pass
keeps at least one reference to every foreign symbol its input refers to
(`imports`, over `Opt.Foreign g`, the foreign symbols the bodies
reference). It is checked on the whole candidate output, not removal by
removal (two deletions that are each harmless can together erase the
last use): the pass computes which of its input's foreign symbols the
candidate no longer references, keeps one witness for each (an
instruction or block, with what it needs to stay well formed; M5 then
folds the branch but keeps the unreachable block), and only then
commits. If the checked-link contract later accepts a declared but unused
import, this obligation is relaxed with it.

**Back-end facts are separate.** `ShapeExtra` (checked by
`checkLinearised`) is the x86-64 selection's own premise, so it is not in
`Opt.Pre`, and `correct` does not assume it: the refinement on `Cfg.lts`
is target-independent. Each back end adds its own preservation
obligation for its pass list, for x86-64 `Opt.X64Keeps P : ∀ g,
ShapeExtra g → progExtra g → ShapeExtra (P.unit g) ∧ progExtra (P.unit g)`,
proved for each pass the x86-64 pipeline runs. `progExtra` also checks
that every slot's alignment divides 16, which is the x86-64 frame
layout's restriction, so `Opt.Pre` takes only its target-independent
part, `Opt.ProgCommon` (positive slot sizes, calls agreeing with their
signatures, returns of the result type, which `Bridge.ProgOk` needs),
and the alignment check is in `X64Keeps`. A second back end (milestone 13) adds its own obligation
and reuses every pass's `correct` unchanged.

**How a pass joins the chain.** SSA.md 8.1's chain gains one link, in
`Main/Compose.lean`, between the bridge and SSA construction:

```
Cfg.flatLTS gs₁ FL   ⊑  Cfg.lts gs₁ E     Bridge.correct, on gs₁, each unit run at its own level
Cfg.lts gs₁ E        ⊑  Cfg.lts gs' E     Opt.run_refines                  (new)
Cfg.lts gs' E        ⊑  Cfg.lts gs E      Ssa.correct
```

The bridge's premises on `gs₁` come from the contract:

| Premise | From |
|---|---|
| `ProgOk gs₁` | `Pre.ok` and `Pre.prog`, as `Main.progOk_of_pipeline` does today |
| `FuncSymsUnique gs₁`, `InitRel`, `ImageAreaOK`, the layout's well-formedness | the headers (F7), through the existing lemmas about `middle` |
| `FreshAllocs' gs₁ E m₀` | `Pre.slots` of every unit of the link (section 2.2) |

Selection's premises, `Cfg.Ok` and `ShapeExtra`, are `Pre.ok` and
`Opt.X64Keeps`. **Selection per unit.** `Select.correct_with` today selects
every unit of the link with one list of optional rules. With mixed
levels, an `-O0` unit is selected with none and an `-O1` unit with its
level's rules, and B3 changes terminator lowering by level. PR 1
therefore generalises it to a rule list (and terminator mode) chosen
per unit, `Select.correct_per (us : List (Opts × Cfg.Unit)) : Refines
(Mx.lts (us.map fun (o, g) => selectWith (rules o) g) FL) … (Cfg.flatLTS
(us.map (·.2)) FL) …` *(to prove, PR 1)*. It takes the units paired with
their options, so no unit can be dropped by a length mismatch, and the
composition in `Main/Compose.lean` and the mixed-level tests use the
same pairing. The simulation
is per activation and each rule carries its own proofs, so this is the
same proof with the unit's list looked up where it is used. `Main/Theorems.lean` proves the four statements of
`Compile.compileObj` as before. Its type, `Compiler`, is unchanged. The
driver audit is not unaffected, though: `scripts/CheckStatementType.lean`
also checks the pinned `compileProgram_eq` and `emitText_eq` equations in
`scripts/main-compiler.txt` (docs/TRUST.md), which forward the unit tag
and profile into `Compile.Opts`. PR 1 extends both equations, and the
pinned text, to forward the level they receive into `Compile.Opts`. The
equations do not show that the driver passes the level the command line
chose: that choice, in `compileToAsm`, is trusted driver behaviour like
the tag's, and docs/TRUST.md says so. PR 1 adds a driver test that
distinguishes the levels (at `-O1` the object's report has every pass's
record, at `-O0` none, and the emitted code of a fixture differs).

**Separate links replay the level.** The driver checks a separate link
by recompiling each unit from its unit record (`CUnit.compileRecorded`,
docs/DRIVER.md, *Checking separate links*) and publishes the image only
if it matches. Once `-O1` changes the code, a unit replayed at another
level would not match. So PR 1 adds the level to the unit record,
replays each unit at its recorded level, and tests a checked separate
link of an `-O0` object with an `-O1` object. The explicit-source image
check (`lean-cc --check-image --c-unit=FILE.c`, `Driver/CheckImage.lean`)
recompiles through its own option parser, which rejects `-O1` today, so
PR 1 makes it accept every level the driver accepts, **per source unit**
(today it parses one option set and reuses it for every `--c-unit`), so
that a recordless image assembled from `-O0` and `-O1` outputs can be
checked. PR 1 fixes the syntax, and tests a two-source image whose
units were compiled at different levels, on fixtures whose code differs
between the levels.
The statement-deps goldens move with `Opts`, as they move with every
trusted change.

### 2.2 `FreshAllocs'` from a slot discipline

`Bridge.FreshAllocs'` says that in every state the linked program can
reach, an `alloc` finds no live instance of its slots. SSA construction
proves it by `Proof.Ssa.reach`: every reachable output state is related
to a reachable input state, because the output takes a step only where
the input takes the matching one. That argument fails for any pass that
removes undefined behaviour, such as dropping a dead `x := a / b`,
folding a branch on an indeterminate value, or evaluating a substituted
expression later than the source did. After such a change the output
can run past the point where the input went wrong. `BSim` is still sound
there (its `SilentBad` escape), but the output's later states have no
reachable input state to inherit freshness from.

So the framework replaces the reachability route by a static one, proved
once *(to prove, PR 1)*. A **slot discipline** for a function is an
annotation of each label with the set of its slots that have a live
instance there. It is checked to be:

* **seeded by the parameters**: at the entry, exactly the parameter
  slots, which `BindParams` makes live before the first block runs;
* **consistent on every edge**: a block's set is its predecessors' set at
  the end;
* **respected by `alloc` and `free`**: `alloc ss` has `ss` without
  duplicates and disjoint from the set, and `free ss` frees slots in it.

`Opt.SlotDisc g` holds when every function of `g` has one, decided by
`Opt.SlotDisc.check` with its soundness proof. The theorem is
`(∀ g ∈ gs, Opt.SlotDisc g) → Bridge.FreshAllocs' gs E m₀`, for every
environment, by induction on the linked program's own executions with no
reference to any source program. `FreshAllocs'` ranges over every
activation of every unit, so the premise is about **every** unit of the
link, transformed or not. That is why `SlotDisc` is a field of `Pre`,
and why PR 1 proves `Opt.SlotDisc (middle lc)` for every lowered unit:
`Lc`'s scopes nest, so linearisation's output has a discipline, and SSA
construction keeps every `alloc` and `free`. A pass that keeps every
`alloc` and `free` where it was and adds no path keeps it. A pass whose
candidate output fails the check falls back (F6). With this route in
place the SSA construction's reachability lemma is no longer needed for
`FreshAllocs'`; it stays, since nothing else changes.

### 2.3 Proved passes and validated passes

**Proved.** The transformation is a function, and its refinement is
proved for every input satisfying `Pre`, as SSA construction is. This
fits passes whose analysis is already proved, such as liveness
(`Cfg.liveIn`, a post-fixpoint, SSA.md 7), or that need no analysis.

**Validated.** The pass computes its result and a certificate with
unverified code (an analysis to a fixpoint, a value-numbering table),
and a proved checker decides whether the certificate justifies the
result:

```lean
def run (g : Cfg.Unit) (f : Cfg.Func) : Cfg.Func × Opt.Outcome :=
  match transform g f with
  | none         => (f, .noChange)
  | some (f', c) => if check f f' c then (f', .changed) else (f, .fallback)
```

`check_sound : check f f' c = true → Opt.LocalSim f f' c` *(to prove,
per pass)*, and one generic theorem gives the `BSim` from `LocalSim`. A
dataflow certificate is the analysis's fact at the start of each block.
The checker verifies, in **one pass over the blocks**, that these facts
are a post-fixpoint of the transfer functions and that each rewritten
instruction is justified by the fact at its point. It never iterates.
The analysis, which iterates, is native unverified code. Only its
completeness is at stake, and that is tested, not proved (section 6).

**Reporting.** `X64.Obj` gains a compiler-side field with each pass's
counts of the three outcomes (F6), which `Obj.toObject` forgets as it
forgets the frames. The counts therefore come from the audited path
(`compileProgram`, docs/TRUST.md) and the object that is written, and
`--time-report` prints them. The passes run inside the pure
`CUnit.emitText` call, which the driver times only as a whole, and no
second path from `lean-cc` to the compiler is added (the reachability
audit forbids one). Per-pass times come from a separate tool, not
`lean-cc` (`lake exe opt-timer`), which runs the pipeline stage by stage
on a unit, in its own runs: each middle-end pass, then selection,
allocation, destruction and emission, each timed. So `lean-cc`'s timed compiles do only the work of the
audited path (the protocol's `sqlite3.c` compile-time runs, which add
`--time-report`, and its workload builds, which report outcomes through
the mechanism of section 4.2 instead), and the compile-time verdict compares equivalent stages.

**Which to choose.** A validator is cheaper to prove where the analysis
is a fixpoint computation (SCCP, available copies, value numbering, loop
structure). Proving the algorithm itself would mean proving its result's
fixpoint property for each lattice. Checking a post-fixpoint is a local
argument about one block at a time. Termination is not left to the
checker, which runs only after the analysis returns: every analysis is a
total Lean function whose worklist terminates by a well-founded measure,
with no fuel and no iteration cap (PLAN.md, *Algorithms*): the pair of
the facts' total remaining lattice height and the worklist's length,
ordered lexicographically. A pop that raises a fact lowers the first
component (and may push successors); a pop that changes nothing leaves
the first and shortens the second. Only the analysis's soundness is left
to the checker.
A pass whose analysis is already proved (liveness), or that has none, is
proved outright. Each pass's choice is in section 3.

**The relations.** Most passes need one of four relations, which PR 1
(`TEq`), PR 5 (`MEq`), PR 6 (`FactSim`) and PR 11 (`HoistSim`) provide
once:

* **Equal states up to temporaries** (`Opt.TEq`): equal memories,
  environment state and logs; activations equal except for temporaries
  and code. The temporaries agree on every temporary live at the current
  point, as `Select.RS` already does on flat memory (SSA.md 5.4). This is
  the relation for constant folding and dead code elimination.
* **Facts at points** (`Opt.FactSim`): `TEq`, plus a certified fact at
  the current point that holds of the source's temporaries (an equality
  `x = y`, a constant `x = c`, an available expression). The validator's
  post-fixpoint check maintains it. This is the relation for SCCP,
  available copies and value numbering.
* **Hoisted values** (`Opt.HoistSim`, PR 11, for LICM): `FactSim`, with
  the temporaries that agree at a paired point defined per point. A
  hoisted temporary `t := e` is defined in the target's preheader, but
  in the source only where its original definition runs, which may be
  after an observable call in the loop body. So from the preheader until
  the source's original definition executes, `t` is excluded from the
  temporaries that must agree, and is related instead by the fact "the
  target's `t` equals `e` evaluated on the source's temporaries", which
  holds because `e`'s operands are defined outside the loop and not
  redefined in it. After the source's definition, `t` agrees as usual.
* **Memory equal except deferred bytes** (`Opt.MEq D`, PR 5): equal
  block structure and addresses, and equal contents everywhere except a
  set `D` of byte ranges that the pass may temporarily defer, and
  **equal everywhere** in every state where the environment, a callee or
  a contract can run (section 3.3, M3). `D` is a parameter: for slot
  promotion it is the bytes of promoted slots' live instances, for dead
  store elimination (M8) the bytes of a removed store until the
  overwriting one.

**What SSA gives a pass.** `Ssa.construct_ssa` proves `Cfg.Ssa` of the
construction's output when the input's floating temporaries are already
in SSA form (`FloatSsa`, SSA.md 3.4), which the pipeline does not
establish. Floating temporaries are not renamed until selection accepts
floating block parameters. Passes that rely on single definitions and
dominance therefore use **SSA of the non-floating temporaries**,
`Cfg.SsaInt`. Its proof is `construct_ssa`'s argument restricted to the
non-floating temporaries, which needs no `FloatSsa` *(to prove, PR 3)*.
They touch no floating temporary.

PR 3 also proves the **SSA value lemma** *(to prove)*. In a `Cfg.SsaInt`
function, at a reachable point that a definition `x := e` dominates,
`x` holds the value `e` has there, provided `e` is pure and reads only
temporaries, constants and symbols. The operands' definitions dominate
the definition, and a path that re-executes an operand's definition must
pass `x`'s definition again before it reaches the point. The lemma
needs every temporary that `e` reads, however deeply nested, to be
non-floating, since `Cfg.SsaInt` says nothing of floating ones (an
integer `fcmp a b` reads floating `a` and `b`, which may be reassigned).
It also excludes expressions that read a slot's address (`.slot s`): `Expr.eval`
reads the slot's current instance, which a later `alloc s` changes
without redefining any temporary (`alloc s; p := .slot s; free s; alloc
s` leaves `p` naming the first instance and `.slot s` the second). A
symbol's block (`.sym g`) never changes after startup. This is the fact
that copy propagation, value numbering and LICM use. `Cfg.SsaInt` is carried through the
chain, not assumed: `Opt.Pass` has a field `ssa : Cfg.SsaInt g →
Cfg.SsaInt (unit g)` for every pass that runs before the last pass
consuming it, and `Opt.run` proves `SsaInt` of every consumer's input
from the construction's output and those fields *(to prove, PR 3)*, and so
discharges the premise of `correct` for every pass with `needsSsa`
(section 2.1). A
pass that cannot keep it runs after all its consumers, or reruns
construction. Construction may also be rerun, as slot promotion
does (M3). It is proved for every `Cfg.Ok` input with distinct block
parameters (`Ssa.correct`).

### 2.4 Totality

Every pass is total and has no error branch (F6). `Main.compile_total`
needs `Opt.run_pre`, `Opt.run_refs` and the x86-64 pass list's
`Opt.X64Keeps`. `Pre` contains `Cfg.Ok` and `Opt.ProgCommon`, and
`X64Keeps` carries `ShapeExtra` and `progExtra`: the facts the checks after the middle
end and selection take, `refs` carries emission's body-dependent facts,
and placeability is re-derived for the output (section 2.1). A pass that cannot keep `Pre` or `ShapeExtra` for some
input falls back to that input, so both are always provable. `docs/COMPLETENESS.md` gains no
row (F6).

### 2.5 An `Mx` pass

The same contract on `Mx`: `Mx.Ok`, `NamesOk'` and the unit checks as
`Pre`, a `BSim` on `Mx.lts` for any choice of units, and the headers kept
(function names, parameter widths, signatures: what `IfaceMx` and
emission's checks read). Its link goes between `Select.correct` and
`Alloc.correct` in the chain. No such pass is in the first repertoire.
It is the home of later machine-level clean-ups (section 3, item B8).

## 3. The repertoire

### 3.1 Where the time goes now

The six programs of the micro suite (section 4.1) compile with `lean-cc`
today and give the same output under `gcc -O0`, `gcc -O1` and `lean-cc
-O1`. Measured on origin/main `892236cc0`, on the shared development host
(AMD EPYC 9R14, as the pinned machine, GCC 11.5.0, load average 45–95 on
192 CPUs, unpinned; median of five runs after a warm-up; **not
protocol-grade**):

| Program | `gcc -O0` / `gcc -O1` | `lean-cc -O1` / `gcc -O1` | `lean-cc` instructions / `gcc -O1` |
|---|---|---|---|
| `fib` (recursive calls) | 1.12 | 3.63 | 5.1 |
| `sieve` (byte array, nested loops) | 1.47 | 5.72 | 14.9 |
| `matmul` (int arrays, triple loop) | 2.26 | 10.82 | 20.4 |
| `collatz` (unsigned division, branches) | 1.46 | 8.55 | 11.3 |
| `interp` (a `switch` dispatch loop) | 1.36 | 12.05 | 12.5 |
| `isort` (insertion sort) | 3.48 | 18.79 | 15.1 |
| geometric mean | 1.72 | **8.70** | |

The instruction ratios are `perf stat -e instructions:u` counts. They
are counted with direct branches already substituted (below), so they
show the instructions that remain.

Even with direct branches, `lean-cc` executes 3 to 9 times the
instructions of `gcc -O0` (5 to 20 times those of `gcc -O1`), at a high
rate of instructions per cycle. In its static code, 42 % of
instructions are register-to-register moves, 8 % compute a slot's
address with `lea`, 7 % are 32-bit zero-extensions (`movl %eax, %eax`),
7 % load a constant into a register, and every jump is `lea r11; jmp
*r11`. A conditional branch is `lea; lea; cmp; cmov; jmp *r11` after a
`setcc` and a compare with zero. Five experiments on the same programs
separate the causes. Each is a rewrite of the emitted assembly or of the
C source, made only to estimate, and each output was checked against
`gcc -O1`. Geometric means are of the time ratio to `gcc -O1`:

* **Direct branches**: rewriting each `lea; jmp *r11` to `jmp l`, and
  each `cmov`-selected target to `jcc l_false; jmp l_true`, takes the
  geometric mean from 8.79 to **6.31** (−28 %). Also dropping the jumps
  to the next block changes nothing measurable (6.36).
* **Identity conversions**: on top of direct branches, also dropping
  `movq %rX, %rax; movl %eax, %eax; movq %rax, %rX`, an integer
  conversion between equal types whose operand and result share a
  register, takes the geometric mean from 6.17 to **5.40** (−12 %; 8–25 %
  fewer instructions). This was a second run, in which direct branches
  alone gave 6.17. Lowering emits these conversions for C's usual
  arithmetic conversions. In the `Cfg` of `s += x * 8 + i` they are two
  of nine instructions.
* **Compare-and-branch**: on top of direct branches, replacing `setcc;
  movzx`, the copies and the compare with zero by one `jcc` on the
  comparison's flags takes 6.31 to **5.75** (−9 %; 6–24 % fewer
  instructions).
* **Constants**: dropping the sign extension of a small constant just
  loaded (`movq $10, %rax; cltq`), which folding `conv (const c)` would
  do, changes `collatz` by 6 % of its instructions and the others by
  under 1 %.
* **Locals in memory**: compiling the same sources with `gcc -O1` and
  every local `volatile` costs **1.59×** against `gcc -O1` (worst
  `isort`, 3.26×), most of `gcc -O0`'s 1.79× in that run. `lean-cc`
  keeps every C local in a slot (COMPILER-ARCH.md, D2), so slot promotion
  is the largest middle-end item.

What remains after those is instruction overhead in selection and
emission. Every operand is copied through `rax` or `rcx`, every constant
is materialised, every result is copied back, and there are no immediate
or memory operands. The middle-end passes cannot remove it, and most of
the measured items are selection and emission changes. So the repertoire
has a **back-end track** (B) next to the **middle-end track** (M). The
two touch different files and proofs and can proceed in parallel, one
agent per PR.

### 3.2 The ordered repertoire

Proof cost is low, medium or high, relative to milestone 7's PRs: low is
a local rule or an `Opt.TEq` simulation with local obligations, medium
is a new relation, a validator with a lattice, or a trusted model
change, and high is a change to the memory relation, to the frames or to
the Kraken-level proof of every sequence. Expected benefits are the
estimates above, or reasoned where no estimate exists. Each is replaced
by a measurement in `docs/OPTIMISATIONS.md` when its PR lands.

| # | Optimisation | Where | Expected benefit | Proof | Cost |
|---|---|---|---|---|---|
| M1 | The framework, and constant folding of constant subexpressions | `Cfg` pass | about 1 % (6 % of `collatz`'s instructions); its value is the framework | proved: `Opt.TEq`, lockstep | low |
| B1 | Identity conversions selected as 64-bit copies, which the allocator coalesces and destruction drops | optional rule | 12 % less time | `RuleSound` | low |
| B2 | Direct branches (`jmp rel32`, `jcc rel32`) | emission, object model | 28 % less time; conditional branches from 21 to 11 bytes | inside `Emit.correct`; the object model admits fixed-width branches (`TRUSTED`) | medium |
| B3 | Compare-and-branch: a branch on a comparison selected as `cmp; jcc` | terminator lowering, with a `Cfg` substitution | 9 % less time | inside `Select.correct_per`; the substitution `Opt.TEq` | medium |
| M2 | SSA of the non-floating temporaries and the SSA value lemma (no code change) | proofs | none by itself: it enables M4–M7 | proved | medium |
| M3 | Slot promotion of scalar locals whose address does not escape, then construction rerun | `Cfg` pass | the largest middle-end item: of the order of the 1.59× that memory locals cost `gcc -O1` | proved: `Opt.MEq D` (`D` the promoted slots' live bytes), a liveness side condition | high |
| M4a | Forward substitution of single-use pure temporaries | `Cfg` pass | medium after M3: larger trees for the tiler | proved: `Opt.FactSim` | medium |
| M4b | Dead code elimination of pure instructions | `Cfg` pass | small to medium after M3: fewer instructions | proved: `Opt.TEq`, liveness | low |
| M5 | Sparse conditional constant propagation (SCCP), with branch folding and unreachable-block removal | `Cfg` pass | small before M3; medium after it and inlining | validated: lattice certificate and executable edges | medium |
| B4a | Multiplication by powers of two as a shift or `lea` | optional rules | small | `RuleSound` | low |
| B4b | 32-bit division and remainder by constants (64-bit multiply and shift) | optional rules | large on division-heavy code (`collatz`, digit printing), none elsewhere | `RuleSound` | medium |
| B4c | 64-bit division and remainder by constants | new `Mx` high-half multiply, optional rules | as B4b, for 64-bit code | `Mx` semantics, `RuleSound`, `Emit.correct` | medium |
| B5 | Operands in place and the result convention: register homes used directly, redundant zero-extensions dropped | emission | large: most of the 42 % moves and 7 % zero-extensions | inside `Emit.correct` | high |
| M6 | Global value numbering / common subexpressions | `Cfg` pass | medium: repeated pure arithmetic (index computations such as `j - 1` and `j * n` recomputed in loop bodies); repeated pointer arithmetic (`v + 4 * j`) is a `ptrAdd`, outside M6's first scope | validated: value-number certificate, SSA value lemma | medium |
| M7a | Loop-invariant code motion | `Cfg` pass | medium on loops, after M3 | validated: loop and preheader certificate, SSA value lemma | medium |
| M7b | Induction-variable simplification of addresses | `Cfg` pass | medium on array loops | validated: bounds certificate, unambiguous one-instance bases | medium |
| B6 | Caller-saved registers for values not live across calls; rematerialisation of constants and symbol addresses; live-range splitting | allocator, emission | medium: fewer spills and saves (only six callee-saved registers are allocated now, SSA.md 5.3) | behind `Alloc.correct` and `Emit.correct` | medium |
| M8 | Dead store elimination of stores overwritten before anything can observe them | `Cfg` pass | small, after M3 | `Opt.MEq D`, `D` the removed store's bytes | medium |
| M9 | Inlining, with a size model, of functions known to bind locally | `Cfg` pass (unit-level) | low on the micro suite; medium on real code (Lua, SQLite helpers), and it enlarges every other pass's scope | proved: two activations against one, memory equal wherever a contract can run; `Opt.Start`; changes headers (F7) | high |
| B7 | Tail calls | new terminator through `Mx` and emission | low: few calls in the suite are in tail position | new `Mx` and Kraken obligations | high |
| B8 | Later, each measured first: if-conversion to `cmov`, jump threading, block layout, unrolling, iterated coalescing | various | unknown; block layout measured at zero (B2's estimate) | per item | — |

A lettered row (M4a, M4b, …) is its own enablement and PR, with its own
measurement. The text below uses the unlettered name for the group.

**Why this order.**

1. **M1 first, for the framework.** Every middle-end pass needs the
   framework: the level in `Opts`, the contract for mixed levels, the
   slot discipline, the reporting of fallbacks and the new link. A
   framework without a client would go unexercised, so PR 1 carries the
   cheapest exact pass. Constant folding of constant subexpressions is
   lockstep: `Expr.eval` of the folded expression equals that of the
   original whenever the folding is defined, and an undefined operation
   on constants is left unfolded. So it removes no undefined behaviour
   and needs no SSA fact. Its own benefit is small, and the design says
   so (section 3.1). The alternative with a larger benefit, removing
   identity conversions, is exact only below the bridge: above it, an
   identity conversion of an indeterminate value is undefined, so
   removing one in a `Cfg` pass removes undefined behaviour. (B3 is
   different: its `Cfg` part is an exact substitution above the bridge,
   and only its fused compare-and-branch is selection's.)
2. **B1, B3 next, in parallel.** They have the best ratio of benefit to
   proof cost in the repertoire: 12 % and 9 %. B1 is one optional rule
   with its `RuleSound` proof, added to `Rules.opt` (SSA.md's PR 6c,
   merged as #292). B3 is a lockstep `Cfg`
   substitution through M1's framework and one more case of the proved
   terminator lowering.
3. **B2** is the largest single measured item, but needs a trusted change
   to the object model (section 3.3) and a cross-repository check
   (section 6), so it comes after the cheaper rules, in parallel with the
   middle-end track.
4. **M2 before M5–M7.** Those passes rely on SSA facts (M4 does not:
   dead code needs liveness, and forward substitution a fact within one
   block). Proving them once
   is cheaper than re-proving a special case in each pass.
5. **M3** has the largest middle-end benefit but the highest cost: the
   first memory relation above the bridge that is not equality. Its
   clients (M4–M7) become worthwhile only once locals are temporaries.
6. **M4, M5** are cheap (M5 once M2 exists), and after M3 they work on
   real variables.
7. **B4, B5** are back-end items scheduled by benefit. B5 has a larger
   benefit than any middle-end pass after M3, but its proof is the
   emission proof's, so it goes after B2 has settled the terminator
   sequences.
8. **M6, M7, B6** are medium on both counts.
9. **M8, M9, B7** are high-cost items with smaller or later benefit.
   Inlining's benefit shows on real programs, which the intake does not
   yet accept (section 4).

### 3.3 The passes, one by one

**M1. The framework and constant folding.** Every operator node of an
`Expr` whose operands are constants is replaced by the constant it
evaluates to under `Expr.eval`, when that evaluation is defined (a
signed overflow or a division by zero is left as it is). The proof is `Expr.eval (fold e) = Expr.eval e` for every
environment, so every instruction and terminator steps exactly as
before. The relation is equality up to code, and the pass touches no
temporary's definition, no memory instruction and no `alloc` or `free`.
`Pre` and `Refs` are kept because only constant subexpressions change.
PR 1's tests: folded conversions of constants (`(long)10`), a folded
comparison of constants, an overflowing signed constant expression left
unfolded, a division by a zero constant left unfolded, and the corpus
and difftest runs at `-O1` with zero fallbacks. The two negative cases
are checked on the pass's input and output in Lean (the operator is
still there after M1), not by running them: their execution is
undefined (C17 6.5p5, 6.5.5p5), so a differential run shows nothing,
and they are written outside contexts that need a constant expression
(6.6), which the frontend would fold or refuse before M1. Execution is
compared only for the defined cases.

**B1. Identity conversions.** The baseline emits no instruction for a
`conv` between equal widths (`convCode` returns its operand). The narrow
move comes from the enclosing assignment's tile (`setCode`, `Rules/Code.lean`),
which writes a result of width under 64 with a 32-bit `mov`, and which
emission makes `movq; movl; movq` even when operand and result share a
register. So B1 is an optional rule for the whole assignment `t := conv
x` with equal widths, and for `t := x`, that selects a 64-bit register
copy instead.
`RuleSound` relates registers on their low bits only (`RegsHold`,
`DestHolds`; a narrow call result may leave the high bits arbitrary,
`Mx.ResultIn`), so B1 is proved at the operand's width: the copy's low
bits are the conversion's value, and below the bridge the conversion is
the identity on bits. The copy keeps high bits that the narrow move
cleared, so nothing else (B5 in particular) may take B1's result as
zero-extended. The
allocator already gives a copy's two registers one colour where it can
(SSA.md 5.3), and destruction drops 64-bit self-moves.

**B2. Direct branches.** `Backend/X64/Seq.lean` emits jumps as `lea r11,
[rip + l]; jmp r11`, and selects a conditional target with `cmov`. The
trusted object model refuses every `jcc` and relative `jmp`
(`VerifiedCCSpec/Target/X64/Obj.lean`, `layoutBranch`, `dirSize?`),
because GNU `as` encodes them short when the displacement fits, so their
size would depend on the layout. B2 has three steps:

1. **Cross-repository**: the asm library's interface relaxes label
   branches today; its encoder's `X86Asm.Encode.BranchSize.near` is an
   encoding choice, not a form that its program type or printer can
   mark. So the library must add a forced-near branch to its program
   type and print it so that GNU `as` emits the near form whatever the
   distance (for example with the `{disp32}` pseudo-prefix). That is a
   `cross-repo` issue to `lean-verified-asm`. The object-model PR
   depends on that interface landing on the producer's green `main` and
   on a separate PR here that updates the pin (PLAN.md, *Cross-repository
   work*). This repository pins the asm library to a compatibility
   branch until the coordinated `TRUSTED` PR that adopts its `main`
   together with `lean-c-frontend`'s (docs/TOOLCHAIN.md), so that
   migration is a prerequisite of B2's pin: green upstream CI alone does
   not unblock it. The asm program type is carried by `Object.asm` and is part of
   the trusted specification (docs/TRUST.md), so that pin PR is itself a
   trusted interface change: it records the upstream change, with the
   new form refused by `Obj.lean` until step 2, under normal review.
2. **`TRUSTED`** (a change to a trusted definition, so it gets its own
   PR, its mutation entry and the trusted-change label; under the
   project's standing decisions 22c and 23a, a trusted-definition PR that
   leaves `Correctness.lean`'s statement text unchanged does not wait for
   Kim, and this one leaves it unchanged): the object model admits exactly those forced-near
   branches, with the encoder's near size, and still refuses the
   relaxable ones and `jrcxz`. The branch's target is defined once, as
   the label's address, in the asm library's interface, the object
   model, Kraken's instruction and the linked-image read-back (a
   `.rel (.label l)` displacement would resolve to `endPC + addr(l)`,
   not `addr(l)`), and the PR proves their destinations equal for `jmp`
   and `jcc`, with forward and backward fixtures. Its layout also checks
   reach: it admits
   a forced-near branch only when its target is a bare local label (no
   addend, not a global, weak or otherwise preemptible symbol, so no
   relocation remains for the linker) in the same section, and that
   label lies within a signed 32-bit displacement of the branch's end.
   It refuses the object otherwise, so the checked artifact cannot
   contain a branch that GNU `as` could not encode, whoever produced it.
   (The emitter's size bound below is what makes that check pass for
   this compiler's output.) The displacement is the model's, so it agrees
   with GNU `as` only if every instruction between the branch and its
   target has the size `as` gives it. `Object.Models` still admits forms
   whose model size differs from `as`'s (a `lea` whose displacement the
   encoder shrinks but `as` does not, docs/TRUST.md), so the object model
   admits a forced-near branch only in a section that contains no such
   form anywhere, or B2 first makes the model refuse those forms. A
   mismatch before the branch would shift the section offsets, and with
   them the alignment padding (`Obj.itemDir`) inside the branch's span,
   so the check is on the whole section's layout, padding included, not
   only on the span's instructions. It gets one mutation entry
   (docs/design/MUTATIONS.md), and the linked-image check, which compares
   resolved branch targets (PLAN.md, *Testing* item 6), covers the bytes.
3. Each terminator's sequence and its Kraken proof change
   (`Proof/Emit/Seq*`).

A fixed width does not make the displacement reach, and a `jcc` measures
its displacement from a later address than the `lea` it replaces. So
emission checks reach explicitly: every block and edge trampoline that a
branch targets is in the same function, and a function's emitted code is
bounded by the sizes emission already computes for the layout. Emission
uses direct branches in a function only when that size is below
2^31 bytes less the longest sequence, so that every displacement from
any branch's end fits in 32 bits, proved from the bound, and only when
the whole section is eligible under the object model's rule below (no
emitted form in the section whose model size differs from GNU `as`'s,
in any function, now or after a later B-track change, each of which
re-proves this). Otherwise the function keeps the present sequence, unchanged with its present
premises. So B2 adds no reach failure and no new source restriction, and
the lowering stays total.

A jump to the next block is kept: removing it would make the size of the
code depend on its layout, and it measured nothing.

**B3. Compare-and-branch.** Lowering defines a condition's comparison in
a temporary and branches on it (`t := a < b; branch t`). A lockstep
`Cfg` rewrite substitutes the comparison into the branch when the
definition is the block's last instruction and `t` is not live after the
branch. The comparison is then evaluated one step later, with no step in
between, and fails exactly when the source's did, so no undefined
behaviour is removed. The substitution counts the branch's edge
arguments as uses: `t` may be passed to a successor's block parameter,
and then it is not substituted. Selection's terminator lowering then
selects `branch (cmp op a b)` as one compare feeding `Mx.Term.br` (flags
fused, COMPILER-ARCH.md D4), at `O1` and above. Before B2, emission
lowers that `Mx.Term.br` with its present `cmov` and indirect jump, which
already removes the `setcc`, the copies and the compare with zero. With
B2 it becomes `cmp; jcc`. Only the second needs B2's object model. This is not an optional
rule: PR 6c's rules (`RuleSound`) are straight-line `Mx` code, and
`selTermK` uses the fixed branch rule and passes the optional list only
to the operands, so no rule can choose a terminator. B3 is a second case
of the proved terminator lowering, selected per unit (section 2.1), with
its proof inside `Select.correct_per`. The baseline case
(`Rules/Baseline.lean`, `branchRule`, which evaluates the condition into
a register and compares it with zero) stays, for other conditions and
for `O0`.

**M2. SSA of the non-floating temporaries and the value lemma.** Proofs
only (section 2.3). Tests: the lemma's restriction to expressions
without `.slot` is witnessed in the IR by two `Expr.eval` results of
`.slot s` around a `free s; alloc s` that differ (a C-level comparison
of the two pointers would itself be undefined, since one is dead).

**M3. Slot promotion.** A slot is *promotable* when it is writable (a
`const` local, initialised by `init`, is not: a write-back to it would
be a `store` to a non-writable block, which is undefined), not floating,
every access to it is a whole `load`, `store` or `init` of one
non-floating scalar type whose size is the slot's, and its address
`.slot s` appears nowhere else: not in pointer arithmetic, comparison or
conversion, a call, a copy, or a stored value. Then no pointer to the
current instance exists anywhere, by provenance (the address is never
revealed), and no other function and no environment operation can reach
it. Each access becomes a temporary's definition or use. A parameter's
slot is promoted only when every access to it is at the parameter's own
type, the one `Cfg.BindParams` binds it at, and it is then read once per activation, in a new prologue
block that the pass inserts before the entry and that has no
predecessors. A valid `Cfg` may have back edges to its entry block, so a
load placed in the entry block itself could run again after a store
without a write-back. The prologue load is unconditional where the
source's loads may not have been, so it must not fail: PR 5 proves it
succeeds on every entry from the successful parameter binding (the slot
is live, of the parameter's size, and the load's alignment requirement
is the slot's own, which `BindParams` met), and declines a slot where
the load could require more alignment than the binding did. A load is not free of effects in general: loading pointer
bytes at an integer type exposes the pointee (`Mem.Decode.int`,
`ExposeFrags`), which a later contract can see. So the promoted loads,
including the one moved to the entry, must leave all of memory
unchanged, not only produce the right value. Matching types are not
enough: `Mem.encode` accepts a size-matching `.mixed` value containing
pointer fragments, an integer load of which exposes the pointee, and a
pointer load of concrete bytes can take `ptrInts` and advance `ambNext`.
So PR 5 states a byte-representation invariant for promoted slots (the
slot's bytes are always the encoding, at the slot's type, of a value
whose decoding at that type has no effect on memory: an integer value
for an integer slot, a whole pointer for a pointer slot), proves it at
every store, `init` and parameter binding of the slot, and declines a
slot where it cannot (C17 6.2.6.1p4–p5 distinguish an object's
representation from the value read from it). The write-back stores the
temporary's value with the same type as the source's last store, so it
reproduces the source's abstract bytes exactly (encoding is a
function). Construction then reruns, putting the
new temporaries in SSA form (SSA.md 3.2, written for this client).

Three side conditions make the change unobservable:

* **No stale value is read.** The promoted temporary is not live just
  after any `alloc` of its slot: on every path from an `alloc`, a store
  comes before a load. This is checked with the proved liveness of the
  promoted function. Without it, a fresh instance in a loop would read
  the previous iteration's value where the source reads an indeterminate
  one. With it, the source never reads the indeterminate contents.
* **The temporary holds what a load would return.** A store does not
  imply defined bytes: storing `.undef` and loading it back at a
  multi-byte integer type gives `.mixed`. So the promoted temporary is
  not related to the stored value but to its round trip through memory
  at the slot's type (`decode (encode v)`), and a store `store (.slot s)
  v` becomes `t := v` only where PR 5 proves that every consumer of `t`
  (expressions, stores, call arguments, returns) behaves the same on `v`
  and on its round trip. Where it cannot, the slot is not promoted. The
  load-after-store lemma *(to prove)* states the round trip.
* **Memory is equal wherever something else can look.** An external
  call's contract precondition sees the whole memory
  (`Contract.pre` receives `Mem.envView`, which hides only the
  environment's own definitions), so it could observe a private slot's
  bytes. A precondition that held in the source could then fail in the
  output, introducing undefined behaviour that the source does not have.
  A freed instance keeps its block and its bytes (`Mem.free`), so
  a contract can see them after the slot's lifetime ends too. So the
  promoted value is **stored back to its slot before every call**,
  internal or external (an internal callee may make an external call;
  when milestone 9 admits inline assembly, an `asm` statement is an
  external event whose contract sees `Mem.envView` too, so the `asm`
  slice makes it a write-back point, or disables promotion in functions
  that contain one),
  **and before every free of the slot**, explicit or at return, so that
  the bytes of every dead instance are the source's. A write-back is made
  only where the current instance has been stored on every path from its
  `alloc`. Where it has been stored on none, its bytes are still the
  fresh ones in both programs and nothing is written. Where it has been
  stored on some paths but not others, the slot is not promoted, so a
  write-back never reads a temporary that the instance has not set. A loop without calls
  keeps the full benefit, and the store at a scope's exit runs once per
  exit. No reload is needed after a call, because nothing can write the
  slot without a pointer. Memory, including the block table and the
  allocation counter, is then equal in every state where the
  environment, a callee or a contract can run, and differs only in the
  bytes of live promoted instances in between (`Opt.MEq D`, `D` those bytes). This keeps the statements' quantification over
  every environment, with no new premise on contracts.

The `alloc` and `free` stay, so the slot declarations and the
allocation discipline are unchanged and the slot discipline holds. (The
emitted frame may still change, for example with more spills under
higher register pressure; it stays under the existing layout proof.) Its concurrency obligation stays open (section 6):
a slot whose address never escapes is not reachable by another thread's
code, but if milestone 10 keeps a contract's view of the whole memory, a
contract called in another thread after a release-acquire pair could
inspect a promoted slot's block while its bytes are stale.

**M4. Forward substitution and dead code.** A pure, non-floating
temporary with exactly one use (edge arguments count as uses, and a
use that is a branch's edge argument is never substituted, since
`Select.termExtra` requires edge arguments to be temporaries), in the same
block, with no intervening redefinition of its operands, and whose
definition reads no slot address (`.slot s`, which a `free s; alloc s`
in between would rebind) and no floating temporary, is substituted into
its use,
so the tiler sees `store p (a + b * 8)` as one tree. A pure instruction
whose result is not live is removed. Both can remove or delay undefined
behaviour (a division that is never evaluated, or is evaluated later).
The slot discipline is unaffected, since no `alloc` or `free` moves, and
`BSim`'s `SilentBad` escape covers the source's earlier failure, because
the source's failure is silent at the related pair (no event comes
between it and the pair). Dead code is proved with `Opt.TEq`. Forward
substitution needs more: in `t := x + 1; ext(); return t` the source has
computed `t` before the call and the target evaluates `x + 1` after it,
so agreement on live temporaries says nothing about the source's `t`
there. Its relation is `Opt.FactSim` with the fact "the source's `t`
equals the value of `x + 1` in the target's temporaries", carried as an
invariant at every related pair between the definition and the use (as
`BSim` needs, not only at reachable pairs). It holds because the
operands are temporaries that nothing redefines in between, and an
expression reads no memory.

**M5. SCCP.** Wegman and Zadeck's algorithm over non-floating
temporaries of integer type: a lattice of unknown, a constant integer,
and varying. Pointer temporaries are always varying: above the bridge a
pointer has provenance, and two pointers with one address (one past an
object, and the start of the next) are not interchangeable, so a bit
pattern cannot certify a pointer's value. The analysis tracks
executable edges, not only blocks.

The certificate is each temporary's lattice value and the set of
executable edges (each edge of each terminator separately, so two edges
from one block to one label are two edges). The checker verifies:

* **closure**: the entry is executable, as is every block with an
  address-taken label (section 4.2); every edge of an executable block's
  unconditional jump is executable; of a branch whose condition is a
  certified constant, the selected edge is; of any other branch, both
  edges are; a block is executable when an executable edge enters it;
* **values**: every definition in an executable block evaluates, under
  the certified constants, to its temporary's certified value (or below
  it in the lattice), and every block parameter's certified value is
  justified by the argument on **every** executable incoming edge
  (`join(1)` and `join(2)` on two edges make the parameter varying);
* **foldings**: each folding is justified. Folding a branch keeps the
  selected edge with its own arguments.

An indeterminate value (`.undef`) is never folded to a constant. An
operation that is undefined on constants (signed overflow, a division by
zero) is left unfolded. An empty or partial executable set fails the
closure check, so no certificate can drop a reachable block. LICM (M7a)
reuses this checker, closure included.

Then blocks that no executable edge enters are dropped, except the
witnesses that keep the imports (section 2.1). The kept fragment is
computed first, against the candidate output: for each foreign symbol
the candidate would no longer reference, one witness block holding a
reference to it (in its body, or in its terminator as a `.sym g` edge
argument of an unconditional jump, which M4a may have substituted
there) is kept, and when the reference is in a terminator, that edge's
target is kept too, repeatedly. Only then are terminators rewritten: a
kept terminator that carries a kept reference stays as it is, and every
other kept terminator whose successors are removed becomes `trap`
(`Cfg.Term.trap`). So every import survives, however the blocks chain;
no new edge is made, so the slot discipline (which checks every edge,
unreachable ones included) is unaffected; the kept blocks are
unreachable, so this changes no execution; and every retained block's
edges stay inside the function, so `Cfg.FuncOk` holds. This changes the
graph but no path's `alloc` and `free`. It replaces the milestone-2
spike's toy constant propagation (`Spike/ConstProp.lean`,
COMPILER-ARCH.md section 5).

**B4. Strength reduction** as optional selection rules: unsigned
division and remainder by a constant through a high multiplication and
shift, signed ones with the correction step, and multiplication by a
power of two as a shift or `lea`. Each is a `Rule` with its side
condition and its `RuleSound` proof (flat `Cfg` against straight-line
`Mx`, SSA.md 6.1). `Mx`'s multiply returns only the low half
(`Mx/Sem.lean`), so the first PR covers what the existing `Mx`
instructions can express: 32-bit division and remainder by a constant
through a 64-bit multiply and shift, and the multiplications. General
64-bit division by a constant (the multiplication-based recipe, for
divisors other than those a shift or identity handles: unsigned division
by a power of two is a right shift, C17 6.5.7p5, and by one the identity)
needs a high-half multiply, a new `Mx` operation
with its `Mx` semantics, its selection and its `Emit.correct` proof, and
is its own, later PR.

**B5. Operands in place.** Emission reads an operand from its home
register directly and writes the result to its home, instead of copying
through `rax`/`rcx`, and drops a zero-extension where the result
convention makes it a no-op. It is a change to every sequence and to its
proof, so it goes after B2 and is split by instruction class.

**M6. Value numbering.** Dominator-based global value numbering over pure
non-floating expressions that read no slot. A later occurrence of an
available expression is replaced by the earlier temporary. The
certificate is the replacement map with, for each entry, the earlier
definition. The checker verifies dominance (from the certificate's
dominator tree, itself checked against the edges) and syntactic equality
of the expressions after substitution. The SSA value lemma gives the
equality of values. Pointer instructions (`ptrAdd`, `ptrCmp`, …) are
memory-model operations, not expressions, and are excluded until a later
PR shows that two evaluations of them agree.

**M7. LICM and induction variables.** Pure, non-floating expressions that
cannot fail, read no slot address and no floating temporary, and whose
operands are defined outside a loop are hoisted to a new preheader. An
expression that can fail (a division, a signed overflow, a shift by a
count out of range) is not hoisted without a complete non-failure
certificate (below): even one executed on every first iteration could fail before an
event that the source emits first, which `Beh.Improves` does not allow.
Non-failure is about the operands as well as the operator: `Expr.eval`
fails on an indeterminate operand (`asInt`), and `INT_MIN / -1` fails
with a non-zero constant divisor. So an expression is hoisted only when
every operand is certified defined at the preheader (a constant, or a
temporary whose dominating definition is an operation that yields a
defined integer whenever it succeeds) and its operator is total on
every defined integer of its type (unsigned and bitwise arithmetic,
comparisons, conversions, and right shifts and unsigned left shifts
whose count is a certified constant in range: a shift by a negative
count or by at least the promoted width is undefined, C17 6.5.7p3, even
with a defined left operand). A signed left shift is not total (`C.intArith`
rejects a negative operand or an unrepresentable result) and is hoisted
only with a certificate that its operands are constants for which it is
defined. A division is hoisted only with a certificate that both
operands are constants and the quotient defined. M7a computes those
constants itself on its own input, with M5's analysis, and its checker
validates them as part of its own certificate: a certificate from an
earlier pass would not describe M7a's input, since passes in between
rewrite the body and a level may skip M5. The certificate is the
loop's blocks, header and preheader. Induction-variable simplification
rewrites an address recomputed from the loop counter (`v + 4 * j`) into
an incremented pointer where the increment stays in bounds of the
object. That is a memory-model fact (`ptrAdd` in the C semantics), and
`ptrAdd` has an effect besides its value: on an ambiguous base it can
fix `Mem.ambChoice`, which a contract can see, and a back-edge increment
runs at other points than the source's address calculation. So this
part is restricted to bases that are a slot or symbol address
directly (`.slot s` or `.sym g`, never a pointer value, which may be an
unresolved `.amb` that normalises to one block while `InstrStep.ptrAdd`
commits the original) whose block is the same live
instance at the recurrence's initialisation, at every increment and at
every replaced use: a symbol, or a slot whose `alloc` and `free` are
outside the loop (a slot allocated inside the loop names a fresh block
on each iteration, and `Mem.PtrAdd` needs a live block), validated against the loop's
bounds certificate, or left for later. Defined increments are not
enough: the certificate must also establish that the recurrence equals
the original address expression at every replaced use, with the index
at its own type. An index that wraps (an `unsigned char` going from 255
to 0 while the recurrence advances to `v + 256`) breaks the equality, so
the index's range is certified not to wrap, or the use is not
replaced.

**M8. Dead stores.** A contract precondition sees the whole memory,
including every block ever allocated, its bytes, and the allocation
counter (`Mem.envView`). So above the bridge a store may be removed only
if the same bytes are overwritten before any point where the environment,
a callee or a contract can run, or the slot's lifetime ends (a call, a
free, a return), and nothing reads them in between. A store has effects
besides its bytes: one through an ambiguous pointer can fix
`Mem.ambChoice`, which a later overwrite does not undo and a contract
can see. So M8 removes only stores to `.slot s` of the current function
directly, which are never ambiguous and affect only their bytes. That is
what M8 covers, with `Opt.MEq D`, `D` the removed store's bytes until
the overwriting store.

Removing an unused slot, or splitting an aggregate slot into scalar
slots, changes the block table that contracts can inspect, and no
write-back restores the allocation history. Neither is provable above
the bridge under the present C semantics, so both are left out (section
10). Their benefit (smaller frames, aggregates in registers) is
recovered in part by M3 on the scalars that lowering already splits out,
and by a later pass below the bridge if measurement shows it pays.

**M9. Inlining.** The callee's body is copied into the caller, with the
callee's temporaries renamed into fresh caller temporaries, and its
slots renamed into fresh caller slots, with the same sizes,
alignments and writability, and its parameters bound to their slots by
`init`, as `Cfg.BindParams` does, so that a `const` parameter's
read-only slot is initialised legally and its block looks the same to a
later contract. The copied parameter loads are promoted by M3 where
the slot is writable: in the global pass order inlining comes before
slot promotion, so promotion and the passes after it see the inlined
bodies. A call starts
with every temporary indeterminate (`Cfg.Act.start`), but a copied body
runs with the caller's temporaries, which may hold a previous execution's
values. So M9 inlines a callee only when every use of a temporary in it
is preceded by a definition on every path from its entry (checked with
the proved liveness: no temporary is live at the callee's entry), so
that no copied use can observe a value from before the call. The relation maps a
source activation pair, caller and callee, to one target activation, and
the internal call to silent steps (calls between our units have no event,
COMPILER-ARCH.md D1). It uses `Opt.Start` (section 2.1): only with the
startup binding of function blocks does a direct call run the body that
was inlined. A callee is inlined only when it is known to bind at run
time to this definition (PLAN.md). In the first version that means
internal linkage only. Functions with external linkage follow the
code-model rules for local binding (docs/design/CODE-MODELS.md) once
those land. A callee whose address escapes keeps its own definition as
well. The size model limits growth against the code-size soft target. It
changes headers (F7). The memory must stay equal wherever a
contract can run, block table included: the renamed slots are allocated
where the callee's entry allocated them (its parameters first, as
`BindParams` does), in the same order, and freed where its return freed
them, in the same order. A return frees the activation's live list in
list order, and `Mem.free` records each block's time of death, so the
order is observable. `SlotDisc` tracks only a set, so M9 inlines a
callee only when a list-valued discipline (the live list, not the set)
is the same on every path to each return, and the PR shows that a slot block's recorded kind does not
distinguish the two. A deeper frame can only exhaust the stack sooner,
which the statements already allow as a fault after a source prefix.

Two kinds of callee are declined. A non-void callee with a path that
returns no value (`ret none`, falling off the end) is not inlined: the
call is defined when its value is unused (C17 6.9.1p12), and
`Cfg.retInternal` then gives the destination a `.void` value that the
inlined expression language cannot write, so no copy reproduces it
exactly (a trap would change a defined path, an ordinary integer would
invent a value). The PR's tests include such a callee whose result is
discarded, beside ordinary value and void returns. And a function with
an address-taken label is neither inlined nor cloned: a label value in a
static initialiser points into the original function, so a copied
indirect jump would enter the original code with the wrong activation
(GCC's documentation of labels as values forbids the same).

**B7. Tail calls** need a terminator for a call in tail position, through
selection, `Mx` and emission. Reusing the caller's frame changes the
callee's stack addresses, and those are observable: a callee can pass the
address of its own local to an external function, and `Mx.Step.callExt`
records the pointer's bits in the event. So a tail call cannot be proved
by a same-layout `Mx.lts` simulation, even when no caller slot escapes.
It needs a proof at a boundary that relates different stack placements,
which is its own design. That proof must also keep the caller's live
objects alive and in place for as long as C keeps them (C17 6.2.4p6): in
`int f(void) { int x = 7; return g(&x); }`, `g` may read `x`, directly
or through a pointer published earlier, so such a call is not a tail
call, and the design must show which calls are. Like M3 and M8, B7 is
disabled in every unit once threads are admitted, until its concurrent
refinement is proved, since a unit cannot know whether it will be
linked with code that starts threads. Low benefit on the suite, so last, and
designed in its PR.

## 4. Measurement

### 4.1 What can be measured now

`lean-cc` compiles none of the thirteen protocol workloads today. The
software tracker lists their blockers: string literals, `void *`
conversions, calls of variadic functions, floats, aggregates as values,
function pointers, further function forms, VLAs (the two Benchmarks Game
programs that need them, milestone 9), atomics (SQLite), `volatile` and
attributes (Lua), and the intake's name and bound restrictions. So each
optimisation is measured on:

1. **The micro suite** (PR 1, `bench/micro/`, this repository's own
   sources, Apache-2.0). These are the six programs of section 3.1,
   written inside the current intake: integers, pointers, one-dimensional
   global arrays, loops, `switch`, calls, and output through `putchar`.
   Each is built with `lean-cc -O0`, `lean-cc -O1`, `gcc -O0` and `gcc
   -O1`, and its output is checked against `gcc -O0`'s. A script reports,
   per program, `perf stat` instructions and cycles (user space), the
   median wall time of five runs, and `.text` bytes. **Instruction counts are the primary
   local metric**: they barely depend on the host's load, which on the
   shared development host is 40 to 300 on 192 CPUs. Wall times there are
   indicative only, and so labelled. The suite grows with the intake,
   each new slice adding programs that exercise it. It is not part of
   the benchmark protocol and gets no target.
2. **The test corpus** (`scripts/codegen-baseline.sh`, SSA.md 9): `.text`
   bytes and `compileUnit` time per file, with both compilers run from
   one directory on the corpus pinned at `8460710b`, as every milestone-7
   PR reported (docs/BENCHMARKS.md). The script runs at the driver's
   default level, `-O0`, so PR 1 gives it a level option and each pass's
   row is measured at `-O1`. Each PR adds a row to that table.
3. **The register-allocation corpus** (`tests/regalloc-corpus.sh`):
   colours and spills, for the back-end items.
4. **Generated programs** (`tests/difftest/gen_slice.py`): every pass's
   correctness on the difftest seeds at `-O1` (PLAN.md, *Testing* item
   1), and compile time on the largest functions, for the speed budget
   (section 5).

### 4.2 The protocol workloads

As each protocol workload enters the intake, its `lean-cc -O1` ratio
against `gcc -O1` is measured on the pinned instance under the protocol
(docs/BENCHMARKS.md, *Running*: target mode, five runs, the idle rule of
load at most 1 at the start and 2 at the end) and reported informally,
without `--targets`. The tracker shows it. From the blocker lists, the
first candidates are the Embench workloads and `bg-fannkuchredux`. The
Embench workloads wait for strings, `void *`, variadic calls, aggregates
and further function forms. `bg-fannkuchredux` waits for string literals and
variadic calls (it prints with `printf`) as well as VLAs, in milestone
9.

**When the targets can first be evaluated.** `compare.py --targets`
gives a verdict only when every workload is measured: an excluded
workload fails the "no exclusions" target (docs/BENCHMARKS.md). So the
1.15× geometric-mean target, and the 2× worst-workload target, can first
be evaluated when the last workload compiles. That needs the rest of
milestone 4's language slices (strings, `void *` and pointer
conversions, varargs, floats, aggregates, function pointers, further
function forms, `volatile`, attributes, GNU extensions), and milestone
9's VLAs (`bg-fannkuchredux`, `bg-spectralnorm`) and atomics (SQLite).
The compile-time target needs `sqlite3.c`, which needs nearly the same
set. The language slices are not all: both Lua workloads link with
`-Wl,-E` (`bench/run.py`), and the mandatory linked-image check refuses
a compiled unit's definitions in the executable's dynamic symbol table
(`Target/ImageCheck.lean`). So checked support for that export
configuration is an exit prerequisite as well, or the Lua workloads stay
excluded and no verdict is possible. So is GNU labels as values, through the optimiser as well as the
frontend. Lua's dispatch table is static data initialised with
`&&label`. Keeping the labelled blocks is not enough: an indirect jump
can enter such a block from any `goto *` of the function, bypassing a
temporary's definition, a preheader or a scope's `alloc`, and SSA,
liveness, the slot discipline, value numbering, LICM and the edge
transfers all depend on which paths enter a block. So the slice must
first model a function's indirect successors (every address-taken label
of the function, with its scope and parameter transfers) in `Cfg`, and
every pass then treats each address-taken block as a root, reachable
and never removed or renamed, with those edges in its analyses. Until
the slice does, a function with an address-taken label or a `goto *`
runs no `Cfg` or `Mx` pass at all. Both
Lua builds compile `lvm.c` with its computed-goto dispatcher (the
frontend defines `__GNUC__`, and the builds do not set
`LUA_USE_JUMPTABLE=0`), and the frontend refuses `goto *`. That is a
`cross-repo` item for `lean-c-frontend` and a slice here. The
alternative, building both compilers with Lua's switch dispatcher,
would change the pinned workload and need the baseline remeasured under
the protocol, so it is not proposed.

`lua-objects` also takes a path outside the theorem on successful runs:
the `-DLUA_USE_LINUX` build implements coroutines with `_setjmp` and
`_longjmp`, and the workload's generator yields. PLAN.md compiles
`setjmp`/`longjmp` as external calls outside the theorem and asks that
this be documented. So that workload's runs count as performance
evidence for the verdict, as any compiled program's do, but not as
evidence covered by the theorem, and the exit report and
docs/BENCHMARKS.md say so. The generated code must still work on that
path, which an ordinary call's `Cfg` edge does not model (`_setjmp`
returns twice). So a function that calls a returns-twice function
(`setjmp`, `_setjmp`, `sigsetjmp`) runs no `Cfg` or `Mx` pass and keeps
the `-O0` pipeline's code, and B7 never tail-calls one; the exit build
of `lua-objects` exercises a real yield and resume (its output is
checked). No further support is an exit prerequisite.

**The code-size target is checked separately.** Milestone 8 runs until
the performance, code-size and compile-time targets are met (PLAN.md,
milestone 8), but `compare.py --targets` only reports the code-size
ratio, without failing on it, because PLAN.md's *Testing* item 9 calls it
a soft target. The verdict's builds must also satisfy the zero-fallback
rule. `bench/run.py` checks only the binaries' output and does not
collect reports, and adding `--time-report` to the benchmark's compiler
flags would make `compare.py --targets` refuse a verdict (the new
compiler's flags must equal GCC's). So the exit work adds a
harness-managed check, outside the recorded flag list, on the measured
invocations themselves: the harness sets an environment variable
(provisionally `LEAN_CC_OUTCOMES=DIR`, which is not a compiler flag, so
the recorded flags stay exactly `-O1`) under which `lean-cc` writes each
unit's outcome counts, taken from the audited object, to a file in that
directory. The write follows the driver's output rules for
`--time-report` (docs/DRIVER.md): the destination may not alias an
input, a header or a published output, and is refused otherwise. Every
compilation the harness makes reports so: the timed
workload builds, every untimed build (CoreMark's validation build with
`-DVALIDATION_RUN=1`) and every `sqlite3.c -c` repetition behind the
compile-time verdict. A replay of the compile would not do as
evidence for the measured one: an object carries no outcome data, and a
replay may differ in its inputs or its execution, so the measured
invocation needs its own report. The check fails
unless every unit's report is complete and every fallback count zero. So milestone
8's exit needs, besides a passing verdict,
the total loadable size's geometric mean at most 1.25× `gcc -O1` from
the same protocol results. The exit report also gives `.text`, the
read-only tables and the total loadable size against both `gcc -O1` and
`gcc -Os`, as PLAN.md's *Testing* item 9 asks; the threshold is against
`gcc -O1` only. That check is mandatory while PLAN.md is
unchanged. Waiving it would be a change to milestone 8's exit criterion,
which only an amendment to PLAN.md can make.

So milestone 8 is not closed by its own PRs alone: its exit criterion is
first checkable after milestone 9's VLA and atomics slices. Its passes
land before then, each with its measured benefit on what compiles.
Question 1 in section 9 asks how this is to be recorded.

## 5. The compile-time budget

The target is at most 3× `gcc -O1` on `sqlite3.c` (PLAN.md, *Testing*
item 9). `gcc -O1` takes 7.74 s there on the pinned machine
(docs/BENCHMARKS.md, *Sample results*), so `lean-cc -O1` has **23.2 s**,
measured from source to object.

What the existing pipeline already uses, measured locally and
**non-protocol** on five generated programs (`gen_slice.py`, seeds 1–5,
`+loops,+switch,+goto`, 14–22 KB each):

* a fixed start-up of 1.7 s (`lean-cc --version`), about 0.22× of
  `gcc -O1`'s 7.74 s on `sqlite3.c`, and about 7 % of the 23.2 s budget;
* the frontend, `compileUnit` and the assembler together at 2.0–2.7× the
  time of `gcc -O1 -c` (whose own start-up is 0.01 s), with `compileUnit`
  at about 4 µs per byte of source.

If that ratio carries over to `sqlite3.c`, the base pipeline is near
2.5× (plus the start-up's 0.22×), which leaves the optional passes and
their validators roughly 20 % of the base pipeline's time at 2.5×, and
under 3 % at the upper extrapolation (2.7× + 0.22×). So until `sqlite3.c`
compiles, the budget below is a provisional threshold, to be recomputed
then:

* **All passes together** (analyses, transformations and validators) add
  at most 20 % to the whole `-O0` invocation's time (frontend,
  `compileUnit`, assembler) on the test corpus and on the generated
  programs. This is measured as the change in the whole invocation, not
  the passes alone: a pass that shrinks the code makes selection,
  allocation, rendering and assembly cheaper (live-entry zeroing,
  SSA.md PR 6b, cut `compileUnit` by 20 %), and the net figure is the
  one the target sees.
* **Each pass** adds at most 5 % net, and its validator takes no longer
  than the transformation it checks.
* **Complexity**: every checker is one pass over the function and its
  certificate, linear in their size up to set operations, with no
  iteration. Every analysis is a worklist over a lattice of bounded
  height, with the bound stated in its PR. A stress test of large
  generated functions (deep loop nests, many live temporaries, as SSA.md
  3.4 tested construction) records each pass's growth.
* **Peak memory**: PLAN.md asks for peak memory to be measured from the
  first milestone. Every enablement PR reports peak resident memory
  (`/usr/bin/time -v`) of the test corpus and of the generated programs
  at `-O1`, before and after, next to the times, so that a pass cannot
  land with a memory regression that leaves the time unchanged.
* **Per pass, reported**: `opt-timer` (section 2.3) reports each pass's
  and each back-end stage's time on a unit, in runs separate from the timed compiles, and is run
  on `sqlite3.c` alongside the protocol once `sqlite3.c` compiles.
  `lean-cc --time-report` keeps reporting the whole middle end and back
  end as today, plus the outcome counts.

When `sqlite3.c` first compiles, the budget is recomputed from its
measured base pipeline on the pinned machine. If the base already
exceeds 3×, the remedy is in the base pipeline (the start-up, the
frontend, the quadratic steps SSA.md 3.4 lists), and no pass is
removed to pay for it without a measurement.

## 6. Obligations that cut across the passes

* **Zero fallbacks** (PLAN.md, *Testing* item 7). The driver defaults to
  `-O0` (F3), and the existing intake and differential tests run
  `lean-cc` without a level, so at that level no pass runs and a count of
  zero would prove nothing. PR 1 therefore puts the `-O1` run and the
  report check in the shared harnesses, not in `tests/run.sh` alone: the
  differential driver, the ABI harness, the external-corpus scripts, the
  build-system harness (`tests/build-systems/run.sh`, whose Autoconf,
  CMake and Meson builds compile through `CC`, so its report flag goes in
  `CFLAGS` as well as `LDFLAGS`, and whose direct `--check-image
  --c-unit` replays pass the build's level explicitly, as
  `tests/link-image.sh`'s do), the image-check tests
  (`tests/link-image.sh`, whose `--emit-c-unit` compiles and
  `--check-image --c-unit` recompiles run at `-O1` as well) and the
  corpus script each compile at
  `-O1` as well, with `--time-report`,
  whoever calls them. So the nightly workflow's direct invocations (the
  full seed ranges, the external corpora, the ABI runs) are covered as
  well as `tests/run.sh`'s quick modes and its intake and fixture areas.
  A helper that every such harness calls, rather than a list, makes the
  `-O1` run cover new areas by default. They fail
  unless every unit's report has a record for every pass of the level,
  each pass's three counts sum to the number of functions it was
  scheduled to process in that unit (so a pass skipped on some functions
  is caught, not only one that did not run at all), and the fallback
  count of every pass is zero. The milestone exit builds are checked the
  same way. "No change" decisions are counted separately and are not
  failures. A pass whose analysis always found nothing would pass that
  check, so every enablement PR also adds a positive fixture that fails
  unless the optimisation fires. For a `Cfg` or `Mx` pass, the pass must
  report `changed` on it and the emitted code show the rewrite. For an
  optional selection rule (B1, B4), which reports no outcome, the
  tiler's per-rule hit count (reported with the outcome counts) must be
  non-zero for that rule and the emitted code show the rule's sequence.
  For an emission change (B2, B5), which applies at every level, the
  fixture checks the emitted instructions (for B2, a `jcc rel32` and no
  `lea; jmp *%r11`). That fixture, with the corpus counts of
  `changed`, is the test of the analysis's completeness.
* **Concurrency (milestone 10).** PLAN.md asks that the concurrency
  theorem be preserved by every optimisation. Until milestone 10 states
  it, each memory-touching pass keeps a rule that its PR records: no pass
  moves, merges or removes a memory access across an atomic operation, a
  fence or a call. Slot promotion (M3) is not exempt: its slots are
  unreachable by other threads' code, but not necessarily by another
  thread's contracts, so under milestone 10 it stays enabled only with a
  proof that the write-back points cover every point at which another
  thread, or a contract another thread calls, can observe the block.
  Write-backs at atomic operations and fences may be part of that proof,
  but are not by themselves enough: another thread may call a contract
  before this thread reaches any of them. A unit cannot know whether it will be linked into
  a program with threads (another unit or a foreign component may start
  them), so until that proof lands, milestone 10 disables promotion in
  every unit, or provides a sequential-only mode that the link checks. The same criterion applies
  to every dead-store rewrite of M8, not only to its exception: another
  thread's contract may inspect a slot between two stores even when the
  writing thread crosses no atomic operation, fence or call, so M8 is
  likewise enabled with threads only given that proof. Each such pass's entry in
  `docs/OPTIMISATIONS.md` names its milestone-10 obligation, so the
  concurrency PRs know which passes to re-prove under the C11-fragment
  model.
* **Volatile.** A volatile access is its own instruction, with its event
  (COMPILER-ARCH.md, section 6). No pass removes, duplicates or reorders
  one.
* **Debug information (milestone 11).** Optimised code makes variables
  unavailable at some points, and PLAN.md's *Testing* item 5 measures
  availability. Passes keep no debug mapping now. The DWARF-location
  validator of milestone 11 will need, at each point, where each C
  variable's value is. Every pass that changes where a variable's value
  is held, or removes the temporary that holds it, therefore records in
  its PR the location mapping it would hand on: M3 (a slot becomes a
  temporary), M4 and M5 (a temporary is substituted or removed), M6 and
  M7 (a value moves to an earlier temporary), M9 (a callee's variables in the caller). Milestone
  11 designs the mapping from these records.
* **Interposition.** Only definitions known to bind locally are inlined
  or assumed (M9). No pass assumes anything about a foreign function
  beyond its contract.
* **Reproducibility** (F8).
* **Cross-repository.** B2 needs the asm library to express and print a
  forced-near branch (section 3.3). The milestone-8 exit also depends on
  `lean-c-frontend` accepting GNU labels as values (`goto *`, `&&label`),
  which both Lua workloads need (section 4.2): a `cross-repo` request to
  the frontend first, then a separate pin update here, then the slice,
  producer first as PLAN.md asks. No other item needs a change in another
  repository.

## 7. Recording

`docs/OPTIMISATIONS.md` has one row per optimisation: where it lives,
its PR, its expected benefit (written before implementation, from this
design or the PR's own estimate) and its measured benefit (instructions,
time and `.text` on the micro suite, and the corpus row, with the commit
and host). Once workloads compile, it also records the protocol ratios. A
measured benefit that turns out negative is recorded too, and the pass
stays out of the pass list until it pays for itself.

## 8. The pull requests, in dependency order

Two tracks, which can proceed in parallel. Within a track the order is
the dependency order. M-track PRs touch `Compile/Opt/*`, `Proof/Opt/*`,
`Compile/Pipeline.lean` and `Main/*`. B-track PRs touch `Backend/X64/*`
and `Proof/Emit/*` or `Proof/Select/*`.

0. **This design** (`docs/design/OPT.md`, `docs/OPTIMISATIONS.md`,
   `docs/SOURCES.md`). No compiler change.
1. **The framework and constant folding (M1).** `OptLevel` and
   `Opts.optLevel` (VerifiedCCSpec, no statement text), with the driver
   setting it from `Codegen.optLevel`. `Compile.middle o`, `Opt.Pass`
   with mixed-level application, `Opt.run` and its composition lemmas,
   `Opt.Refs`, `Opt.Start`, `Opt.TEq`, and the slot discipline with its
   checker and `SlotDisc → FreshAllocs'`. The new link in
   `Main/Compose.lean` and the generalised `middle` lemmas. Selection per unit
   (`Select.correct_per`), with the tiler's optional rules off at
   `O0`. The level in the unit record and its replay, the driver
   test that distinguishes levels, the audit equations, the outcome
   counts, `opt-timer`, and the `-O1` test runs that check the counts. The micro suite and its
   script. Then M1 with its tests and its measured row. The PR may split
   into 1a (framework, with an empty pass list) and 1b (M1) if the first
   grows past review size. 1a changes no `-O1` code, but it does change
   `-O0` code, by turning `Rules.opt` off there (F3); that change has its
   own measured row. The base line of `docs/OPTIMISATIONS.md` predates
   #292, so PR 1 re-measures it on its own base commit before M1's row.
2. **Identity conversions (B1)**, an optional rule added to `Rules.opt`,
   its own PR (2a).
   **Compare-and-branch (B3)**, its own PR (2b), after 1, with the
   present `cmov` lowering; its `cmp; jcc` form comes with 4. The 9 %
   estimate was measured with direct branches, so B3's full benefit is
   measured after 4, and its row records both.
3. **SSA of the non-floating temporaries and the value lemma (M2).**
4. **Direct branches (B2)**: first the cross-repository interface on the
   asm library's green `main` and the pin update here, then the `TRUSTED`
   object-model PR, then the sequences.
5. **Slot promotion (M3)**, after 3, with the load-after-store lemma and
   `Opt.MEq D`.
6. **Dead code elimination (M4b)**, after 1, then **forward
   substitution (M4a)**, each its own PR.
7. **SCCP (M5)**, after 3.
8. **Strength reduction (B4)**, optional rules in `Rules.opt`: multiplication by
   powers of two (B4a), then 32-bit division and remainder by constants
   (B4b), then 64-bit ones with the high-half multiply (B4c), each its
   own PR.
9. **Operands in place (B5)**, after 4, split by instruction class.
10. **Value numbering (M6)**, after 3.
11. **LICM (M7a)**, after 3, and after 7 for its certified constants,
    then **induction-variable simplification (M7b)**, its own PR.
12. **Allocation improvements (B6)**: caller-saved registers,
    rematerialisation, live-range splitting, each its own PR.
13. **Dead stores (M8)**, after 5.
14. **Inlining (M9)**.
15. **Tail calls (B7)**, after its own design. Then section 3's later
    items, each measured before it is committed to.

Every optimisation is enabled by its own PR, with its own before and
after measurement against the pipeline without it, so that a regression
in one cannot hide behind a gain in another. A PR that must carry two
(none is planned) measures each separately by enabling them one at a
time.

Each PR records its expected benefit in `docs/OPTIMISATIONS.md` when it
opens and its measured benefit before it merges, with the corpus row in
docs/BENCHMARKS.md. A PR whose measured benefit is negative does not add
its pass to the pass list.

## 9. Questions for the coordinator

1. **Milestone 8's exit criterion.** The targets cannot be evaluated
   until milestone 9's VLA and atomics slices, the frontend's labels as
   values (with its pin update) and checked dynamic exports (section
   4.2). Options:
   (a) milestone 8 stays open, its PRs landing alongside milestones 4 and
   9, and closes on the first protocol verdict that passes together with
   the code-size target met as well, with no change to PLAN.md; (b) a dated PLAN.md note giving milestone 8 an interim
   exit on the workloads that compile, the final verdict moving to
   milestone 9's end; (c) reorder milestones 8 and 9 in PLAN.md.
   **Recommended: (a).** Milestones already overlap (4 is open while 7 is
   done), and the passes' value is measurable on the micro suite now.
## 10. Left out, deliberately

* Removing unused slots and splitting aggregate slots above the bridge
  (M8's former items). Contracts see the block table (`Mem.envView`), so
  these change what a precondition can observe. They need a pass below
  the bridge, or a C-semantics change to what contracts may see, which
  would be a trusted change and is not proposed.
* Profile-guided decisions: there is no profiling run in the build.
* Optimisations needing whole-program knowledge across translation units
  (link-time optimisation). The theorem is per unit and composes by
  linking (COMPILER-ARCH.md D1). No interprocedural assumption crosses a
  unit.
* Floating-point algebraic rewrites. Floating operations keep their exact
  IEEE semantics, and `-ffast-math` is refused (docs/DRIVER.md).
* Exploiting C17 6.3.2.1p2 (the read of an uninitialised automatic
  object whose address is never taken). The semantics defines that read
  (docs/C-SEMANTICS.md, *Bytes and the uninitialised-read rule*), so no
  pass may delete the path that makes it.
