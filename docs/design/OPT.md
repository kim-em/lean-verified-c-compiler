# Optimisations (milestone 8): the pass framework, the repertoire and the measurements

Status: **design for milestone 8**. PR 1a (the optimisation level,
section 8) has landed, with the measurements of section 7, and so have PR
1b-i (the pass framework with an empty schedule; section 2.1, *As
implemented*), PR 1b-ii-a (the slot discipline, section 2.2, and the
Theorem 2 chain over any schedule, section 2.1), PR 1b-ii-b (the
model-only classification, section 2.1; `Opt.BSim` and `Opt.MxBSim`,
sections 2.1 and 2.5; `Opt.TEq`, section 2.3; the witness plan, section
2.1; and the compile-time cap calculator, `scripts/compile_caps.py`,
section 5), PR 1b-ii-c (totality over any schedule, section 2.4) and
PR 1c (#863: constant folding, M1, the first pass of the schedule; section
3.3, *M1*) and M2 (#1024: SSA of the non-floating temporaries and the
SSA value lemma, no code change; section 2.3), and B3, compare-and-branch
(PR 2b-i, #1546, the selection case, and PR 2b-ii, the pass after constant
folding; section 3.3, *B3*), and M3-b and M3-c-1 (slot promotion's
checker and its selection; section 3.3,
*M3*), and M3-c-2's first part (the rewrite and the pass `promote`,
which runs M3-c-1's selection, with the privacy of promoted slots proved and the invariant
of its simulation defined), and M3-c-2b-i (the invariant preserved
along every valid tracking of the execution from a state meeting its
premises, and every such execution tracked), and M3-c-2b-ii-1 (the
raw rewrite's actual records move as a tracking at each matched,
flow-sound step), and M3-c-2b-ii-2 (the raw program refines the input
with no escape), and M3-c-2b-ii-3 (`promote` meets the pass contract,
`Pass.Correct`), and M3-c-3a (`promote` keeps x86-64's checks after the
middle end, `X64Keeps`), and M3-c-3b (`promote` the schedule's first
pass, at every level but `-O0`, with its searches by well-founded
recursion; its measurement goes in docs/OPTIMISATIONS.md's M3 row), and
M3-d-1 (the selection of parameter slots, which the pass does not use
yet), and M3-d-2a (the prologue's rewrite and the selection's refusals,
with the invariant and the pass's facts over them; the pass does not
admit parameters yet); the rest
has not (section 8). It fixes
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

B2 also changes a trusted interface: the asm library's program type,
carried by `Object.asm`, gains the forced-near branch form. The PR
that first pins an asm-library commit containing that form records the
effect on the trusted boundary in docs/TRUST.md: the coordinated
migration (section 6) if the commit it adopts already has the form,
otherwise a `TRUSTED` pin PR after it (section 3.3). B2's own PR
updates docs/TRUST.md for the object model: the forms it admits, what
establishes their reach and size, and what still relies on the printer
and the assembler, and links `docs/TARGET-SEMANTICS.md`'s encoding
account to the object-level rule for the new form.

The C semantics and the totality premises are unchanged. If a later step
finds that it needs a change to statement text, it stops and asks first;
such a change waits for Kim's review.

Statements marked *(to prove)* are not in Lean yet. Each is owed by the
PR named in section 8. Lean names are provisional until that PR.

## 1. Where an optimisation lives

```
 Lc.Unit
   │  linearise, then ssa                         (milestone 7: Compile.middle)
   │  (Cfg.prune between them, milestone 9: identity on static units)
   ▼
 Cfg.Unit, block memory (SSA construction's output; section 2.3)
   │  ── Cfg passes (section 2), by level ──       new: Compile/Opt/*.lean, Proof/Opt/*
   │     each Cfg → Cfg, proved on Cfg.lts:
   │     constant folding, slot promotion, SCCP, DCE, GVN, LICM, inlining, …
   │  Cfg.prune                                     milestone 9, after the last pass
   │  checkLinearised (B.ready, for x86-64          after the second prune
   │    ShapeExtra; then progExtra; then DynOk.checkUnit)
   │  (memory bridge: a proof step between the two semantics, no code)
   ▼
 Cfg.Unit, flat memory
   │  selectFor o (baseline rules; optional rules and compare-and-branch
   │    at every level but O0)
   ▼
 Mx.Unit
   │  ── Mx passes, by level ──                     new, proved on Mx.lts
   │  alloc, destruct, emit (B2, B5 at every level; optional modes by level)
   ▼
 Obj
```

An improvement to the generated code lives in one of four places, each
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
   emission**: no new link. An optional rule carries the whole
   `Rules.Rule` contract (`RuleSound`, flat `Cfg` against straight-line
   `Mx`, with its scratch, reference and non-empty-code obligations) and
   is covered by `Select.correct_with` over rules (SSA.md, section
   6). A new case of selection's terminator lowering is proved inside
   `Select.correct`. A change to an emitted sequence is proved inside
   `Emit.correct` (SSA.md, section 5.6). Identity conversions, the
   selection case of compare-and-branch (B3's substitution of the
   comparison into its branch is a `Cfg` pass, with its own link), strength reduction, addressing modes and direct
   branches live here.
4. **A change to allocation, destruction or across stages**: no new
   link; proved inside the stages' links (`Alloc.correct`, …). B6, and B7's tail calls
   (selection, `Mx` calls, allocation, emission; not an `Mx` pass).

Below the bridge there are no indeterminate values (`Cfg.flatLTS`
evaluates on bit vectors, and an integer conversion between equal types
is the identity there, `Expr.feval`). Above it, an operation on an
indeterminate value is undefined for an integer conversion or an integer
operator (`Expr.eval`, through `asInt`), while a copy of one is defined. A
rewrite that is exact below the bridge can therefore remove undefined
behaviour above it. A pass above the bridge may still remove undefined
behaviour, through the refinement's escape (section 2.1: a genuine
failure of the input, `Opt.BadAfter` in `Opt.BSim`),
but a rewrite that is exact only below it is simplest to prove there.
A failure's cause is what it is (an integer division or remainder by
zero is undefined behaviour, C17 6.5.5p5, and the classification of
section 2.1 lists it as genuine on determinate operands within their
types' ranges; `a / 0` with `a` indeterminate is model-only); section 2.1's stronger guarantee, that every
escape is genuine undefined behaviour or an environment contract
violation, holds when no model-only failure is reachable.

### Decisions

* **F1. Passes go between SSA construction and the checks after the
  middle end.** `Compile.middleAt o lc = prune (Opt.run o (middle lc)).1`
  (`middle lc` stays the level-independent `ssa (prune (linearise lc))`:
  SSA construction's lemmas are stated over it, and it is the schedule's
  input; since PR 1b-ii-a the bridge is stated over the units after the
  passes, `middles`, section 2.1).
  `checkLinearised` stays where it is, after the last pass and
  milestone 9's second prune (`Cfg.prune`, docs/design/VLA.md section
  4.3; a first prune runs between linearisation and SSA), so its rows in
  `docs/COMPLETENESS.md` stay and totality owes their checks through
  every pass (section 2.4): `B.ready` (row 8; x86-64's `ShapeExtra`),
  `progExtra` (row 9), and, since milestone 9's PR 1c, the dynamic
  slots' discipline `DynOk.checkUnit` (row 9a), discharged on x86-64
  from `ShapeExtra`, which admits no dynamic form
  (`checkUnit_of_shapeExtra`). PR 1 updated rows 8 and 9's stage
  (`Opt.run o (ssa (linearise lc))`, with the prunes since milestone 9's
  PR 1d) and proof references (the passes'
  preservation lemmas).
* **F2. The optimisation level is part of `Opts`.** PLAN.md asks that
  `-O0` run no optional optimisation, and that the driver accept `-O`,
  `-O1` and `-O2` (docs/DRIVER.md, *Code generation, recorded in `Codegen`*). Before PR 1a the
  driver recorded the level (`Driver/Flags.lean`, `Codegen.optLevel`,
  `O0` by default as in GCC), but the compiler could not see it; PR 1a
  added `Opts.optLevel`.
  The theorems are about `Compile.compileObj`, which calls
  `Compile.compileUnit` and projects its result, so a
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
  level. In the checked translation unit the level does not change the
  predefined macros (`-E` already follows GCC's): they stay the
  frontend's defaults at every level, which `-D` and `-U` still override (docs/DRIVER.md: `__NO_INLINE__`
  defined, `__OPTIMIZE__` and `__OPTIMIZE_SIZE__` not), so a source's
  elaborated input is the same for accepted invocations that differ only
  in level and the level changes only
  compilation after elaboration. Defining `__OPTIMIZE__` could change
  what glibc's headers expose (header-specific macros, and through
  further gates `extern inline` definitions and fortified wrappers);
  that would be its own change with real-header fixtures, and none is
  planned here.
* **F3. `-O0` means no `Cfg` pass, no `Mx` pass and baseline rules
  only.** The optional selection rules (`Rules.opt`, SSA.md's PR 6c,
  #292, and the rules here) are optional optimisations, so at `O0` the
  tiler gets an empty list of optional rules. From #292 until PR 1a the
  pipeline used `Rules.opt` at every level, the driver's default `-O0`
  included, so this changed the code `-O0` emits (PR 1a, `X64.rulesFor`): PR 1 measures that change on its
  own, as its own row, and not as part of M1's benefit. Changes to emission (direct branches, operands
  in place) are not optional: they change the one emission that every
  level uses, as the milestone-7 emission with registers did. Only those
  sequence changes (B2, B5) are baseline. Every other change inside an
  existing stage (B3's terminator mode, B6's allocation changes, B7's
  tail calls) is optional, and is switched by the level where it is
  chosen, so `-O0` gets none of it. Because
  `O0` is the driver's default, every test that is meant to exercise the
  passes passes an enabling level, initially `-O1`, explicitly (section 6).
* **F4. Backward simulations throughout** (COMPILER-ARCH.md, D6). Every
  `Cfg` pass is proved by a backward simulation from the output to the
  input (`Opt.BSim`, giving `Opt.Refines`; section 2.1), and every `Mx` pass by
  an exact backward simulation (`Opt.MxBSim`: every failure matched, a
  target resource fault aside, which the refinement permits after any
  source trace (docs/design/RESOURCE-FAULT.md), no escape (no
  `Opt.BadAfter` alternative) in its step, final, progress or failure
  cases; section 2.5): that
  is the framework's chosen proof form. The generic conversion of a forward simulation into the backward
  refinement needs determinism of the target, and `Cfg.lts` is not deterministic: the environment's steps and the
  memory model's placement choices are choices. (A `Cfg` block runs its
  instructions in list order; the source's evaluation-order choices are
  resolved before `Cfg`.) There
  is no determinacy or receptiveness lemma to flip a forward simulation,
  and none is planned. No proof, by either route (`LocalSim` included),
  identifies two outcomes of an oracle-consulting step by uniqueness at
  `σ_gcc`; positive facts about the permitted outcomes stay available
  (PLAN.md, decision 72; docs/design/CHOICE-ORACLE.md).
* **F5. A pass is proved, or checked by a proved validator, never
  trusted.** Section 2.3 gives the shape of each.
* **F6. Three outcomes; refusal is not an error.** Every pass terminates,
  with three outcomes, which it reports separately (the one exception, a
  residual certificate shape check, is below):
  * **changed**: it returns its result;
  * **no change**: it found nothing to do, and returns its input (the
    explicit "no change" decision of PLAN.md, *Verified optimisation*);
  * **fallback**: it attempted a change that a check refused (a
    validator's rejection, a failed slot-discipline check, or an output
    that would not keep `Opt.Pre`), and returns its input.

  A fallback is not an error, but PLAN.md's *Testing* item 7 counts every
  one as a failure (section 6). A malformed certificate is not a
  fallback. A certificate's representation should leave no shape to
  check: a fact for every block of the input and of the output, and
  references only to their blocks and temporaries. Where a pass's type
  cannot guarantee that, the residual shape check returns a separate
  internal-error result, with a row in `docs/COMPLETENESS.md` and a proof
  that it is unreachable, as PLAN.md asks, and that pass's PR adds the
  result to this contract.
* **F7. Passes keep the units' headers, with one named exception.** (The
  headers carry the facts stated of them: names, symbols, the C-side
  sizes of `Bridge.symsOf`, the startup blocks' C side. The source
  interface `Open.Iface` comes from the linked C units and their tags;
  its compatibility with the prepared post-pass units (`IfaceMx`), the
  layout and the data image are of the post-pass bodies as emitted and
  loaded, section 2.1, *As implemented*: a pass can change an emitted
  function's byte extent, not its C-side size.) The
  headers are the target, the ordered symbol list, the string records
  (`strs`), the visibility attributes (`visAttrs`), the globals and the
  declarations, and for each function its name, signature, slots, object
  tables (`Func.tables`, which give its slots' declared types, c17-profile
  PR 3b), dynamic slots (`dyns`, milestone 9), parameters, temp entry
  parameter (`resParam`), size of a result returned in memory
  (`resBytes`, which the return to the environment's exposure reads) and
  variadic record (`va`), in order. `FuncSymsUnique`, the symbols and their C-side
  sizes (`Bridge.symsOf`) and the startup blocks' C side are stated through these headers
  (`postFunc_name`, `heads_middles`, `middleAt_unit`, …), so header
  equality carries them to the units after the passes. `Cfg.funcIn` is
  not a header fact: lookup after the passes finds the function by the
  same key, with the same header, and returns it mapped through
  `postFunc` (`funcIn_middles_get`), so its body is the pass's; the
  interface, the layout and the data image are of the post-pass units as
  emitted, placed and loaded (section 2.1, *As implemented*). One planned pass changes a function's slots: inlining (M9),
  where a caller gains its callee's slots. It generalises the header
  contract to "the same names, signatures and parameters, and slots whose
  layout facts the frame lemmas re-prove", and the frame, layout and
  interface lemmas with it. It cannot implement the contract's `header`
  field (`Opt.Pass.Correct.header`) as stated below.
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
  nodup  : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup   -- a shared IR invariant selection requires
  prog   : Opt.ProgCommon g                            -- slot sizes, calls, returns (Bridge.ProgOk's; progExtra adds the x86-64 alignments)
  slots  : Opt.SlotDisc g                              -- section 2.2

/-- A pass applied to some of the units of a link: each unit is either
left as it is or transformed, and an input unit selected for
transformation is in SSA of its non-floating temporaries if the pass
needs it. -/
def Opt.Pass.Some (P : Opt.Pass) (gs gs' : List Cfg.Unit) : Prop :=
  List.Forall₂ (fun g g' => g' = g ∨
    (g' = P.unit g ∧ (P.needsSsa → Cfg.SsaInt g))) gs gs'

-- `P.func g f := (P.run (P.prep g) f).body`, and `P.unit g` maps `P.func g` over
-- the functions: defined outside the structure. The back end's
-- application (`P.x64`, section 2.3) returns the committed unit and its
-- final outcomes together, and both compilation and the report use it.

/-- A pass's result on one function (F6). Only `changed` carries a
function, and one that differs from the input, so "no change" and
"fallback" return the input by construction and a `changed` count
counts real changes. -/
inductive Opt.Result (f : Cfg.Func) where
  | changed (f' : Cfg.Func) (ne : f' ≠ f)
  | noChange
  | fallback

def Opt.Result.body {f} : Opt.Result f → Cfg.Func
  | .changed f' _ => f' | .noChange => f | .fallback => f

structure Opt.Pass where
  name   : String
  /-- Unit-wide inputs (the unit itself, for passes that read callees,
  and the witness plan of the kept imports), computed once per unit. -/
  prep   : Cfg.Unit → Opt.UnitCtx
  run    : Opt.UnitCtx → (f : Cfg.Func) → Opt.Result f
  /-- F7: the header of every function is kept. -/
  header : ∀ g f, Opt.Header (run (prep g) f).body = Opt.Header f
  pre    : ∀ g, Opt.Pre g → Opt.Pre (unit g)
  /-- Emission's checks read only references the input already had. -/
  refs   : ∀ g, Opt.Refs (unit g) ⊆ Opt.Refs g
  /-- The foreign references present in the input IR are kept. -/
  imports : ∀ g, Opt.Foreign g ⊆ Opt.Foreign (unit g)
  /-- Whether `correct` may assume SSA of the non-floating temporaries. -/
  needsSsa : Bool
  /-- The new link of the chain, for every mixture of levels. -/
  correct : ∀ gs gs' E m₀, (∀ g ∈ gs, Opt.Pre g) →
    Opt.Start gs m₀ → Some gs gs' →
    Opt.Refines (ModelOnly gs) (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])
```

`Opt.Refines` *(PR 1)* is `Sem.Refines` with every escape (a source
failure at a prefix of the target's trace, which the failing step's own
event may end; `Opt.BadAfter` is the simulation's form of it, in
`Opt.BSim`. There `Opt.BSim.ub` matches a target's undefined behaviour
by `Sem.SilentBad`, the source silently reaching undefined behaviour of
any kind, an exact match and no escape, or an environment contract
violation, an escape at that trace) either undefined behaviour of the
source that the classification lists as genuine (`GenuineUbAfter`,
section 2.1, *As implemented*; for operators lowered from C, undefined
in C at their computation type) or an environment contract violation;
its composition takes a premise. The
premise is on the last source of the composition (`Opt.Refines.trans`):
it does not start in undefined behaviour, and no model-only failure is
reachable from it. A model-only failure is a
step into undefined behaviour from a state the classification marks
(`ModelOnly gs (c, log)` is `¬ Genuine gs c`, below, on the control
component of a `Cfg.lts` state): it covers every failure the model has where the admitted
source profile (an accepted edition, with the profile's specified
extensions) defines the behaviour, and also undefined cases the list
leaves out deliberately (`ftoi` out of range, a failure an
indeterminate operand causes, every memory, pointer and call failure,
each unless an operand in a listed case is among those a successful
step of the instruction or terminator needs, which makes the state
genuine whatever else fails in the step; for a branch,
its condition, or the taken edge's arguments once the condition has a
truth value); through the schedule, the composed relation's escapes
land at failures of the schedule's input, so the schedule's guarantee
needs the premise only there. `Cfg.Unit` carries no edition, so both are judged
conservatively across the editions: `c17-127`'s failure at the
determinate use is model-only in a C17 unit too, and stays in the
premise until #267's widening defines the C99 case; an exclusion
instead changes the covered domain (PR 1, section 3.3). Its
sources are the "Less defined than C17" table of docs/C-SEMANTICS.md, the
*Not yet kept out* rows of docs/C-SEMANTICS.md, and, for `c17-127`, #267's
indeterminate-read fix and widening. Without the premise, passes still
give `Sem.Refines`. It implies `Sem.Refines`
and composes by its own `trans`: `Opt.run_refines` keeps `Opt.Refines`
through the whole schedule under the premise, and concludes
`Sem.Refines` without it. `Main/Compose.lean` (since PR 1b-ii-a) consumes
that unconditional `Sem.Refines` conjunct, never the `Opt.Refines` one,
whose premise the main theorems do not take (with the conservative
`ModelOnly gs`, any reachable step into undefined behaviour from a state
outside its genuine list, a load out of bounds say, already falsifies
it; an environment violation does not). The
validated route's generic lifting concludes the same relations.

*As implemented (PR 1b-i, 2026-12-19).* The code and the contract are
separate: `Opt.Pass` (`Compile/Opt/Pass.lean`) is the pass's data
(`name`, `prep`, `run`, `needsSsa`, `levels`), and `Opt.Pass.Correct`
(`Proof/Opt/Pass.lean`) its obligations, the fields above with these
exact forms:

* `header : ∀ g f, Header (P.func g f) = Header f`, where `Header f` is
  `(f.name, f.sig, f.slots, f.tables, f.dyns, f.params, f.resParam, f.resBytes, f.va)`
  (F7; `f.dyns`, the dynamic slots, since milestone 9's PR 1b; `f.resParam`,
  the temp entry parameter, `f.resBytes`, the size of a result returned in
  memory, Quake Q5 PR C2, and `f.va`, the variadic record);
* `pre`, `refs` (`∀ g k, Refs (P.unit g) k → Refs g k`) and `imports`
  (`∀ g k, Foreign g k → Foreign (P.unit g) k`). `Refs g` is the set of
  `RefKey`s of its blocks: `call (some f) sig` and `call none sig` for
  direct and indirect calls, `sym r` for each symbol named, `slot fn s`
  for each slot named (in an expression, an `alloc`, a `free`, a
  `dynAlloc`'s slot, or a return's `first`, milestone 9) with the
  function naming it. `Foreign g` is the pairs `(r, call)` and
  `(r, addr)` of symbols `r` that `g` does not define (no function and
  no object definition with that reference, linkage included; an object
  declaration is not a definition) with a direct call (`call` key) or a
  named address (`sym` key) in `Refs g`, or with the pair among the
  unit's import witnesses (`(r, call)` or `(r, addr)` in `g.imports`,
  which `Cfg.prune` records for the references only removed blocks made,
  milestone 9's PR 1c; docs/design/VLA.md section 4.3): on the supported PLT path, a
  direct call's relocation is what gives a shared-library function its
  PLT entry, which an address use need not (a direct call beside a
  foreign GOT use of the same function, which gives `.plt.got`, is the
  linker restriction of LINKING.md, not this path).
  `foreignCallB` decides the `call` kind, both sources included
  (`foreignCallB_iff`). A witness of the plan (`Opt.Witness`) names the
  key it witnesses and its site;
* `keepsSsa : ∀ g, Pre g → Cfg.SsaInt g → Cfg.SsaInt (P.unit g)`, since
  M2 (it replaced `noSsa : P.needsSsa = false`): every pass keeps SSA of
  the non-floating temporaries, including one that does not set
  `needsSsa`;
* `correct`, for every link's units `gs` with `Pre` of each, `Start gs m₀`
  and `Some gs gs'` (an inductive with `keep` and `apply` for each unit;
  `apply` takes `P.needsSsa = true → Cfg.SsaInt g` of the unit, since M2),
  with the conclusion
  `Opt.Refines (ModelOnly gs) (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])`
  (`ModelOnly gs`, the classification below, since PR 1b-ii-b).

`Opt.Pre` has `ok`, `nodup` and `prog` (`ProgCommon`: `ProgOk`'s slot
sizes, calls and returns, per unit), and, since PR 1b-ii-a, `slots`, the
slot discipline (section 2.2). `Opt.Start` states its
facts of the units' headers (`unitHead`: each function's blocks
dropped and its entry label set to 0), so that every pass's input has them (`Start.of_some`):
`sym` (each symbol's block has an entry in the block table, below
`m₀.next`; an entry, not a live block), `noOther`,
`funs` (`Bridge.FunKindOK` for every function block), and, since
M3-c-2, `noFuture` (no startup object's byte in range points to a block
not yet allocated) and `funSmall` (a function block has size at most
1).

`Opt.Refines MO T t S s` (`Proof/Opt/Refines.lean`) is: every behaviour
`bt` of `T` from `t` has a behaviour `bs` of `S` from `s` with `bt = bs`,
or a fault of `bt` after a prefix of `bs`'s trace, as in
`Sem.Beh.Improves`, or an escape at a trace `tr` that `bt` extends where
`bs` is `envBad tr`, or `ub tr` with `GenuineUbAfter S MO s tr`: an
execution of `S` from `s` with trace `tr` whose last step enters an
undefined-behaviour state from a state `MO` does not mark. Where
undefined-behaviour states are terminal, as `Cfg.lts`'s are, that last
step is the execution's first entry into one, so the first failure is
the one judged; in a system that steps on from one into another, the
later step could serve as the witness instead. The premise
is `NoModelOnly S MO s`: `s` is not an undefined-behaviour state, and no
step into one from a state reachable from `s` is taken from a state `MO`
marks. `Opt.Refines.refines` gives `Sem.Refines`, `Opt.Refines.refl`
holds, and `Opt.Refines.trans` composes two links under the premise on
the last source only. `Opt.run_refines` (and `runOn_refines`, for any
list of passes meeting the contract) takes `Pre` and, since M2,
`Cfg.SsaInt` of every input unit and `Start` of the input units, and concludes, for units each at its own
level, `Pre` of every output unit, `Sem.Refines` unconditionally,
and `Opt.Refines (ModelOnly gs)` under `NoModelOnly` of the input, for
`gs` the input units. The main
theorems take neither the premise nor `Opt.Refines`: since PR 1b-ii-a,
`Main/Compose.lean` consumes the `Sem.Refines` conjunct (below).

*The classification (PR 1b-ii-b, 2026-12-19;
`Proof/Opt/ModelOnly.lean`).* `ModelOnly gs` is the complement of an
exact, positive list of genuine failures of `Cfg.lts gs E` (`Genuine`):
a running state with an operand in one of the listed undefined cases
of an integer operator among the operands a successful step of its
next instruction or terminator needs (`instrOps`; a jump's arguments, a
returned value, and for a branch its condition, or the taken edge's
arguments once the condition has a truth value), whatever else fails
in the step (the step enters undefined behaviour either way,
`genuine_step`); the instructions counted are the `.op` ones and the
dynamic allocations, whose size is their operand (`dynAlloc s (1 / 0)`,
`alloca x (1 / 0)`; milestone 9, PR 1d), each stated by its reason (`BinUB`, `ExprUB`), so a change to the C
semantics' operators' undefined cases does not change the reasons (a
change to operand evaluation or reachability can still change which
states are genuine, a newly defined inner operand exposing an outer
listed case, and re-proves as a semantics fix), on determinate integer
operands within their types' ranges (for operators lowered from C, C's
computation type after the promotions): signed
overflow of `+`, `-`, `*`, unary `-` and of `INT_MIN / -1` (C17 6.5p5),
`/` or `%` by zero (6.5.5p5), and a shift count out of range (6.5.7p3),
each undefined in C99, C11 and C17 alike, so judged without the
edition. Every other step into undefined behaviour is model-only
(environment violations are not undefined behaviour, and never
falsify the premise), deliberately: signed
`INT_MIN % -1` (no clause in C99's 6.5.5p6), `ftoi` out of range
(undefined in the shipped profile, docs/PROFILE.md, and left out only as
a conservative choice of the list), every failure an indeterminate
operand causes (an independent listed failure beside one, `x + (1 / 0)`,
stays genuine)
(`c17-147`, the C99-only `c17-127`, and `c17-146`'s indeterminate member
read; since C2a of #267's indeterminate-read fix, `c17-143` and
`c17-144` no longer make the resolved character value of a dead
pointer's fragment indeterminate, though an invalid `_Bool` byte can
fail at the load, 6.2.6.1p5), restriction 2's passing or returning of an
indeterminate value or a dangling pointer, every memory, pointer and
call failure for another reason, and placement failures (`allocUB`,
`callInUB`). `genuine_step` checks the list is sound against
`Cfg.lts`: from a genuine state every step enters undefined behaviour. The list is the only place
a pass may assume the absence of undefined behaviour (an escape through
any other failure of the source is not permitted). A C99 unit reaching
`c17-127`'s failure reaches a model-only failure, so falsifies
`NoModelOnly`, the premise of `Opt.run_refines`' `Opt.Refines` conjunct
(each pass's `correct` and the schedule's unconditional `Sem.Refines`
conjunct still hold of it), until #267's widening defines that
transition or an exclusion takes those executions out of the covered
domain; the classification is unchanged either way. Widening the list is a change of that module, each
entry with its C17 (and C99) citation and a test that the case is
undefined there (`ModelOnlyTests.lean`, which also shows the same
operators on an indeterminate operand are not genuine); widening it
only weakens what `correct` must show, so each entry needs that
justification. A semantics fix that changes a listed transition (an
operator's undefined cases) re-proves the passes that depend on it, on
its failure, on reachability derived from it, or on its results; #267's
indeterminate-read fix changes no listed transition, and re-proves the
passes that depend on loads' results. A target behaviour `ub tr`
matched by the source's own `ub tr`, an exact match, is no escape and is
always allowed (an identity pass's case).

The x86-64 obligation is `Opt.X64Keeps P` over `P.unit`
(`Proof/Opt/X64.lean`; `P.x64` is section 2.3's, with the first
validated pass), with `middleAt_x64` carrying `checkLinearised`'s checks,
in their strict form (`ShapeExtraI`, which gives `ShapeExtra`, and
`progExtra`), from `middle lc` to `middleAt o lc`.

*As implemented (PR 1b-ii-a, 2026-12-19).* The chain of Theorem 2
(`Main.Chain.refines'`) is stated over the units after the passes,
`middles os lcs` (unit `u` at `middleAt (optsAt os u)`,
`Proof/Opt/Post.lean`), with the link `Opt.run_refines` between the
bridge and SSA construction, and no proof of it reads the schedule. The
headers the passes keep (F7) carry the rest: `middleAt o lc` is
`middle lc` with each function replaced by `postFunc o lc f` of the same
name, signature, slots, object tables and parameters (`middleAt_unit`,
`postFunc_name`, …; `heads_middles`). From the headers follow the
symbols and their C-side sizes (`Bridge.symsOf`) and the C side of the
startup memory's blocks; `FuncSymsUnique` is proved before the passes,
from `C.Linked.WF` and the lowering (`Proof.Lower.funcSymsUnique`), and
the headers carry it to the units after them (`funcSymsUnique_middles`). The rest is read from
the units after the passes as compiled: the interface's compatibility
(`IfaceMx`, `ifaceMx`, for the source interface `Open.Iface` of the C
units and their tags; its call-declaration
check, for one, is of the post-pass bodies, from their successful
emission), the layout and the data image (from the emitted, placed and
loaded objects of the post-pass units, whose frames and placement a body
edit can change). Header equality does not transport those. `Pre` of each pass input is `pre_middle`
(from `Lc.Ok`, with positive slot sizes read from `progExtra` after the
passes through the headers), `Cfg.SsaInt` of each is `ssaInt_passInputs`
(`ssaInt_middle`, from `Lc.Ok`, since M2), `Opt.Start` is `Main.start_of_initRel`
(from the bridge's `InitRel`, `C.InitMem.noOther`, and
`noFuture_of_initMem` and `funSmall_of_initMem` of `C.InitMem`,
`Proof/Opt/StartMem.lean`), and the bridge's
`FreshAllocs'` is `freshAllocs_of_slotDisc` of `Pre.slots`. The
composition's files (`Main/Compose.lean`, `Main/Start*.lean`,
`Main/DataImage.lean`, `Main/PinConsistent.lean`, `Main/Theorems.lean`)
and the header files they read (`Proof/Opt/Post.lean`,
`Proof/Iface/Lower.lean`, `Proof/Iface/Select.lean`, `Proof/Iface/Mx.lean`) set
`attribute [local irreducible] Compile.Opt.schedule`, a check of
ordinary definitional unfolding: no proof there can close a goal by
unfolding the schedule to its concrete pass list implicitly (`rfl`, `simp`,
`congr`). It does not stop an explicit `unfold Compile.Opt.schedule`;
review catches that, and no proof of the chain or of totality has one.
Totality (Theorem 1: `Main.total_of_passes`, `Main/Total.lean`,
`Main/Links.lean`) is generic in the schedule since PR 1b-ii-c (section
2.4), and its files (`Main/Total.lean`, `Main/Links.lean`,
`Proof/Emit/TotalUnit.lean`) set the attribute too.

**Mixed levels.** The statements take an `Opts` for each unit
(`RefinesAt`'s `units : List (Opts × Ast.Program)`), so in one link some
units may be compiled at `-O0` and others at `-O1` or `-Os`. `correct`
is therefore stated for **any** choice of the units to transform
(`Some`), not for all of them. A pass's simulation is per activation, and
an activation of an untransformed unit is related to itself, so this is
no harder than the uniform case. `Opt.run o` runs, in one global order,
the passes of `o.optLevel` (`[]` at `O0`, `Opt.passesAt_schedule_O0`). A
unit at a level that skips a pass is one that `Some` leaves as it is.
`Opt.run_refines` *(proved, PR 1b-i)* composes the links over the global
order, for the units' own levels, and so covers every mixture: its
unconditional `Sem.Refines` conjunct, which `Main/Compose.lean` consumes
(since PR 1b-ii-a), by `Sem.Refines`' transitivity, and its stronger `Opt.Refines` conjunct,
under `NoModelOnly`, by `Opt.Refines.trans`. A later PR adds
a pass that keeps the header and startup contracts by adding it to the
order and to the levels' lists, with no change to `Main/Compose.lean`
(M9: F7).

**Startup facts.** `Opt.Start gs m₀` collects the facts about the
startup memory that `Main/Compose.lean` derives (`start_of_initRel`,
from the bridge's initial relation and `C.InitMem`) when it links the
chain over `Opt.run_refines` (PR 1b-ii-a): each symbol's block is the one symbol resolution gives; a
function block's kind names its unit and function (`some u`), or no
unit for a foreign function (`none`); every symbol's block is below
`m₀.next`, and no block exists at or above it (`C.InitMem.noOther`), so
no `alloc` reuses a symbol's block; no startup object's byte in range
points to a block not yet allocated (`noFuture`,
`noFuture_of_initMem`); and a function block has size at most 1
(`funSmall`, `funSmall_of_initMem`). The last two are slot promotion's
(M3-c-2).
Inlining (M9) uses it, since `Cfg.CallStep.internal` finds the callee
through its function block. A pass needing a further startup fact (the
initial bytes of a `static const` object, say) adds it to `Opt.Start` in
its own PR and proves it from `C.InitMem` in `Main/Compose.lean`; the
main theorem's premises are unchanged.

**Emission's facts.** Totality needs more than `Pre`: emission checks
each direct external-linkage call of a function the unit does not define
(a direct call to a function with internal linkage is
`Emit.callResolved`'s) against its
declaration's widths and classes (`Emit.callDeclared`, by `Mx.styKey`,
`argKey` and `retKey`), and every call's arguments per class
(`Emit.callArgsOk`): at most `Emit.maxArgs`, 22, INTEGER ones, six in
registers and sixteen in the outgoing stack area, and at most
`Emit.maxSse`, eight, SSE ones, all in registers, every SSE argument and
result 32 or 64 bits (`sseWidthOk`; type agreement is `Instr.sigOk`'s), and the names (`NamesOk`), on the bodies. `Opt.Refs g`
is the set of references a unit's blocks make, in instructions and
terminators (return values, branch conditions, edge arguments): every call, direct or
indirect, with its ABI signature, each symbol named, and each slot named
together with the function naming it.
Selection takes the call's result width from the signature
(`sig.ret`), not from the destination, so a pass may drop a dead
result destination. Inclusion constrains reference keys, not call
sites: the keys are `(direct callee, ABI signature)` and `(indirect, ABI
signature)`, and a pass cannot introduce a key its input did not have; a second call with an existing key is the refinement's to
justify. A pass's output refers to
nothing its input did not (`refs`), so every reference-dependent fact
that emission's totality takes of the selected unit carries over through
lemmas about `Refs` *(proved, PR 1b-ii-c)*. Return widths are not a
reference fact: they come from `Opt.ProgCommon`'s return typing. One emission fact is not about
references: every emitted directive of the model must be placeable
(`X64.unitChecks`' `dirPlaceable`; for an instruction, a positive
encoded size), which PR 1 lists as its own obligation and derives
for the passes' output, through selection, allocation, destruction and
emission, from `Placeable.emitUnit_placeable'`, which holds for every
emitted unit; a later PR that adds an emitted form re-proves it for
that form.
*As implemented (PR 1b-ii-c, 2026-12-20):* `Opt.run_refs`
(`Proof/Opt/Schedule.lean`, from each pass's `refs` through
`foldl_refs` and `runOn_refs`, `Proof/Opt/Pass.lean`) and `Opt.refs_middleAt` (`Proof/Opt/Post.lean` then; since M3-c-3b `Proof/Opt/Schedule.lean`) carry the
references through the passes of a level: every reference of the output
is one of the input's (a pass may drop references, not add them). Emission's facts on the bodies
are `Proof.Emit.BlockGood` (`Proof/Emit/TotalSource.lean`), and
`blocksGood_of_refs` derives them for any unit from a fact of each of
its references, `KeyGood` (a symbol named is the unit's by its linkage,
used by its definitions, or a string literal's object; a call is direct,
of a function `d` the unit declares, through a prototyped function type
`fty` compatible with `d`'s, at the signature of `Slice.callType fty
args`, `fty`'s extended by the trailing arguments' types for a variadic
`fty`, with `Typed.callArity`; a slot, nothing), and `ProgCommon`'s call
and return typing (`Opt.run_pre`). Through selection, `select_good`
gives, for any unit whose blocks are `BlockGood`, instructions that are
`MGood` (their symbols the source's, a call an `MCall`), terminators
naming the source's symbols, and returns of the function's result
width (`retWidthOk`). `Proof/Emit/TotalUnit.lean` combines these with
the facts the passes keep in the headers (the functions' names and
signatures, the unit's objects and declarations, `select_middleAt`) and
the source's `Bounds`, `Names` and the unit tag, to conclude
`callResolved`, `callDeclared`, `callArgsOk` (its per-class counts,
within `maxArgs` INTEGER arguments, and SSE widths) and `NamesOk'`
(`namesOk'_of`, `unitChecks_of_lower`).
The middle end's output has `KeyGood` of every reference
(`refs_middle`), so the units after the passes have `BlockGood`
(`Proof.Emit.post_good`). A call's destination is no reference, and
`BlockGood` asks nothing of it beyond `ProgCommon`'s typing, so a pass
may drop a dead result's destination. `unitChecks_of_lower` takes
placeability as a premise, which `Main.total_intake` supplies from
`Placeable.emitUnit_placeable'` of the emitted unit.
The one planned exception is inlining (M9), which adds its callee's
slots to the caller. Its PR changes this contract: the slot part of
`refs` follows the pass's proved slot remapping, still keyed by
function, and the unit-wide
obligations on symbols and calls stay as stated.

**Imports are kept.** The reverse inclusion matters too, for foreign
symbols. The contract's guarantee (`Pass.Correct.imports`) is over the
union `Opt.Foreign g`: each pair the input's blocks refer to or the
unit's import witnesses record survives in one of the two (an output
that keeps a recorded witness meets it for that pair even if it drops
the pair's block references). Keeping a block reference is the witness
plan's stronger check, below: it requires each designated reference
whether or not the field also records the pair. The linked-image check requires each foreign function that
`CUnit.foreignOf` selects, and GNU `ld` makes no PLT entry for a
symbol no object of the link uses, so a pass that deleted the link's last
call to a shared-library function (SCCP removing `if (0) putchar(65)`) could
turn an accepted link into a `foreignMissing` failure. So every pass
keeps at least one reference to every foreign symbol its input refers to
(`imports`, over `Opt.Foreign g`: every pair of a symbol the input IR's
instructions and terminators reference that the unit does not define and
the kind of that reference, such as a direct call, which a PLT link
needs; decided per unit), one witness per pair. (A reference linearisation already discarded, after a
`return`, is outside it.) Since milestone 9's prune (docs/design/VLA.md
section 4.3), `Opt.Foreign g` also counts the unit's import witnesses
(`Cfg.Unit.imports`), which a prune records for the pairs only removed
blocks referred to. The field keeps them: every pass carries it
unchanged (`Pass.unit_imports`). The plan's domain is the blocks'
references alone (`Opt.ForeignRef g`, a predicate that does not read the
field): a recorded pair with no remaining reference has no site and is
not in the plan, and a recorded pair that some block still refers to is
in `ForeignRef g` and gets its first site in the plan as usual. It is checked on the whole candidate output, not removal by
removal (two deletions that are each harmless can together erase the
last use), and since `run` decides function by function, the decisions
must compose: `prep g` computes once from the input unit `g` a witness
plan, one designated reference for each pair of `Opt.ForeignRef g`, which
every function's `run` receives, and a candidate for `f`
is accepted only if it keeps every designated reference in `f`. The
accepted functions then compose into a unit that keeps every foreign
symbol. If the checked-link contract later accepts a source-used import
whose emitted references were all removed, this obligation is relaxed
with it. *As implemented (PR 1b-ii-b, 2026-12-19;
`Compile/Opt/Plan.lean`, `Proof/Opt/Plan.lean`):* `Opt.planOf g` keeps the
first site, in the order of the functions, blocks and positions, of each
pair of `Opt.ForeignRef g`; a site is a block's label and a position in its
body (its length for the terminator), and a witness holds in a function
when the function has a reference of the witness's key at its site
(`Witness.holds`, membership in `funcWitnesses`). `UnitCtx.ofUnit g` is
the context with the plan as a hash set, `keepsPlan plan f f'` the check
(`keepsPlan_holds` its soundness), `plan_complete` the plan's
completeness (over `ForeignRef`), and `imports_of_keeps` the `imports`
field of a pass that keeps the headers and commits only bodies that keep
the plan: `importsRef_of_keeps` for the references' pairs, and
`Pass.unit_imports` for the import witnesses. Both are
linear in the unit's or the two functions' size, up to the hash sets'
expected constant time: `planOf` enumerates the unit's sites once, and
`keepsPlan` those of `f` once and, only when `f` holds a designated
witness, those of `f'` once.

**Back-end facts are separate.** `ShapeExtra` (checked by
`checkLinearised`) is the x86-64 selection's own premise, so it is not in
`Opt.Pre`, and `correct` does not assume it: the refinement on `Cfg.lts`
is target-independent. Each back end adds its own preservation
obligation for its pass list, for x86-64 `Opt.X64Keeps P : ∀ g,
ShapeExtraI g → progExtra g → ShapeExtraI (P.unit g) ∧ progExtra (P.unit g)`
as implemented (`Proof/Opt/X64.lean`), over the application `P.unit g`
that the pipeline and `Pass.Some` use. The proposed interface of the
first validated pass, an x86-64 application `P.x64 g` that the pipeline,
totality and the `Some` witness all use (section 2.3), would replace
`P.unit` there. `progExtra` also checks
that every slot's alignment divides 16, which is the x86-64 frame
layout's restriction, so `Opt.Pre` takes only its target-independent
part, `Opt.ProgCommon` (positive slot sizes, calls agreeing with their
signatures, and a returned value, when a terminator supplies one, of the
result type, which `Bridge.ProgOk` needs),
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
| `ProgOk gs₁` | `Pre.ok`, the pipeline's `progExtra` check of `gs₁`, and `Bridge.StaticProg gs₁` (no dynamic form of milestone 9, interim), from its `ShapeExtra` check (`Main.staticProg_of_shapeExtra`; `Main.progOk_of_pipeline`) |
| `FuncSymsUnique gs₁` | `Main.funcSymsUnique_at`: before the passes, from the resolved source's `C.Linked.WF` and the lowering (`funcSyms_lower`, `defSyms_srcAt`, `defSyms_nodup`); the headers (F7) carry it to `gs₁` (`funcSymsUnique_middles`) |
| `InitRel`, `ImageAreaOK`, the layout's well-formedness | derived, as today, for the objects actually emitted at each unit's level (their frames, placement and footprint); the headers carry the `Cfg` facts these derivations use |
| `FreshAllocs' gs₁ E m₀` | `Pre.slots` of every unit of the link (section 2.2) |

Selection's per-unit premises, `Cfg.Ok` and `ShapeExtra`, are `Pre.ok` and, in
the refinement chain, the pipeline's `ShapeExtra` check of the output
(`Main.shapeExtra_of_pipeline`); totality needs `Opt.X64Keeps` for it
(section 2.4). **Selection per unit.** `Select.correct_with` selected
every unit of the link with one list of optional rules (before PR 1a;
`Select.correct_units` now takes one rule list per unit). With mixed
levels, an `-O0` unit is selected with none and an `-O1` unit with its
level's rules, and B3 changes terminator lowering by level. PR 1
therefore generalises it to a rule list chosen per unit (B3 adds the
terminator mode), with `correct_with`'s three premises:

```lean
theorem Select.correct_per (us : List (Opts × Cfg.Unit)) {FL f₀}
    (hgs : ∀ p ∈ us, Cfg.Ok p.2 ∧ ShapeExtra p.2)
    (hwf : FL.WF (us.map (·.2)))
    (hmap : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    Refines (Mx.lts (us.map fun (o, g) => selectFor o g) FL (.windows FL)) (Mx.init FL f₀)
      (Cfg.flatLTS (us.map (·.2)) FL) (Cfg.flatInit FL f₀)
```

*(proved in PR 1a: `Select.correct_per`; the composition uses its
form over a rule list (from PR 2b-i, a rule list and a
compare-and-branch mode) per unit index, `Select.correct_units`)*, where
`selectFor o` is the selector the pipeline runs for options `o`:
`selectWith (rulesFor o)` since PR 1a, and from B3 (PR 2b-i) on also the
unit's terminator mode, `selectWith (rulesFor o) (cmpBrFor o)`. `correct_per` takes the units paired
with their options, so no unit can be dropped by a length mismatch. The
composition in `Main/Compose.lean` uses the indexed `correct_units` and
builds emission's inputs with `zip`, which by itself would truncate
lists of different lengths; its length guarantee is the pipeline's
invariant instead: a successful lowering keeps the number of units, and
`Pipeline` carries that equality of lengths. The mixed-level tests use
the same pairing. The simulation
is per activation and each rule carries its own proofs, so this is the
same proof with the unit's list looked up where it is used. The same
holds after selection: the unit-to-options pairing is kept through
every level-dependent stage (B6's allocation, B7), and each such
stage's refinement is proved for the actual per-unit choices, in its
PR. `Main/Theorems.lean` proves the statements of
`Compile.compileObj` that `scripts/main-proved.txt` lists, as before. The `Compiler` abbreviation keeps its spelling. The
driver audit is not unaffected, though: `scripts/CheckStatementType.lean`
also checks the pinned `compileProgram_eq` and `emitText_eq` equations in
`scripts/main-compiler.txt` (docs/TRUST.md), which forward the unit tag
and profile into `Compile.Opts`. PR 1 extends both equations, and the
pinned text, to forward the level they receive into `Compile.Opts`. The
equations do not show that the driver passes the level the command line
chose: that choice, in `compileToAsm`, is trusted driver behaviour like
the tag's, and docs/TRUST.md says so. So is the association of each
unit's outcome report with the assembly written for that unit: the
equations tie the counts to the returned `X64.Obj`, not to the driver's
report output, and docs/TRUST.md lists it next to writing the assembly.
PR 1's docs/TRUST.md update also says which parts of recording and
replaying the level are proved (the equations, for compiler calls after
the level is selected) and which the driver is trusted for (the level the record
writer stores, the replay reader reads, and the explicit-source checker
associates with each source), and the agreement of the AST record's
identity and of the unit-note check with the level passed to
`Compile.Opts`, which docs/LVCC-COMPILE.md's identity specification
states. The record checker is trusted to recompile at the identity's
level and to check that level against the note, since a consumer's
premise names the identity's `Compile.Opts`. The AST-record
check keeps the asm library's printer and host-assembler assumptions, and the record writer's
association of the unit note with the assembler's output, for the
object's bytes; the
direct comparison of the checked units' linked code and data with the verified compilation is
`--check-image`'s, for which record contents stay untrusted
(docs/TRUST.md).
PR 1 adds a driver test that distinguishes the levels (section 3.3).

**Separate links replay the level.** The driver checks a separate link, when the link is checked,
by recompiling each recorded input from its unit record at its stored
level (a unit compiled in the same invocation uses that invocation's) (`CUnit.compileRecorded`,
docs/DRIVER.md, *Checking separate links*) and publishes the image only
if it matches. Once `-O1` changes the code, a unit replayed at another
level can fail to match. So PR 1 adds the level to the unit record and
bumps its format word (to `vcc-unit-5`: main's `vcc-unit-4`, #469, has the
visibility field and no level, and this branch's earlier `vcc-unit-4` the
level and no visibility), so that in a
checked separate link an older
record, which lacks one of them, is refused by name with the existing
rebuild diagnostic, and not replayed at a guessed level. PR 1 replays
each unit at its recorded level, and tests a checked separate link of
an `-O0` object with an `-O1` object (section 3.3). The AST record's
proof identity (`Driver/AstRecord.lean`, #298; #293 consumes it) names the theorem's
`Compile.Opts`, so PR 1 bumps the `vcc-ast-record` version, adds the
effective level to the identity, recompiles at
that level when checking a record, and checks it against the object's
unit note. The explicit-source image
check (`lean-cc --check-image=IMAGE --c-unit=FILE.c`, `Driver/CheckImage.lean`)
recompiles through its own option parser, which rejected `-O1` before
PR 1a, so PR 1 makes it accept every level the driver accepts, **per
source unit** (it parsed one option set and reused it for every
`--c-unit`), so
that a recordless image assembled from `-O0` and `-O1` outputs can be
checked. PR 1 fixes the syntax, and tests a two-source image whose
units were compiled at different levels. (Done in PR 1a, 2026-12-17: a level before a `--c-unit` applies to it and the ones after, up to the next, `--check-image=IMAGE [-O<level>] --c-unit=FILE.c ...`.)
The statement-deps goldens move with `Opts`, as they move with every
trusted change, and PR 1 links `Opts.optLevel` and `OptLevel` from the
semantic documentation next to its `Opts.profile` reference
(docs/C-SEMANTICS.md), so a mixed-level link's audit reaches them.

### 2.2 `FreshAllocs'` from a slot discipline

`Bridge.FreshAllocs'` says that in every state the linked program can
reach, an `alloc` names distinct slots and finds the current binding of
none of them live (in the activation's live list). SSA construction
proves it by `Proof.Ssa.reach`: every reachable output state is related
to a reachable input state, because each output step either matches an input step or stutters
(a synthetic entry jump), so a related reachable input state is kept. That argument can fail for a pass that
removes undefined behaviour, such as dropping a dead integer
`x := 1 / 0`, or evaluating a substituted
expression later than the source did: it fails when an output state
continues to a state for which the argument supplies no related
reachable input state, as when the output runs past the point where
the input went wrong. `BSim` is still sound
there when the input's failure is genuine (its escape, `Opt.BadAfter`:
a listed failure of the input, or an environment violation, at a prefix
of the output's trace; `x := a / 0` with `a` indeterminate is not
listed), but the escape supplies no related reachable input state from
which to derive freshness.

So the framework replaces the reachability route by a static one, proved
once *(proved, PR 1b-ii-a)*. A **slot discipline** for a function is an
annotation of each label with a set of slot identifiers that includes
every slot whose current binding is live there (an over-approximation). The
identifiers need not be declared slots: `Cfg.Ok` checks that the
parameter slots and the operands of `alloc` and `free` are declared, and
neither it nor the discipline checks a slot an expression names
(`Expr.slot`); for x86-64 that is `ShapeExtra`'s slot references
(`ShapeExtra.slotRefs`), so a pass proof that needs it of `Pre`'s units
must establish it separately. It is checked
to be:

* **seeded by the parameters**: the entry's set includes every parameter
  slot, which `BindParams` makes live before the first block runs;
* **consistent on every edge**: the set at the end of a block, after its
  `alloc`s and `free`s, is included in each successor's set;
* **respected by `alloc`**: `alloc ss` has `ss` without duplicates and
  disjoint from the set at that point, and adds `ss`; `free ss` removes
  `ss`, which need not be in the set;
* **of the static slots** (milestone 9, PR 1d): a `dynAlloc` or an
  `alloca` leaves the set unchanged. The freshness of a dynamic slot's
  instance comes from `Cfg.DynOk` (`Proof.Opt.freshDynAllocs`), and an
  `alloca`'s block is no slot's (`Proof.Opt.freshAllocas`;
  docs/design/VLA.md section 6).

`Opt.SlotDisc g` holds when every function of `g` has one.
`Opt.SlotDisc.check` validates an inferred annotation, and a successful
check implies `SlotDisc` (its soundness proof); it does not decide it. The theorem is
`(∀ g ∈ gs, Cfg.Ok g) → (∀ g ∈ gs, Opt.SlotDisc g) → Bridge.FreshAllocs' gs E m₀`, for every
environment, by induction on the linked program's own executions with no
reference to any source program. `FreshAllocs'` ranges over every
activation of every unit, so the premise is about **every** unit of the
link, transformed or not. That is why `SlotDisc` is a field of `Pre`,
and why PR 1 proves `Opt.SlotDisc (ssa (linearise lc))` for every
lowered unit with `Lc.Ok`, and the passes' output by preservation:
`Lc`'s scopes nest, so linearisation's output has a discipline, and SSA
construction keeps every `alloc` and `free`. A pass that keeps the
`alloc` and `free` instructions exactly (none moved or added), adds no
path and keeps the entry
(seeded by the same parameter slots, which are not the entry block's
SSA parameters) keeps it; edge consistency covers
unreachable predecessors too. A pass whose
candidate output fails the check falls back (F6). With this route in
place the SSA construction's reachability lemma is no longer needed for
`FreshAllocs'`; it stays, since nothing else changes.

*As implemented (PR 1b-ii-a, 2026-12-19).* `Compile/Opt/Slots.lean`
checks an annotation `A : Label → List SlotId` (`funcOk`, `tailOk`)
by the inclusions above: the entry's set includes every parameter slot, and the set at the end of a block is
included in each successor's set (unreachable predecessors too). An
`alloc ss` names `ss` without duplicates, none in the set at that point,
and adds them; `free ss` removes `ss` from the set, with no requirement
that they are in it (a `free` of a slot whose current binding is not live only
shrinks the over-approximation). A `dynAlloc` or an `alloca` leaves the
set unchanged. The checked annotation
over-approximates the slots whose current binding is live, so inclusion suffices
for freshness. `FuncDisc f` is the existence of such an annotation and
`SlotDisc g` (`Opt.SlotDisc`) that every function of `g` has one.
`SlotDisc.check` validates, with `funcOk`, the annotation `infer`
computes (a worklist propagation from the entry seeded with the
parameters, then from each block left unannotated, seeded with the empty
set, first those no edge reaches; each label takes the first set that
reaches it; it terminates by a measure, no fuel), and
`SlotDisc.check_sound` gives `SlotDisc` from a successful check. It does
not decide `SlotDisc`: a join first reached with a smaller set than a
later predecessor brings fails the check though a larger set may be a
discipline (`SlotsTests.joinFn`). The inference is not proved complete.
The check returns a Boolean that nothing in the framework calls: a pass
that relies on it for `Pre.slots` of its candidate must return
`fallback` when it fails (F6). `SlotDisc.check` binds the inferred map
once per function: the inference is a worklist that annotates each label
once, then `funcOk` validates the annotation in one pass (section 5's
rule is of that validator), so the whole check is linear in the
function up to the set operations. `Proof/Opt/Slots.lean` proves
`freshAllocs_of_slotDisc : (∀ g ∈ gs, Cfg.Ok g) → (∀ g ∈ gs, SlotDisc g) → Bridge.FreshAllocs' gs E m₀`
by an invariant of every reachable state (each activation's live static
slots are within the set at its point: the annotation at the block's
entry, transferred through the instructions run so far, `Disc`);
`Proof/Opt/SlotsDyn.lean` proves the dynamic allocations' freshness
(`freshDynAllocs`, with `Cfg.DynOk`, and `freshAllocas`);
`Proof/Opt/SlotsLinearise.lean` proves `linearise_slotDisc` of every
`Lc.Ok` unit and `Proof/Opt/SlotsSsa.lean` `ssa_slotDisc`, so
`pre_middle` (`Proof/Opt/Middle.lean`) gives `Pre.slots` of the middle
end's output. Tests: `Compile/Opt/SlotsTests.lean`.

### 2.3 Proved passes and validated passes

**Proved.** The transformation is a function, and its refinement is
proved for every input satisfying the framework's premises (`Pre`, and
`SsaInt` and `Opt.Start` where the pass uses them, section 2.1), as SSA
construction is. This
fits passes whose analysis is already proved, such as liveness
(`Cfg.liveIn`, a post-fixpoint, SSA.md 7), or that need no analysis.

**Validated.** The pass computes its result and a certificate with
unverified code (an analysis to a fixpoint, a value-numbering table),
and a proved checker decides whether the certificate justifies the
result:

```lean
def run (u : Opt.UnitCtx) (f : Cfg.Func) : Opt.Result f :=
  match transform u f with
  | none         => .noChange
  | some (f', c) =>
    if check f f' c ∧ keeps u f f' then
      if h : f' = f then .noChange else .changed f' h
    else .fallback
```

`keeps` is every target-independent check the pass's other fields need
of the candidate (the slot discipline, `Opt.Pre`, the witness plan of
the kept imports), so the committed candidate is the checked one and
the outcome counts describe it. No back end's restriction is in it: a
pass meets `Opt.X64Keeps` by proof, and if a pass ever needs a check for
it, the x86-64 pipeline's application of the pass makes that check on
the whole transformed unit and keeps the input unit on failure, counting
its changed functions as fallbacks. That application is again one of
`Some`'s choices, so `correct` covers it unchanged, and another back end
is not affected. `P.x64 g` is that application, the committed unit with
its outcomes: for a pass that proves
the obligation of `P.unit g` itself (`X64Keeps`'s statement over
`P.unit g`) its unit is `P.unit g`, with no runtime check, and `X64Keeps`
follows; for a pass
that needs one its unit is `P.unit g` if that keeps `ShapeExtraI` (the
strict form `X64Keeps` carries; a check of `ShapeExtra` alone would not
establish it, since a discarded bitwise read-modify-write passes
`ShapeExtra` but not `ShapeExtraI`) and `progExtra`, and `g` (with its changed functions counted as fallbacks)
otherwise. `checkLinearised` still runs once after
the last pass (F1). A residual shape check, where a
certificate's type leaves one (F6), comes first and yields the
internal-error result, so a malformed certificate is never hidden as
`noChange` or `fallback`.

`check_sound : check f f' c = true → Opt.LocalSim f f' c` *(to prove,
per pass)*, and one generic theorem gives `Opt.BSim`, and so
`Opt.Refines`, from `LocalSim`, over mixed units (section 2.1). The first validated pass's PR (M5) states `LocalSim`
and that lifting theorem exactly (section 3.3): what each `LocalSim`
supplies (a backward step with a stuttering index, matching outcomes,
progress) and what the lifting derives from the link's invariants
(functions transformed together, suspended frames, callbacks,
environment violations). Each checker chooses its own certificate and
relation within that shape. `LocalSim` includes the
entry: the certified facts at each activation's
entry must hold of its real entry state (`Cfg.Act.start`: every
temporary indeterminate but the temp entry parameter, which holds the
first argument, and the slot parameters as bound), so that a fact preserved
around a loop is also established before the loop. A
dataflow certificate is the analysis's fact at the start of each block.
The checker verifies, in **one pass over the blocks**, that these facts
are a post-fixpoint of the transfer functions and that each rewritten
instruction is justified by the fact at its point. It never iterates.
The analysis, which iterates, is native unverified code. Once its
certificates are well formed (F6: where a certificate's type leaves a
residual shape check, the unreachability proof of its internal error is
the PR of the first pass that needs one, section 3.3), only its completeness is at stake, and that is observed and measured, not proved (section 6).

**Reporting.** `X64.Obj` gains a compiler-side field with each pass's
counts of the three outcomes (F6), which `Obj.toObject` forgets as it
forgets the frames. The counts therefore come from the audited path
(`compileProgram`, docs/TRUST.md) and the compiler object returned alongside the assembly, and
`--time-report` prints them. No theorem says the counts tally the
outcomes of the runs that produced the bodies: the tally is trusted
test instrumentation, docs/TRUST.md says so, and PR 1 tests it (section
3.3). The passes run inside the pure
`CUnit.emitText` call on the normal emission path, and `lean-cc` gains
no compiler entry point besides the audited `compileProgram` (the
reachability audit checks that compiler code is reached only through it
or an allowed check). Per-pass times come from a separate tool, not
`lean-cc` (`lake exe opt-timer`), which runs the pipeline stage by stage
on a unit, in its own runs, following the compiler's pass schedule for
the selected options: lowering, `checkLowered`, linearisation, the
prune after it (`prune:linearised`), SSA construction, each middle-end
pass, the prune after the passes (`prune:middle`), `checkLinearised`,
selection, each `Mx` pass, allocation with destruction (`prepare`), placement
and emission, each timed, each pass with its checks. Its results are
reported apart from the protocol's `compile_time.<input>.per_pass`,
which keeps `--time-report`'s aggregate stages (docs/BENCHMARKS.md).

**Which to choose.** A validator is cheaper to prove where the analysis
is a fixpoint computation (SCCP, available copies, value numbering, loop
structure). Proving the algorithm itself would mean proving its result's
fixpoint property for each lattice. Checking a post-fixpoint is a local
argument about one block at a time. Termination is not left to the
checker, which runs only after the analysis returns: every iterative
analysis is a total Lean function whose worklist terminates by a
well-founded measure,
with no fuel and no iteration cap (PLAN.md, *Ground rules*, *No fuel and no iteration caps*): the pair of
the facts' total remaining lattice height and the worklist's length,
ordered lexicographically. A pop that raises a fact lowers the first
component (and may push successors); a pop that changes nothing leaves
the first and shortens the second. Only the analysis's soundness is left
to the checker.
A pass whose analysis is already proved (liveness), or that has none, is
proved outright. Each pass's choice is in section 3.

**The relations.** PR 1 provides the first relation, **equal states up
to temporaries** (`Opt.TEq`): equal memories and traces; suspended frames, internal and
pending, related through corresponding continuations and live
temporaries other than the destination of either kind of suspended call (a pending foreign call keeping its callee's name, its arguments, result type
and history), as the SSA proof's frame relation does
(`Proof/Ssa/Rel.lean`), with corresponding continuations related again
once the returned value is installed; activations equal except for temporaries and
code, with the
temporaries agreeing on every temporary live at the current point, as
`Select.RS` already does on flat memory (SSA.md 5.4). A pass that needs
another relation (facts at points, bytes deferred in memory, hoisted
values) introduces it in its PR, once, for the passes after it to
reuse. *As implemented (PR 1b-ii-b, 2026-12-19; `Proof/Opt/TEq.lean`):*
`Opt.TEq K` is generic in the pass's correspondence `K` (`Opt.Corr`: the
output's function for each input function, the corresponding code
points, and the temporaries that must agree at a source point), and
relates suspended frames by requiring their activations related again
for every value installed in the two destinations; its lemmas are the
agreement of `final`, `ub`, `envBad` and `trap` (progress is left to the
simulation proof), the stack checks of the environment's steps, and
reflexivity under the identity correspondence.
`TEq` keeps memory equal. A pending call's return is a step only if its
operations are permitted (`Mem.EnvOps`) and its result converts in the
resulting memory (`OfAbiRet`), so a relation that lets memory differ
must match both. In `Cfg` a contract sees memory only as the
top-level caller's, on an empty stack, at two shared views, the one at
the units' last return, or at startup before the first (`Mem.lastView`), and the current one, with the
history projected by its masks (`Cfg.ContractOK`, `Mem.sharedView`,
`Mem.histView`); the current view is of the memory after the event's
operations for a call in (`.callIn`, on its step and on its violation),
and of the waiting memory for a return, `exit` and `abort`; with a call pending `Cfg` checks
no library contract. The library's clauses (`C.ExtPreOK`,
`C.ContractOK`, at the shared view) are C-level observations, related to
`Cfg` by the chain's other links; inline assembly's precondition
(`Mem.envView`) is the C semantics' alone, since a unit with assembly is
refused at intake (`slice.asm`), and no link covers it until an intake
extension does. A relation that lets unshared memory differ must
keep both of the top-level contract's shared views equal (the one at
the last handoff and the current one) and, separately, match
the callees' and the environment's steps on the differing memories.

**SSA facts.** Passes that rely on single definitions and dominance use
SSA of the non-floating temporaries (`Cfg.SsaInt`), which M2 proves of
the construction's output (`Ssa.construct_ssa` needs `FloatSsa`, which
the pipeline does not establish), together with the facts SSA gives.
The framework's part is the `needsSsa` premise (section 2.1), which
`Some` takes only of the units the pass transforms: the schedule's
proof (`runOn_refines`, `Opt.run_refines`) discharges it for each pass
that sets it, on each unit whose level runs that pass, from the
preservation facts of the passes that unit ran before it (`runOn_ssaInt`).
From M2 on, every pass also keeps `SsaInt` of its output; the floats
slice establishes `FloatSsa` and from then every pass keeps full SSA,
as PLAN.md's SSA middle end asks (neither selection's nor allocation's
theorem assumes `Cfg` SSA, so this is about the code, not their
correctness); an `Mx` pass before allocation keeps single
definitions and dominance at each reachable use (within a block,
definition before use) likewise, where its input has them; M2's PR states those facts and their exact
hypotheses.

*As implemented (M2, #1024).* `Cfg.SsaInt g` (`IR/Cfg/Ssa.lean`) is, for
each function, `Cfg.Ssa`'s conditions with the one-definition and
dominance clauses restricted to the temporaries with `x.1.isFlt =
false`. SSA construction gives it from `Cfg.Ok` and distinct block
parameters, with no `FloatSsa` premise (`Proof.Ssa.construct_ssaInt`),
so the middle end's output has it (`Proof.Opt.ssaInt_middle`, from
`Lc.Ok`). `runOn_refines` and `Opt.run_refines` take it of every input
unit, and `runOn_ssaInt` carries it through the passes a unit runs
(each pass's `keepsSsa`, given `Pre`), which discharges `Some`'s premise
at each pass; `Main/Compose.lean` supplies it (`ssaInt_passInputs`).
Constant folding keeps it: a rewrite of a function's expressions
(`mapFunc k`) keeps its labels, block parameters, destinations and edge
targets, so its definition sites, paths and dominance, and a rewriter
that reads no temporary its input did not (`VarsSub`, `exprVars_foldE`)
adds no use (`Proof/Opt/MapSsa.lean`, `ssaIntF_map`).

The SSA value lemma (`Proof.Ssa.ssa_value_at`, `Proof/Ssa/Value.lean`)
is stated at an execution's points. `Track gs E m₀ c pts` holds when an
execution from `(.wait [] m₀, [])` reaches `c`. `pts` lists the points
of its activations, as `adv` computes them step by step: the running
activation's first, then each suspended caller's, at its call; the list
is empty in a terminal state (undefined behaviour, a breach, termination,
a trap). A point is a block label and a position.

For units all in `Cfg.SsaInt`, suppose the state runs an activation `a`
at point `(l, i)`. Then:

* `l` is a reachable block of `a.fn`, and `i` is at most the block's
  length;
* the remaining instructions and terminator are that block's, from
  position `i`;
* every equation in scope holds there:
  `e.eval (a.ctx gs) a.temps = some (a.temps ⟨t, x⟩)`. The first premise,
  `Eqn a.fn x e l' j`: the equation's
  instruction at position `j` of block `l'` is `set x e`, with `x`
  non-floating, every temporary `e` reads non-floating, and no `.slot`
  in `e` (`noSlot`). Its definition strictly precedes the point
  (`Scope`, the second premise): `l' = l ∧ j < i`, or `l' ≠ l` and `l'`
  dominates `l`.

A pass's proof that tracks the point it analyses in its own simulation
takes it from `at_step`, and must show that its own cursor agrees with
the points `adv` computes (two executions can reach one state at
different points). `ssa_value` is the corollary for a reachable
state at some point.

A slot address is excluded because a slot's instance changes within an
activation: `Step.alloc` rebinds a fixed-size automatic slot on reentry
into its block (C17 6.2.4p6), and `Step.dynAlloc` a variable-length one
on executing its declaration (6.2.4p7). Floating temporaries are excluded because
construction does not rename them. The proof is the invariant `At` of
a state with its points, which also covers each suspended caller.

### 2.4 Totality

Every pass terminates, and a refused candidate returns the input (F6);
the only error a pass can propagate is F6's internal error for a residual
certificate shape check, proved unreachable. `Main.compile_total`
needs `Opt.run_pre`, `Opt.run_refs` and the x86-64 pass list's
`Opt.X64Keeps`. `Pre` contains `Cfg.Ok` and `Opt.ProgCommon`, and
`X64Keeps` carries `ShapeExtraI` (`ShapeExtra`'s strict per-instruction
form, refusing every bitwise read-modify-write, which gives `ShapeExtra`:
`ShapeExtraI.toShapeExtra`; replaced by proofs that the passes keep
`Select.wonlyB` when totality admits atomic programs) and `progExtra`,
for totality, which derives from them the `ShapeExtra` and `progExtra`
that the checks after the middle end decide and selection takes; `refs` carries emission's reference-dependent
facts, `Pre.prog` (`Opt.ProgCommon`: the calls' and returns' typing,
`Bridge.CallTyped` and `Bridge.RetTyped`, and the slots' positive
sizes) its typing facts, and placeability is re-derived for the output (section 2.1). PR 1 also
re-proves `TotalStatement`'s linked part (`Main.Links`, today through
`mOf`, which selected with `Rules.opt` before PR 1a and since selects
with `selectFor o`) for the objects emitted with each unit's actual options, and every later stage change carries it. A pass that cannot keep `Pre` for some
input falls back to that input, and `ShapeExtraI` (which gives
`ShapeExtra`) is kept by proof or by
the x86-64 application's check (section 2.3), so both are always provable. `docs/COMPLETENESS.md` gains no
row, unless a pass's PR adds the internal-error result of F6, with its
row and its unreachability proof.

*As implemented (PR 1b-ii-c, 2026-12-20):* totality is generic in the
schedule. `Main.total_of_passes` is stated over the units after the
passes, `middleAt o q`, and `Main.total_intake` discharges its premises
from the contract and `X64Keeps` only: `Main.middleAt_cfgOk` (`Cfg.Ok`,
from `Opt.run_pre` of `Main.pre_middle_of_checks`), `Main.lin_checks_of_slice`
(`ShapeExtra` and `progExtra`, through `Opt.middleAt_x64`), and emission's
facts (`namesOk'_of`, `unitChecks_of_lower`, over `middleAt`, from
`Proof.Emit.post_good`: `Opt.run_refs` and `Opt.run_pre`, section 2.1,
*Emission's facts*). `Main.Links` (`TotalStatement`'s linked part) is
re-proved for the objects emitted with each unit's actual options
(`Links.mOf o U`, over `middleAt o U`). The bridging lemma
`Main.middleAt_totality` and `Compile.middleAt_eq` are removed: no proof
reads the schedule beyond `schedule_correct` and `schedule_x64Keeps`
(and, since M3-c-3b, `schedule_header`, whose header facts the chain
after the middle end reads apart from the passes' proofs).

### 2.5 An `Mx` pass

The same contract on `Mx`: `Mx.Ok` and `NamesOk'` at the unit's own
`Opts`, the checks that can be stated on the machine unit, as `Pre`
(placeability is derived after allocation and emission, as for a `Cfg`
pass), the body-dependent emission checks kept (return widths, call
checks, as `refs` does for a `Cfg` pass) and a reference for every
pair of a foreign symbol and a reference kind (as `imports` does), an `Opt.MxBSim` on `Mx.lts` for any choice of units, at the same
admissible `FlatLayout` and initial flat memory on both sides, including
the layout the emission of the actual mixed-level output derives (F4: no
escape, no `Opt.BadAfter` alternative)
(below the bridge every failure, including an access to a reserved frame
byte or undefined behaviour from integer division, is matched, not exploited,
a target resource fault aside, which the refinement permits after any
source trace), and the unit's
headers kept: the target, the globals with their initialisers (the symbol
order derives from globals, declarations and functions), the declarations, and for each function its name, parameter widths,
signature and slot layout (what `IfaceMx`, the data image and emission
read; `Mx.init` is given the same flat memory on both sides, so a
changed initialiser would escape the simulation). Its link goes between `Select.correct_units` and
`Alloc.correct` in the chain. No such pass is in the first repertoire.
It is a possible home for later machine-level clean-ups; B8's
candidates (section 3) each choose their stage when taken up.
*As implemented (PR 1b-ii-b, 2026-12-19):* `Opt.MxBSim`
(`Proof/Opt/BSim.lean`) is generic over transition systems, and matches
every target failure but a resource fault (`T.fault`, a stack probe's),
which `Opt.Refines` and `Sem.Refines` permit after any trace the source
can produce, so needs no source fault; the contract
of an `Mx` pass, which states it on `Mx.lts` at the same layout and
initial flat memory, is the first `Mx` pass's PR's (docs/OPTIMISATIONS.md).

## 3. The repertoire

### 3.1 Where the time goes now

Six programs of the micro suite's kinds (section 4.1) compiled with
`lean-cc` and gave the same output under `gcc -O0`, `gcc -O1` and
`lean-cc -O1`. These are historical: those sources were not kept, and the
checked-in `bench/micro/` programs (PR 1a) are new ones of the same names
and kinds, whose base line is in docs/OPTIMISATIONS.md, *The base line*.
Measured on commit `892236cc0`, on the shared development host
(AMD EPYC 9R14, as the pinned machine, GCC 11.5.0, load average 45–95 on
192 CPUs, unpinned; median of five runs after a warm-up; **not
protocol-grade**):

| Program | `gcc -O0` / `gcc -O1` | `lean-cc -O1` / `gcc -O1` | `lean-cc` instructions, with direct branches substituted / `gcc -O1` |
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

Even with direct branches, `lean-cc` executes 5 to 20 times the
instructions of `gcc -O1`. In its original emitted code (before the
substitution), 42 % of
instructions are register-to-register moves, 8 % compute a slot's
address with `lea`, 7 % are 32-bit zero-extensions (`movl %eax, %eax`),
7 % load a constant into a register, and every jump is `lea r11; jmp
*r11`. A conditional branch is `lea; lea; cmp; cmov; jmp *r11` after a
`setcc` when the branch is fed by a materialised comparison (the `cmp`
is the branch's compare with zero). Five experiments on the same programs
separate the causes. Each is a rewrite of the emitted assembly or of the
C source, made only to estimate, and each output was checked against
`gcc -O1`. Geometric means are of the time ratio to `gcc -O1`:

* **Direct branches**: rewriting each `lea; jmp *r11` to `jmp l`, and
  each `cmov`-selected target to `jcc l_false; jmp l_true`, takes the
  geometric mean from 8.79 to **6.31** (−28 %; one-off measurement, revision
  unrecorded, raw results not kept). These are bare label
  branches, which GNU `as` may relax to short forms; B2 forces near
  forms, which can make its code larger than the experiment's and its
  benefit slightly smaller. Also dropping the jumps
  to the next block changes nothing measurable (6.36).
* **Identity conversions**: on top of direct branches, also dropping
  the 32-bit pattern `movq %rX, %rax; movl %eax, %eax; movq %rax, %rX`
  (what a 32-bit equal-type integer conversion, or a 32-bit copy, whose
  operand and result share a register emits), takes the geometric mean from 6.17 to **5.40** (−12 %; 8–25 %
  fewer instructions). This was a second run, in which direct branches
  alone gave 6.17. Lowering emits these conversions for C's usual
  arithmetic conversions. In the `Cfg` of `s += x * 8 + i` they are two
  of nine instructions.
* **Compare-and-branch**: on top of direct branches, removing `setcc;
  movzx`, the copies and the compare with zero, so that the existing
  `jcc` uses the comparison's flags, takes 6.31 to **5.75** (−9 %; 6–24 % fewer
  instructions).
* **Constants**: dropping the sign extension of a small constant just
  loaded (`movq $10, %rax; cltq`), which folding `conv (const c)` would
  do, changes `collatz` by 6 % of its instructions and the others by
  under 1 %.
* **Locals in memory** (a proxy): compiling the same sources with
  `gcc -O1` and every local `volatile` costs **1.59×** against `gcc -O1` (worst
  `isort`, 3.26×), most of `gcc -O0`'s 1.79× in that run. `lean-cc`
  keeps every C local in a slot (COMPILER-ARCH.md, D2). `volatile` also
  keeps dead and repeated accesses and blocks other transformations, so
  this is a proxy for the cost of keeping locals' accesses in memory,
  not a measurement of register promotion alone; on that estimate slot
  promotion is the largest middle-end item.

The emitted code also shows instruction overhead from selection and
emission. Arithmetic and comparison operands are copied through `rax`
or `rcx`, constants are materialised into registers, and results are
copied back; the arithmetic and comparison instructions themselves use
no immediate or memory operands (loads
and frame setup do). The middle-end passes cannot remove that overhead
for the operations that survive them, and most of
the measured items are selection and emission changes. So the repertoire
has a **back-end track** (B) next to the **middle-end track** (M). The
two mostly touch different files and proofs and can proceed in
parallel, one agent per PR; B3 (a `Cfg` pass and a selection case) and
the pass schedule are shared.

### 3.2 The ordered repertoire

For each pass this design fixes only its name, its place in the order,
its kind, its milestone-10 obligation and its intent. Everything else
about a pass (its lemmas and relations, its certificate, its stepping
shape, its fixtures, how it splits into PRs) is stated and proved by
the pass's PR (section 3.3).

Kind is *proved* (the transformation's refinement is proved for every
input satisfying the framework's premises), *validated* (a proved checker accepts or refuses each result,
section 2.3), *rule* (an optional selection rule, with the whole
`Rules.Rule` contract), *emission* (a change to an emitted sequence, proved
inside `Emit.correct`) or *proof prerequisite* (proofs only, no code
change, nothing to enable). Proof cost (low, medium or high, relative to
milestone 7's PRs) and expected benefit are estimates that justify the
order, not commitments. Expected benefits are the estimates of section 3.1,
or reasoned where no estimate exists; each stays in
`docs/OPTIMISATIONS.md`, whose measured column is filled when a
code-changing PR lands (not applicable to M2). The milestone-10 column
is the obligation beyond the concurrent refinement that every enabled
pass owes (section 6).

| Order | # | Intent | Kind | Expected benefit | Cost | Milestone-10 obligation beyond refinement |
|---|---|---|---|---|---|---|
| 1 | M1 | Fold constant subexpressions (with the framework, PR 1) | proved | about 1 % of instructions; its value is the framework | low | none |
| 2a | B1 | Select identity conversions and same-width copies as 64-bit copies | rule | 12 % less time, with direct branches | low | none |
| 2b | B3 | Branch on a comparison's flags instead of a materialised truth value | proved, with a selection case | 9 % less time, after B2 | medium | none |
| 3 | M2 | SSA of the non-floating temporaries, and the facts SSA gives (no code change) | proof prerequisite | none by itself; enables M3 and M5–M7 | medium | none |
| 4 | B2 | Direct branches (`jmp`/`jcc` with 32-bit displacements) | emission, with a `TRUSTED` object-model change | 28 % less time | medium | none |
| 5 | M3 | Keep scalar locals whose address does not escape in temporaries | proved | the largest middle-end item (proxy: volatile locals cost `gcc -O1` 1.59×) | high | open: M3-c keeps every write, so memory is the source's; M3-e, which drops writes, is enabled with threads only once the remaining writes are shown to cover every observation by another thread or its contracts |
| 6 | M4b, M4a | Remove dead pure instructions; substitute single-use pure temporaries | proved | small to medium after M3 | low, medium | none |
| 7 | M5 | Sparse conditional constant propagation, branch folding, unreachable blocks | validated | small before M3, medium after it | medium | none |
| 8 | B4a–c | Strength reduction: multiplication by powers of two, division and remainder by constants | rule (B4c also an `Mx` operation whose emission is proved in `Emit.correct`) | B4a small; B4b, B4c large on division-heavy code, none elsewhere | low to medium | none |
| 9 | B5 | Operands in place; redundant zero-extensions dropped | emission | large: most of the 42 % moves and 7 % zero-extensions | high | none |
| 10 | M6 | Global value numbering | validated | medium: repeated pure arithmetic | medium | none |
| 11 | M7a, M7b | Loop-invariant code motion of pure expressions; induction-variable simplification of addresses | validated | medium on loops, after M3 | medium | none |
| 12 | B6a–c | Caller-saved registers, rematerialisation, live-range splitting | proved, inside allocation and emission | medium: fewer spills and saves | medium | none |
| 13 | M8 | Remove stores overwritten before anything can observe them | proved | small, after M3 | medium | open: enabled with threads only once no other thread or its contracts can observe the removed bytes before the overwrite |
| 14 | M9 | Inline functions known to bind locally, with a size model | proved | low on the micro suite, medium on real code | high | re-proof of the inlined body under the concurrent model |
| 15 | B7 | Tail calls | proved, inside selection, allocation and emission, at a boundary relating stack placements | low | high | open: stack addresses a callee can publish to another thread |
| later | B8 | If-conversion, jump threading, block layout, unrolling, iterated coalescing, each measured first | — | unknown (dropping jumps to the next block in the present layout measured at zero) | — | — |

A lettered entry (M4a, B6b, …) is its own enablement, with its own
measurement against the pipeline without it (section 8), even where
entries share a PR.

**Why this order.** The order trades each item's expected benefit
against its proof cost, subject to its dependencies:

1. **M1 first**, because every middle-end pass needs the framework, and a
   framework without a client would go unexercised. Constant folding is
   the cheapest pass that exercises it. Its own benefit is small.
2. **B1 and B3** have the best ratio of benefit to cost: 12 % and 9 %
   for low and medium cost.
3. **M2** is a dependency of M3 and M5–M7.
4. **B2** is the largest single measured item, but needs a trusted
   object-model change and a cross-repository change first, so it runs
   in parallel with the middle-end track.
5. **M3** has the largest middle-end benefit and the highest cost; it is
   expected to raise the payoff of the later scalar passes (M4, M5).
6. **M4 and M5** are cheap and work on real variables after M3.
7. **B4 and B5** are back-end items scheduled by benefit; B5 changes
   the common emission sequences, so it follows B2.
8. **M6, M7 and B6** are medium on both counts.
9. **M8** is medium cost with a small benefit after M3, and **M9 and
   B7** are high cost with smaller or later benefit.

### 3.3 Deferred to the pass's PR

Each pass's PR states and proves its design: its lemmas and relations,
its certificate and checker, its stepping shape, its fixtures, its PR
split, and how it meets the framework's obligations (section 2). The
items below were found while reviewing this design. Each named PR
states and proves it, or answers it; none changes the framework except
the first pass with a residual certificate shape check (F6's
internal-error result), a pass adding a startup fact to `Opt.Start`
(derived from `C.InitMem`, section 2.1),
M9's header and slot-reference generalisation (F7, section 2.1), and
M2's SSA premise and `keepsSsa` obligation (section 2.3).

* **PR 1, its measurement script** (ruling of the coordinator): the
  measurement mechanics (aggregation, ties and inconclusive timings,
  timing sets, per-level rows and references (measuring a pass at its
  enabling level once pipelines diverge), coverage of diverging
  pipelines, report keys, runtime-check complexity). *Note (2026-12-18,
  coordinator's ruling on #424):* PR 1 is split into 1a (the level), 1b
  (the framework) and 1c (M1). The micro suite's instruction verdict
  (`bench/micro/measure.py`) landed in 1a. The compile-time cap
  calculator, which takes the per-file `scripts/codegen-baseline.sh`
  reports of the base, PR and `P_0` builds and decides each timing set
  (section 5; docs/OPTIMISATIONS.md, *Compile-time caps*), lands in 1b (in 1b-ii),
  before 1c's M1, the first pass a cap governs. 1a enables no pass, so no
  cap is decided in it, and until 1b the calculation is the prose of
  *Compile-time caps*. *(1b-ii-b, 2026-12-19: `scripts/compile_caps.py`,
  with `tests/compile_caps_test.py` in tests/run.sh's `scripts` area; its
  exit status is the verdict: 0 holds, 1 fails, 3 inconclusive, 2 an
  input error.)*
* **PR 1, its framework code**: contract details only an implementation
  settles (report-record uniqueness, the reachability of certificate
  results).
* **PR 1, its trust record** (ruling 19): that the audit equations do
  not cover the level a record writer stores; and the image check's
  scope, the checked units' linked code and data, not the C library's.
* **PR 1, `Opt.Refines`**: the exact definitions of `Opt.GenuineBad` (as implemented, `GenuineUbAfter`),
  of the premise, of `Opt.BSim` and `Opt.MxBSim`; the proofs that
  `Opt.BSim` gives `Opt.Refines`, that it implies `Sem.Refines`, and that
  it is transitive under `NoModelOnly` of the last source. *(1b-i, 2026-12-19: `Opt.Refines`, `GenuineUbAfter`
  and the premise `NoModelOnly` are defined, generic in the model-only
  marking, with the proofs that `Opt.Refines` implies `Sem.Refines` and
  composes (section 2.1, *As implemented*). 1b-ii: the marking's exact
  transitions, `Opt.BSim` and `Opt.MxBSim`, and the proof that
  `Opt.BSim` gives `Opt.Refines`. 1b-ii-b, 2026-12-19: the marking is
  section 2.1's *The classification*; `Opt.BSim MO T S`
  (`Proof/Opt/BSim.lean`) is `Sem.BSim`'s shape with each escape a
  genuine failure of the source (`Opt.BadAfter`: an environment
  violation, or a step into undefined behaviour from an unmarked state),
  silently before the target's step or along a source execution with the
  target step's trace, whose last event may come from the failing step
  itself (an environment violation is entered by its event,
  `Cfg.Step.envBad`; `Cfg.Step.callInUB` also emits one, but from a
  waiting state, which `ModelOnly gs` always marks), with the target's undefined behaviour also matched by
  `Sem.SilentBad`: exactly, by the source's silent undefined behaviour
  (no escape), or by its silent environment violation (an escape), and `Opt.BSim.refines` gives `Opt.Refines MO`,
  so `Sem.Refines`; `Opt.MxBSim` takes no escape at all and gives
  `Opt.Refines MO` for every `MO` (`MxBSim.refines_all`), so
  `Sem.Refines`. Transitivity is `Opt.Refines.trans`, of the relations
  they give, under `NoModelOnly` of the last source.)* When a semantics fix changes a transition (#267's
  first indeterminate-read fix and its widening), the passes whose
  proofs depend on that transition are re-proved then: on its failure,
  on reachability derived from it, or on its successful results and
  their state effects, whether or not they rewrite the operation. The
  exact lists of transitions the premise and the re-proof cover are
  PR 1's, including how `c17-127` leaves the premise (the widening's
  definition or exclusion).
* **PR 1, the framework**, its tests:
  * the driver test observes in the emitted code a `Rules.opt` tile
    absent at `-O0` (in 1a if PR 1 splits) and an M1 fold, and checks two
    units' differing outcome counts against their own reports *(1c:
    tests/run.sh's time-report block, `6 * 7` an `imul` at `-O0` and `$42`
    at the other levels; the two-unit fixture's rows at each level other
    than `-O0`, each equal to its unit's own compilation's, `a.c`'s
    differing from `b.c`'s)*;
  * the replayed separate link uses level-sensitive code in both units
    and asserts that the image check ran *(1c: two `-O1` units, each with
    a fold, so that each one's `-O0` and `-O1` assembly differ, linked
    under `-fvcc-require-image-check`; the report has the `check-image`
    pass and both replays, each replay's rows its unit's own
    compilation's)*;
  * the fixtures naming `vcc-unit-4` move to the new word, and one keeps
    the old-format refusal;
  * a test-only pass that always refuses shows fallbacks reaching the
    report as fallbacks *(1b-i: `refusing`, `Proof/Opt/PassTests.lean`,
    and `tests/lean/DriverTests.lean`'s `timingOutcomes`, through the
    pipeline's attachment and the written report, a `fallback` of 1)*;
  * each enablement, each lettered entry separately, has its own
    positive observation (one fixture may assert several) *(F3, 1a:
    tests/run.sh's `level:` block, an `imulq` at `-O0` and the indexed
    `lea` at `-O1`; M1, 1c: the `6 * 7` fixture above, and
    `Proof/Opt/FoldTests.lean`'s positive fixtures; B1, 2a: tests/run.sh's
    `32-bit copies` fixture and `SelectTests.set64_copy`)*.
* **M1**: folding only where `Expr.eval` is defined; negative fixtures
  checked on the pass's input and output in Lean. *As implemented (PR
  1c, 2026-12-20):* `Opt.fold` (`Compile/Opt/Fold.lean`,
  `Compile/Opt/Pass.lean`) rewrites every expression of a function in
  place, innermost first (`foldE`): an integer operator (`bin`, `shift`,
  `un`, `cmp`, `lnot`, `conv`) whose folded operands are constants
  becomes the constant `Expr.eval` gives it, and stays as it is where
  `Expr.eval` is undefined on them (signed overflow, a division or
  remainder by zero or of the most negative value by -1, a shift count
  out of range); floating operations are not folded, their integer
  operands are. The rewrite keeps every instruction's and terminator's
  constructor, its destinations, the blocks, labels, edges and headers,
  and the type of each replaced expression, so the pass keeps every
  reference exactly (`fold_refs`: an operand it folds away is a literal,
  which names none), every slot
  and every fact `X64Keeps` reads (`fold_x64Keeps`, `Proof/Opt/X64.lean`). A function
  is reported changed when its expression nodes are fewer (`funcSize`),
  which a fold always makes them and which also gives `Result.changed`'s
  inequality; otherwise unchanged; it never falls back. The proof
  (`fold_correct`, `Proof/Opt/Fold.lean`) is a lockstep simulation for
  any rewrite in place that keeps each expression's value in every
  context (`RwOk.sim`, an `Opt.MxBSim` with no escape, so
  `Opt.Refines` for every model-only marking; `Proof/Opt/ExprMap.lean`),
  with `eval_foldE`: a folded expression has its input's value,
  defined or not. The schedule's instances (`schedule_correct`,
  `run_pre`, `run_refs`, `run_refines`) moved to `Proof/Opt/Schedule.lean`,
  which imports each pass's proof. **Its place in the global order:**
  first when it landed, at `O1`, `O2`, `O3`, `Os` and `Og`
  (`Pass.levels`), so that later passes see folded operands; it was the
  only pass then (compare-and-branch follows it since PR 2b-ii, and
  slot promotion precedes it since M3-c-3b, so that it folds the
  conversions promotion adds), and its
  estimate assumes the `-O1` pipeline of that day (`Rules.opt`, no other
  pass). It folds within one expression only: the lowering puts the
  result of each arithmetic operator in its own temporary, so
  `2 * 3 + 4` folds its product and keeps the addition, which waits for
  propagation (M4a, M5); an operand the lowering already gives as a
  literal (`sizeof(int)`, say) folds with its operator. Tests: `Proof/Opt/FoldTests.lean` (positive and negative
  fixtures on expressions, and the pass's input and output on lowered
  C, each `set` keeping its value, defined or not),
  `Proof/Opt/PassTests.lean` (the schedule's counts at each level),
  `tests/lean/DriverTests.lean` (the counts through the pipeline at
  `-O1`) and tests/run.sh's time-report block (below).
* **B1**: proved at the operand's width; nothing may take its result as
  zero-extended; its fixture checks the selected `Mx`. *As implemented
  (PR 2a, 2026-12-20):* one optional rule, `set64`
  (`Backend/X64/Rules/Opt.lean`, at each signedness), selects
  `x := e` at a 32-bit integer type as one 64-bit `Mx` `mov` of the
  register holding `e`'s value (`copy64Code`), where the baseline gave a
  32-bit `mov`, emitted (with both in registers; a spilled home is a
  memory operand) as `movq %rX, %rax; movl %eax, %eax; movq %rax, %rY`. When colouring gives the source and `x` one register the copy
  is a 64-bit self-move, which destruction drops (`Destruct.dropSelf`),
  so the three instructions go. The pattern is `?r` rather than a
  temporary or a conversion of one, so it also covers the copy of a
  computed value (an ALU result, a `setcc`, a widening `movx`) from its
  scratch register into its temporary (in collatz at `-O1` most of the
  instances were of this kind; the producers were not counted
  separately in section 3.1's measurement). Its side condition (`setRegSide`, by `regTiled`)
  leaves to the baseline a value whose tile is an immediate (a constant,
  or a same-width or narrowing conversion of one), which the baseline
  moves in one `Mx` instruction (emitted through `rax` with its
  zero-extension, as any 32-bit `mov`). The proof (`set64_sound`,
  `Proof/Select/OptSound.lean`) is at 32 bits: the copy leaves the
  source's upper half in `x`'s register, and the selection relation
  (`Select.RegsOn`) ties a temporary to its register's low bits only,
  so a 32-bit value, and what the ABI makes of it, depends on those
  bits alone (the machine may still move all 64, as a 64-bit load of a
  home or an argument move does). The audit of the consumers found none
  that reads a 32-bit register as zero-extended: widening is `movx`
  from the low bits, a `ptrAdd` index is 64-bit by type, the trusted ABI
  reads the low bytes of each argument and result register
  (`Abi.piecesBytes`), and emission's result convention (`Seq.lean`) is
  at each instruction's width, which a 64-bit `mov` keeping all 64 bits
  meets. `char` and `short` are left to the baseline, by the
  coordinator's narrowing (2026-12-20), to the measured 32-bit pattern.
  The de-facto convention that callers extend 8- and 16-bit arguments
  to 32 bits (outside the trusted ABI) would not have needed it: emission
  extends each such argument at the call by its type (`Frame.argExt`),
  whatever its register's upper bits. `SelectTests.set64_narrow_types_baseline`
  pins their baseline code at `-O1`. Some `movl %eax, %eax` is left at
  `-O1`, sometimes in the full same-register pattern and sometimes as
  the single zero-extension of emission's 32-bit sequences, from
  producers B1 does not touch. Examples: real conversions, a widening
  of a 32-bit value to 64 bits (`movx .zero .b32`, as in `return
  (unsigned)a` from a function returning `unsigned long`), which C17
  6.3.1.3 requires; other 32-bit `Mx` moves, a pointer converted to a
  32-bit integer (`ptrToIntCode`) and an immediate materialised at 32
  bits; and emission's redundant zero-extensions after a 32-bit load
  from memory and of a 32-bit parameter or call result (#894). Tests:
  `Backend/X64/Mx/SelectTests.lean` (`set64_copy`, `set64_conv`,
  `set64_computed`, `set64_narrow`, `set64_widen`, `set64_const`,
  `set64_copy_baseline`, `set64_narrow_types_baseline`, and the `optU`, `incU` and `allU` fixtures at `-O0`
  and `-O1`) and tests/run.sh's `32-bit copies` fixture (the
  pattern at `-O0`; at every other level none, and no kept 64-bit
  self-copy; the same results, upper bits carried through a narrowing
  included).
* **B2**: the coordinated migration lands independently; the first pin
  containing the asm library's forced-near form (the migration's, or a
  later pin PR) follows the form's upstream availability and records
  the trusted interface change; B2 follows that pin; one definition of the branch target
  across interface, object model, Kraken and read-back; reach checked in
  the object model, in sections whose forms all have GNU `as`'s sizes;
  the emitter's size and section eligibility.
* **B3, B6**: the register-allocation corpus is made to use the level's
  selector and allocator, counting spills under the actual placement.
* **B3**: one target step against two source steps; no substitution
  into edge arguments; before B2 it is emitted with the present `cmov`
  sequence. *As implemented, the selection case (PR 2b-i, 2026-12-24):*
  selection takes a compare-and-branch mode next to its rule list
  (`selectWith opt cb`, threaded through `selTerm`, `selBlock` and
  `selFunc`; per unit, `selUnits` takes a rule list and a mode per unit
  index). `cmpBrFor o` is on at every level but `-O0` (F3), and
  `selectFor o` is `selectWith (rulesFor o) (cmpBrFor o)`. With the mode
  on, a terminator `branch (cmp op a b) t f` (`condCmp`) is selected as
  `a` into a register, `b` as an operand, and one `Mx.br w (cmpCond s op)`
  on them (`cmpBranchK`), instead of the comparison's `setcc` into a 0/1
  value and a `br .ne` against 0. Emission's `br` takes any operand
  already, and before B2 emits it with the `cmov` sequence on the
  comparison's own condition. The simulation proof is one target step
  against the branch's one source step (`Proof/Select/Terms.lean`,
  `item_branch_cmp`); the two source steps arrive with 2b-ii's
  substitution. Until 2b-ii, the lowering gives a top-level comparison as
  a branch condition in two places: a switch's dispatch without case
  labels (its value against itself), and the loops it generates to zero
  the rest of an aggregate or pad a string (`Lower.zeroBody`'s counter
  against the bound, C17 6.7.9p21); a source `if (a < b)` still sets a
  temporary first, which 2b-ii substitutes. The register-allocation
  corpus (`RegallocTests.checkCorpus`, tests/regalloc-corpus.sh) now
  selects each level's `middleAt` output and checks that each unit it
  counts emits `compileUnit`'s assembly at that level, so its totals
  (the slots under `spillAll` before allocation, the distinct registers,
  the colours after, and the emitted functions' spill slots under the
  actual placement, `place`, a count added here) are of the code the
  level compiles.
  Tests: `Backend/X64/Mx/SelectTests.lean` (for every operator, signed and
  unsigned, at 32 and 64 bits, the selected `br`'s condition, operands
  and edges; a constant on the left; computed operands' scratch; the
  selector at each level; a non-comparison branch alike in both modes),
  tests/run.sh's level block (at `-O0` the `sete` and a `cmove`, at
  `-O1` the compare straight before a `cmovne` and no `setcc`, both
  running; and links of zero-filling units at mixed levels, checked
  from their records), and tests/regalloc-corpus.sh (zero-agg.c, whose
  zero-fill and loops take both outcomes, run at `-O1` too).
  *As implemented, the pass (PR 2b-ii, 2026-12-24):* `Opt.cmpbr`
  (`Compile/Opt/CmpBranch.lean`), scheduled after constant folding
  (then `schedule = [fold, cmpbr]`: folding rewrites expressions in place
  and never makes an assignment and a branch on it, so no earlier pass of
  the schedule makes a new candidate; since M3-c-3b
  `schedule = [promote, fold, cmpbr]`, promotion's added assignments
  being temporary reads, integer conversions and pointer expressions,
  none a comparison), at every level but `-O0`. A block
  whose last instruction is `x := cmp op a b` (`x` of type `int`) and
  whose terminator is a branch on the temporary `x` becomes the block
  without the assignment and a `branch (cmp op a b)`, when `x` is read
  exactly once in the function (`useCount`; the pass counts every
  temporary's reads in one walk, `useCounts`, proved equal), by that branch; edge
  arguments are never substituted into, and every other block,
  instruction, edge and header is kept. A function counts as changed
  when it is smaller (`funcSize`): each rewritten block loses one node.
  The position table follows the code (`cbPos`, `IR/Pos.lean`'s rule):
  the entry of a rewritten block (the first with its label) loses the
  position at the assignment's index, if it has one, and the branch
  keeps its own; other positions and entries are kept, so an aligned
  table stays aligned. The proof (`Proof/Opt/CmpBranch.lean`) is
  `cmpbr_correct : cmpbr.Correct`, whose refinement is `CbOk.sim`, an
  `Opt.MxBSim` with no escape: the relation keeps the frames' code
  rewritten by the same per-function choice the pass makes, and the
  temporaries agreeing on every temporary the output function reads;
  `x` is read nowhere in the output (a count argument, `not_read` in
  `Proof/Opt/CmpBranchCode.lean`), so the assignment the input runs and the
  output does not changes nothing the output reads. The input's two
  steps (the assignment, then the branch) match the output's one, a
  stutter; for progress, where the output's branch is stuck (a missing
  or ill-shaped target) the input may take its assignment, one silent
  step, and is then stuck too (`stutter_fwd`). *An undefined comparison* (point checked against the
  semantics, not assumed): a comparison of indeterminate operands does
  not evaluate (`Expr.eval` is `none`; it is undefined, never an
  indeterminate value), so the input's assignment has no instruction
  step and goes to `.wrong` (`Cfg.Step.opUB`, its only step), and the
  output's branch on the same comparison has only `Cfg.Step.branchUB`,
  also to `.wrong`; the assignment never stores an indeterminate value
  for the branch to read (`CmpBranchTests.src_undef`, `tgt_undef`): one
  output step against one input step there.
  *At `-Og`:* `x` is a lowering temporary, never a source variable, and
  the back end supplies no C variable information (`-g` gives line rows
  only, docs/DRIVER.md), so the pass removes no variable a debugger
  could show; dropping the assignment can change the line rows, as any
  pass's removal of an instruction does. It runs at `-Og` with
  the other nonzero levels (section 2.1's rule, one pass list for them
  all). Tests: `Proof/Opt/CmpBranchTests.lean` (rewritten and kept
  fixtures by hand, positions in aligned, short, long, repeated and
  missing entries and repeated block labels, the undefined comparison,
  lowered `if`,
  `while`, `&&`, unsigned `>=`, a comparison stored in a variable and a
  branch on a variable, and the levels), `Proof/Opt/PassTests.lean`
  (at PR 2b-ii, fold then cmpbr reach a fixpoint: the first run's
  counts, and a second run changes nothing; since M3-c-3b the same of
  the three passes), and tests/run.sh's level block
  (`if (a < b)`: a `setl` at `-O0`; at `-O1` a `cmpl` and a `cmov` on
  its condition, with no `setcc`; both run, over signed operands across
  the sign bit, an equality and unsigned operands with the high bit
  set).
* **M2** (done, #1024; section 2.3, *As implemented*): the SSA value
  lemma's exact hypotheses (`Cfg.SsaInt` of every linked unit; a
  non-floating destination, every temporary read non-floating, no
  `.slot`, the definition strictly before a reachable point of the
  execution), and `SsaInt` preserved by every pass on inputs with `Pre`
  (`keepsSsa`), including passes that never consume it.
* **M3**: writable slots only; parameter slots loaded once in a
  predecessor-free prologue; effect-free promoted loads; every write kept
  (M3-c), and the source's bytes at every observation (calls, frees,
  milestone 9's `asm` statements) once writes are dropped (M3-e); the
  temporary related to the stored value's round trip; the slot's
  privacy; any further startup fact, added to `Opt.Start` and derived
  from `C.InitMem`.
  SSA of the non-floating temporaries (`Cfg.SsaInt`) is rebuilt for the
  functions promotion rewrites only, by M3-a's construction (the pass
  calls `Ssa.func` on each function it changes; its proof composes with
  the unit-level helper `Compile.ssaSel` and its lemmas
  `Opt.correct_sel` and `Opt.ssaInt_ssaSel`, applied to the intermediate
  unit in which only the changed functions are replaced by their raw
  rewrite, with the selection of those functions;
  docs/design/SSA.md, section 3.6).
  Which slots (M3-b, done: `Compile/Opt/Promote.lean`, `promotable`,
  with `Proof/Opt/PromoteCheck.lean`'s `promotable_spec`): a static,
  non-dynamic slot that is not a parameter's (parameter slots are the
  prologue's, above), of a writable, non-volatile, non-atomic integer,
  enumeration or pointer type, every `Expr.slot` occurrence of which is
  the address of a `plain` or `char` load, a store or an initialisation
  at one scalar type of its full size and a positive alignment dividing
  the slot's; every other use of its address refuses it, an atomic one
  (#1554) and any future `asm` operand included. Its loads are of one
  kind, and a forward must-analysis checks that on every path each load
  follows a full-width write into the live instance since that
  instance's `alloc`, and each store, initialisation and `free` is of a
  live instance. `Mem.alloc` gives each new instance indeterminate bytes
  (C17 6.2.4p6, 6.7.9p10). A `char` IR load reads through `Mem.LoadV`,
  which may pick them, fixing the bytes (a character read by
  `LoadChar.pick`, a wide one by `LoadV.wide`, each only in a block that
  is not `register`-like), while a `plain` load reads through `Mem.Load`
  and may give an indeterminate value (`.undef` or `mixed`); pointer
  bytes are interpreted against the memory at each load. So no promoted
  load reads the `alloc`'s bytes. Left to M3-c, as ruled: the writes'
  failures are the source's, every write being kept; the loads' results
  and memory effects are the source's where the selection replaces a
  load (the stored value is determinate: `Mem.encode` accepts `.undef`,
  and a later `char` load may pick a determinate value where the
  temporary's `.undef` goes `wrong`), and every other load stays in
  memory; the slot's privacy (no write to it but its own accesses); the
  round trip of a determinate value through the slot's bytes; the
  operational lemma relating the analysis's invariant to `Cfg.Step` and
  the activation's instances; the premises that no startup object's
  byte in range holds a pointer to a block not yet allocated
  (`Opt.Start`'s `noFuture`, from `C.InitMem`; #1578(i)), a `free [s, s]` being kept as the source's
  step; and one
  walk of the function collecting every slot's facts, for the linear
  budget of section 5 (M3-c-1's, below).
  The order (the coordinator's ruling): M3-c keeps every store,
  initialisation, `alloc` and `free` and promotes loads only (a write
  to a promoted slot whose value the claims certify also sets its
  temporary; a replaced load becomes a
  read of it; no write-backs), so memory stays the source's and the
  writes' failures are the source's; M3-e drops the stores, reusing
  M3-c's privacy and round-trip lemmas; dead private stores (M8) are
  another route to the same gain. M3-c-1 (`Compile/Opt/PromoteSel.lean`,
  with `Proof/Opt/PromoteSel.lean`'s `flow_spec` and `claims_spec`) is
  the analysis, which M3-c-2's rewrite runs (scheduled since M3-c-3b): each traversal handles every candidate at
  once (a bit per slot in `live`, `set` and `det` masks, the candidates
  from one walk of the occurrences; the flow transfer is one visit per
  block per round for all candidates, the search iterating rounds and
  the check walking each block once), and a load is replaced
  only where its slot's last write on every path stored a value the
  checker certifies determinate (`Determ`: an integer, pointer or
  floating value). The certificate is a set of temporaries checked per
  definition (an operator's result, a pointer instruction's, a load
  that is replaced, a copy of a certified temporary) and per edge for
  block parameters, of non-floating temporaries with a definition site
  in a block, not the temp entry parameter, and is re-checked rather
  than trusted. A circular claim is sound because M3-c-2 uses
  `claims_spec` as a step-indexed invariant, every claimed temporary
  whose definition site is in scope at the point holding a determinate
  value (a temporary assigned on one arm may be out of scope at the
  join); a certified read at a reachable point is of such a temporary
  (its one definition site dominates it, `Cfg.SsaIntF`), so a cycle
  only carries values an earlier step established. A load
  whose reaching value is not certified (a parameter's copy, a call's
  result) stays a memory load, which is sound because memory is
  exact. An `intToPtr` of an address no live, exposed object covers
  (`Mem.Cand`) gives a pointer of no provenance, a determinate value
  (`intToPtr_unexposed`; the model's mapping, C17 6.3.2.3p5).
  Certifying more values (loads of other memory, calls) is #1591.
  M3-c-2's first part (not yet in a schedule): the rewrite
  (`Compile/Opt/PromoteRw.lean`: a write of a candidate whose value
  `detE` certifies also sets its temporary, to the value converted to
  the candidate's type, `roundExpr`, so an integer outside its type's
  range is rounded as a load of the stored bytes reads it; a replaced
  load reads the temporary; the output put back in SSA form of its
  non-floating temporaries (`Cfg.SsaIntF`) by
  `Ssa.func`, the selection helper's construction, whose premises the
  rewrite keeps, `funcOk_rwFuncWith`, `params_rwFuncWith`, and only when
  a load was replaced; the extra
  conversion's cost is measured in M3-c-3), the round trip
  (`Proof/Opt/PromoteRound.lean`), and the privacy of every promoted
  slot's instance in every reachable state
  (`Proof/Opt/PromotePriv.lean`, `PromotePrivState.lean`'s
  `owned_priv_start`), from two startup facts in `Opt.Start`, both
  derived from `C.InitMem` (`Proof/Opt/StartMem.lean`): no startup
  object's byte in range points to a block not yet allocated
  (`NoFuture`, #1578(i)) and every function block has size at most 1
  (`funSmall`; `C.InitMem`'s have size exactly 1). The argument rests
  on `Cfg`'s rules, the environment's included, reading only bytes of
  objects below their size (`Mem.SharedAt`, the sharing closure's
  words). At startup an environment object's bytes past its end and a
  function block's bytes are constrained only by `fragsWhole`, so a
  fragment naming a future block may sit there; those
  bytes are read only by the C level's inline-assembly view
  (`Mem.envView`, passed to `AsmContract.pre`, a precondition), which
  `Cfg` has no rule for; external contracts see `Mem.sharedView`. A
  future memory operation that consumed such a fragment would break
  the argument. The invariant the
  simulation keeps (`Proof/Opt/PromoteInv.lean`'s `Promote.Inv`) is
  defined, for the pass's choice of rewritten functions. It tracks each
  activation's point (as the SSA value proof does, `Ssa.adv`: a
  reachable block, a suspended caller at its call) and whether it runs
  the rewrite (exactly the chosen functions; only those owe the flow
  and claim facts, and are in SSA form). Its fields: `slot_private`;
  `slot_inst`, a candidate's instance with its allocation's size,
  alignment, type and owner and no loader mark, which give a replaced load's bounds,
  alignment and `NoVolHit` (its liveness is the `det` bit's) and keep
  any environment `free` or loader write from it; `live_below`, live
  lists holding allocated blocks only; `slot_owned`, each promoted
  instance exclusively its slot's (no other slot, and no other
  activation's live list, holds it); and `flow_sound`, the tracking
  describing the execution and the analysis's `live` and `det` bits
  true at the point (a `live` bit giving a live object, a `det` bit
  also bytes that encode a determinate value the temporary holds
  rounded; `set` is only a guard of replaceability),
  with its projection `claims_hold`, a claimed temporary whose
  definition is in scope at the point determinate.
  M3-c-2b-i (`Proof/Opt/PromoteKeep.lean`, `PromoteFlow.lean`,
  `PromoteClaims.lean`, `PromoteFlowStep.lean`): every step keeps the
  invariant (`Promote.inv_step`), when its tracking moves as `TrkStep`
  says: points by `Ssa.adv`; at an instruction, the candidates'
  temporaries of an activation running the raw rewrite set as its added
  `set` sets them (`certT`); across edges, resumptions of a caller and
  external returns, the surviving record's kept (`PromAgree`); a call or
  callback pushes a record with the pass's flag, a return out pops one.
  `inv_star` consumes a `TrkStar` and carries the invariant along it.
  The only premise on the pass's choice is `hEn`: every selected input
  function found by `Cfg.funcIn` is in SSA form of its non-floating
  temporaries (`SsaIntF`), which `Pass.Some`'s `needsSsa` premise gives.
  Every step has a tracking given the records' number and `hEn`
  (`trk_total`), and every execution from a state with `Promote.Inv`,
  `Prune.Inv` and `LO`, under `SymBelow` (`hS`) and `hEn`, has a
  `TrkStar` (`trkStar_of_star`), so the invariant is not vacuous; but
  `trk_total` is existential, and on its own `inv_star` constrains
  nothing about the rewritten program's actual temporaries. M3-c-2b-ii's
  first obligation is realisability, `Promote.trk_target`: along the
  simulation, the records read off the activations of the intermediate
  raw rewrite's execution (`rwFunc`, before SSA construction; each
  record's point, whether it runs the rewrite, and its actual
  temporaries) satisfy `TrkStep` at every input step, so they form a
  `TrkStar` trace and `inv_star` applies to them. The final program's
  maps are not those: SSA construction renames `pT` and may add an
  entry jump; it is related to the raw execution by the `ssaSel`
  composition. M3-c-2b-ii-1 (`Proof/Opt/PromoteMatch.lean`) proves its
  step: from matched states whose records are flow-sound (`FlowSound`,
  from `Promote.Inv`), a source step and its raw steps to states
  of the same shape move the records as `TrkStep` says; that the raw
  steps exist along the whole execution is the simulation's.
  The raw program (`RawRel`) has the input's linked symbols and
  declaration lists; each function lookup gives the chosen function's
  raw rewrite (`rawFn`), an unchosen one the source function, and a
  miss a miss. The intermediate program meets it, not the SSA output. A source state with its records matches a raw
  state (`Match`) when they have the same shape and memory (`ShapeM`),
  and each raw activation is the source's with its temporaries equal
  off the candidates' when it runs the rewrite (all of them otherwise)
  and its code the rewrite of the source code from
  the point's analysis state (`ActM`, `CodeM`, `rawBody`). The records
  are the source's points and flags with the raw activations' actual
  temporaries (`recsOf`). `trk_target` then shows that a source step
  and its raw steps (`RawSteps`: `rawN` counts the emitted
  instructions, two for a certified write and its added `set`; a write
  that fails ends at a terminal state after the first) to a state of the same
  shape move those records as `TrkStep` says, so `Promote.Inv` holds of
  them when it held before and `inv_step`'s premises hold
  (`inv_target`). M3-c-2b-ii-2 (`Proof/Opt/PromoteSim.lean`) is the
  simulation, `Promote.sim`, an `Opt.MxBSim` of the raw program's
  `Cfg.lts` by the input's: a matched state (`R0`: `Match` with
  `Promote.Inv` of the records, `Prune.Inv` and `LO`), or, after a
  certified write's raw step, a running raw state whose only step,
  silent, is the added `set` to a state matched with the source's
  after the write (`R1`, one step of lookahead, at index 1, so that
  step is matched by no source step: the simulation consumes zero
  source steps there). Each raw step from an `R0` pair gives the
  source's (`sim_back`): a kept instruction, a terminator, a call and an
  environment step are the source's own; a replaced load's `set`
  reads the value the candidate's temporary holds, which is what the
  source's load reads, the `det` bit giving the slot's bytes and the
  slot instance's attributes (`SlotInst`) with the candidate's access
  facts giving the load's bounds, alignment and `NoVolHit`
  (`load_back`); a certified write's first raw step is the source's
  write: one that fails ends both executions at the same terminal
  state, and after one that succeeds the added `set` evaluates, the
  claims making the written value determinate (`write_back`). Every
  source step from an `R0` pair has a raw step (`sim_fwd`), for
  progress. `Promote.refines` gives `Opt.Refines MO`
  for every marking from every start, under `SymBelow` of the start
  memory's next block and `hEn`. M3-c-2b-ii-3 (`Proof/Opt/PromotePass.lean`)
  proves `promote_correct : promote.Correct`. A function the pass
  changes (`promEn`: the raw rewrite's and its SSA construction's load
  counts each strictly below the input's) is SSA construction of its
  raw rewrite (`promote_func`), so a link of the pass is two links: the
  raw program, which differs from the input only in the chosen
  functions (`RawRel`, from `Pass.Some`'s selected units, which are in
  SSA form of their non-floating temporaries, giving `hEn`), refines the
  input for the input's marking (`Promote.refines`, which consumes
  `Start` itself and `SymBelow`, derived from `Start.sym`); the output,
  SSA construction of the raw program's chosen functions (`Ssa.Mix`,
  each raw function constructed when the first function of its name
  that `funcIn` finds in the same unit of the input was chosen), refines
  the raw program for every marking (`Ssa.correct_mixOpt`, at
  `fun _ => True`); `Opt.Refines.trans_mo` composes this output-to-raw
  link, which takes no escape through undefined behaviour, with the
  raw-to-input one. The raw rewrite keeps `Cfg.FuncOk`, the block parameters, the
  slot discipline (it adds only `set`s), call and return typing, and the
  references but a replaced load's slot reference (SSA construction
  keeps all of them, `funcRefs_func`), so `Pre` is kept, the output's
  references are among the input's (the pass adds none; a slot whose
  only reference was a replaced load may lose it), and the foreign
  references are kept; SSA construction gives `SsaInt` of a changed
  function. M3-c-3a (`Proof/Opt/PromoteX64.lean`) proves
  `promote_x64Keeps : X64Keeps promote`, the schedule's other per-pass
  obligation: the raw rewrite adds only `set`s, which the back end's
  instruction checks accept, keeps the block parameters, terminators and
  header, and names only slots the input's blocks name; SSA construction
  of one function keeps the per-function facts of `ShapeExtraI` and
  `progExtra` (`Ssa.ssa_shapeExtra` and `ssa_progExtra` on a unit of
  that function alone), though it may add block parameters and an entry
  block. M3-c-3b registers `promote` in the schedule, first
  (`Compile/Opt/Schedule.lean`: `schedule = [promote, fold, cmpbr]`, so
  that constant folding folds the conversion of a constant a write adds,
  `roundExpr`, and compare-and-branch, whose candidates promotion's
  added assignments, temporary reads, integer conversions and pointer
  expressions, never are, still runs last), at every level
  but `-O0`. Its proofs are the schedule's (`schedule_correct`,
  `Proof/Opt/Schedule.lean`; `schedule_x64Keeps`,
  `Proof/Opt/X64Schedule.lean`), which import promotion's, which in
  turn use the chain after the middle end; so the executable schedule
  is its own module apart from the framework (`Compile/Opt/Pass.lean`),
  the header facts of the passes' output that chain uses
  (`Proof/Opt/Post.lean`: `header_runFunc_middle` and the `postFunc`
  lemmas from it) come from `schedule_header`, proved from the passes'
  definitions (`Proof/Opt/Pass.lean`), and the schedule's instances of
  `Pre`, references and x86-64's checks (`pre_middleAt`,
  `refs_middleAt`, `middleAt_x64`), which emission's totality and the
  composition use, live with the schedule's proofs. The selection's two searches (the flow states and
  the claims) terminate by well-founded recursion with no fuel (PLAN.md,
  *No fuel and no iteration caps*): each flow round is met with the
  states before it, so the states only fall and the sum of their
  masks' values is the measure, and the claims only shrink, their
  number the measure. Each claims iteration starts the flow from the
  states before it (fewer claims give lower states) and runs claims
  rounds in those states to stability (`claimFix`) before solving
  again, and a function with no candidate skips the search (for the
  compile-time cap, section 5); `selOk` checks the result whatever it
  is, in a bounded number of non-iterative walks (the block index and
  definition keys, the occurrences, then each block body's claim and
  flow transfer). M3-b's standalone checker (`promotable`, which the pass does
  not run) solves its own flow analysis, `Opt.flowSolve`, the same way,
  its measure the number of set facts, and `flowOk` checks that. Tests: the pass tests'
  rosters (`Proof/Opt/PassTests.lean`, a loop whose locals promote and
  reach a fixpoint in one run), the driver's outcome rows and
  `opt-timer`'s stages (tests/run.sh), a write of a constant whose
  added conversion folding folds (`Proof/Opt/PassTests.lean`), and
  tests/run.sh's middle-end outcome section (`prom_loads`: by the
  current emitter's slot-access sequence, with every other memory
  operand of the function either a callee-saved register's save or
  matching reload, the stack probe, or a `(%rip)` address, a loop
  function writes the first slot it writes, which the emitter's
  parameter stores make its parameter's, once and two others twice
  each at every level, and reads exactly those three slots at `-O0`
  and at every other level only the parameter's, with the same zero-, one- and many-trip results). That
  test reads the emitter's output shape, so any change to the
  emitter's slot-access shape must update it. The rewrite keeps the position
  table in step (`rwPosWith`: an added `set` takes its write's
  position).
  M3-d (parameter slots; the ruling of 2026-12-25, option (a)): a
  parameter's slot is promoted as M3-c promotes a local, with one
  added load (the prologue): the rewrite puts it first in the entry
  block's body, a plain load of the slot at the candidate's type, at the
  slot's declared alignment, into the candidate's temporary (`promT`),
  with no position (code no source construct gives, `IR/Pos.lean`), and
  the selection makes no parameter candidate when the entry block has a
  predecessor (lowering gives it none), so the prologue runs once, at
  the activation's start, and the entry's state is the selection's
  seed (`entrySt`), nor of a slot no instruction or terminator of the
  function references (`funcRefs`), so the prologue's load adds no
  reference to the function's (the pass's contract); the flow takes the binding as a write of the slot
  made before the entry, and every write is kept, as in M3-c. The prologue's load
  is one the source does not make, so it must be effect-free and must
  not fail wherever the source runs, and its value must be what every
  later source load of the slot reads until a write. Pointer parameters
  are left out of M3-d-1 and M3-d-2. Every candidate's accesses are at
  its access type, and a parameter candidate's is its binding's IR
  type, an integer type, so every access is at the binding's chunk; a C
  `_Bool` lowers to the IR type `.int .b8 false`, which decodes as any
  integer of that width, and the C intake refuses definitions with
  `_Bool` parameters. For an integer or enumeration parameter the proof
  sketch is:
  1. The slot's bytes at entry are `encode (chunkOf t) v` for the
     argument `v` (`BindParams`, through `Mem.Initialise`; with the
     parameters' slots distinct, `Cfg.FuncOk`'s `paramsNodup`, the
     first binding of the slot is its only one), and `v` is `.int`.
     Every entry into a function of a `Cfg` program is one of two
     steps: an internal call (`CallStep.internal`), which refuses an
     indeterminate argument (`¬ v.Indet`), and a call from the
     environment (`Step.callIn`: a callback, and the open program's
     first call, into `main`), which converts each argument by
     `OfAbi`, whose cases give no indeterminate value (the closed C
     semantics' own start, `CStep.boot`, gives `main` an integer
     `argc` and a pointer `argv`; there is no thread start in `Cfg`).
     The named arguments bound are those after the hidden result
     pointer (`slotArgs`); for a variadic function `VaEntry` puts the
     rest in two fresh blocks after the binding, leaving the
     parameters' slots as they are. At an integer chunk `encode`
     accepts an integer, `.undef` and a `.mixed` value of the chunk's
     size (whose bytes may be pointer fragments); the arguments'
     determinacy rules out the last two, so the bytes are an integer's,
     with no fragment and no `.undef`.
  2. On such bytes the load is effect-free: `Mem.commit` changes only
     an ambiguous pointer (the slot's address is `.blk`), and
     `Decode`'s `int` case runs `ExposeFrags`, which on bytes with no
     fragment is the identity (`ExposeFrags.other` throughout), with
     `intBytes` defined, so the memory after the load is the memory
     before and the value is `.int (intOfBytes s ints)`, a function of
     the bytes. A `char` load (`Mem.LoadV`) has no pick on them, as no
     byte is `.undef` (`param_load`, `param_loadV`).
  3. The load has a step: the slot's expression evaluates to its
     instance in the activation's slot map that `BindParams` built, live
     from the binding until the activation returns (no `alloc` or
     `free` of the body names a parameter candidate's slot; the
     selection refuses one that does); the access is of the slot's
     full size at a positive alignment dividing the declaration's
     (M3-b's access rule, at the binding's chunk), and its `LoadOk`
     (`NoVolHit` for a `plain` or `char` load) holds, the slot's type
     not being volatile.
  4. Until a write of the slot, its bytes are unchanged, so every
     source load of it reads the prologue's value by 2; after a write,
     M3-c's claims and flow apply unchanged. That the bytes stay
     unchanged is M3-c's startup, ownership and privacy invariant,
     applied to the parameter's slot, and its occurrence rule, which
     the selection states for parameters explicitly: a parameter whose
     slot has a surviving IR occurrence other than a candidate's load,
     store or initialisation (its address passed out, stored or
     compared, say) is not a candidate (tested: the selection makes no
     candidate of an `int` parameter whose address is passed to a
     call).
  The added load needs no new `Opt.Start` field and no premise: its
  facts come from `BindParams` and the two entry steps, and the later
  loads' from M3-c's invariant. If a later entry path admits an
  indeterminate integer argument, the parameter falls back to option
  (b): before the prologue's load is admitted, a fact derived from
  `BindParams` and the value classes must establish the binding's
  determinacy, or the candidate is excluded (a `char` load of `.undef`
  bytes picks, changing the memory); option (c), an escape in the raw
  program's link, is not taken.
  The parts: M3-d-1 (`Compile/Opt/PromoteSel.lean`'s `parOk`, `entrySt`
  and the flag `pm` of `selOk`, `select` and `selection`, off in the
  pass; `Proof/Opt/PromoteSel.lean`'s `cand_specP`, `proj_entrySt` and
  `flow_specP`, with `cand_spec` and `flow_spec` their forms without
  parameters, `cand_par_false`; `Proof/Opt/PromoteParam.lean`'s value
  facts of points 1 and 2) is the selection: a parameter candidate
  (`Cand.par`) has its bits set at the entry, so each of its loads where
  the checked state still has `set` and `det` is replaceable; M3-d-2 is
  the prologue's rewrite, the selection's refusal of parameter
  candidates when the entry block has a predecessor, and the proof of
  points 1 to 4 with the simulation. The pass's selection takes `pm`
  from a constant, `parPm`, false until M3-d-3. The invariant, the
  structural fields of `Pass.Correct` and x86-64's checks
  (`Proof/Opt/PromoteX64.lean`) are proved without unfolding it, so
  they hold for both values, and after M3-d-2b the simulation and the
  refinement field too. M3-d-2 is in two parts:
  M3-d-2a is the rewrite, the selection's refusals, the invariant and
  the pass's contract, with the simulation still taking `parPm`'s value
  from one transitional lemma (`Proof/Opt/PromoteMatch.lean`'s
  `parPm_eq`), so no prologue is emitted; M3-d-2b is the chain
  simulation below, which removes that lemma. A kernel check
  (`tests/lean/ParPmTests.lean`) replays the constants depending on
  `parPm` (a syntactic dependency closure; unsafe and partial ones are
  not replayed) with `parPm` an axiom and `parPm_eq` the only fact about
  it, and checks that named facts of the invariant, of the contract's
  structural fields and of x86-64's checks do not depend on `parPm_eq`. In
  the simulation, the raw steps of an internal call or of a call-in from
  the environment (a callback, or the top-level entry from an empty
  stack, whose event is the call-in's step) into a function running the
  rewrite are the call's step and then the callee's prologue, silent steps each with one outcome (the one-step
  lookahead of a certified write generalised to a chain of them), and
  the tracking gives the callee's candidate temporaries the prologue's
  values; the invariant's privacy, instance and ownership facts gain
  the binding's case (a fresh block, initialised with a value that
  cannot refer to it). M3-d-3 sets `parPm`, deletes the kernel check
  (whose purpose ends there), adds the end-to-end test, and is
  measured; the pass's test of a change (fewer ordinary loads)
  counts the prologue's, so M3-d-3 also revisits it.
* **M4**: operand stability for substitution; no slot address or
  floating temporary substituted.
* **M5**: the executable-edge closure and per-edge values; witnesses
  for foreign imports, closed under their edges; `LocalSim` and its
  generic lifting over mixed units (section 2.3).
* **M6**: pointer instructions excluded until shown repeatable.
* **M7**: operands certified defined and operators total at the
  preheader; induction variables only on direct slot or symbol bases,
  one live instance per loop, indices that do not wrap.
* **M8**: only direct `.slot s` stores.
* **M9**: fresh temporaries and slots, bound and freed as the call
  did; slot references following the remapping, symbol and call
  obligations unit-wide (section 2.1); no inlining of non-void
  callees that can fall off the end or of functions with address-taken
  labels.
* **B4**: 64-bit division by constants needs a new high-half `Mx`
  multiply, whose emission is proved inside `Emit.correct`.
* **B7**: the caller's live objects stay alive (C17 6.2.4p6, p7 for
  VLAs) and at
  constant addresses (6.2.4p2).
* **Exit workloads** (section 4.2): Lua's GNU labels as values (in the
  frontend since lean-c-frontend#283; their semantics, #565; and a `Cfg` model of indirect successors before any
  pass runs on such a function), its `-Wl,-E` dynamic exports, and its
  `_setjmp`/`_longjmp` coroutines (outside the theorem, documented; no
  pass in a function that calls a returns-twice function);
  `bg-fannkuchredux`'s VLA (refused as `profile.vla`, the `vla`
  unblocker). How the exit builds'
  outcome reports are collected without changing the benchmark's
  recorded flags is deferred to the exit work's PR.

## 4. Measurement

### 4.1 What can be measured now

`lean-cc` compiles none of the thirteen protocol workloads today. The
software tracker lists their blockers: string literals, `void *`
conversions, variadic definitions, floats, aggregates as values,
function pointers, further function forms, VLAs (the two Benchmarks Game
programs that need them, milestone 9), atomics (SQLite), `volatile` and
attributes (Lua), and the intake's name and bound restrictions. So each
optimisation is measured on:

1. **The micro suite** (PR 1, `bench/micro/`, this repository's own
   sources, Apache-2.0). These are the six kinds of program of section 3.1
   (the checked-in sources are new ones of the same kinds, not the ones
   section 3.1 measured; their baseline is docs/OPTIMISATIONS.md's),
   written inside the current intake: integers, pointers, one-dimensional
   global arrays, loops, `switch`, calls, and output through `putchar`.
   Each is built with `lean-cc -O0`, `lean-cc -O1` (the default
   levels; `--levels` chooses them), `gcc -O0` and `gcc -O1`. Each resulting executable must exit successfully and reproduce
   the `gcc -O0` executable's output before its measurements count. A script reports,
   per program, `perf stat` instructions and cycles (user space), the
   median wall time of five runs after a warm-up run (five by default;
   `--reps N` sets the count), and `.text` bytes. **Instruction counts are the primary
   local metric**: they barely depend on the host's load, which on the
   shared development host is 40 to 300 on 192 CPUs. Wall times there are
   indicative only, and so labelled. The suite grows with the intake,
   each new slice adding programs that exercise it. It is not part of
   the benchmark protocol and gets no target.
2. **The test corpus** (`scripts/codegen-baseline.sh`, SSA.md 9): `.text`
   bytes, `compileUnit` time and the whole invocation's wall time
   (`wall_ns`) per file, with the base and PR builds of
   `lean-cc` run from
   one directory on the corpus pinned at `8460710b`, by the convention of
   milestone 7's recorded comparisons (docs/BENCHMARKS.md). The script runs at the driver's
   default level, `-O0`, unless given one: PR 1a added `--level L`
   (default `O0`), and each pass's row is measured at `-O1` (initially;
   diverging levels, section 3.3).
   PR 1's row for turning `Rules.opt` off at
   `-O0` (F3) is measured at `-O0`. Each code-changing enablement adds a
   row to that table.
3. **The register-allocation corpus** (`tests/regalloc-corpus.sh`):
   colours and spills, for the back-end items (section 3.3, B3 and B6).
   Its totals (since PR 2b-i, of each level's own code) are the slots
   under `spillAll` before allocation, the distinct registers, the
   colours after allocation, and the emitted functions' spill slots under
   the actual placement (`place`).
4. **Generated programs** (`tests/difftest/gen_slice.py`): differential
   testing of exit status and output on the difftest seeds at `-O1` (initially, as above) (PLAN.md, *Testing* item
   1), and compile time on the largest functions, for the speed budget
   (section 5).

### 4.2 The protocol workloads

As each protocol workload enters the intake, its `lean-cc -O1` ratio
against `gcc -O1` is measured on the pinned instance under the protocol
(docs/BENCHMARKS.md, *Running*: target mode, five runs, the idle rule of
load at most 1 at the start and 2 at the end) and reported informally,
without `--targets`. The tracker shows it. When an admitted workload, or
the suite's geometric mean, misses a target, the workloads are profiled
(PLAN.md, *Optimisations*), and the profiles inform the order of the
remaining repertoire; the micro suite guides the initial order. From the blocker lists, the
first candidates are the Embench workloads and `bg-fannkuchredux`,
which wait for further language slices.

**When the targets can first be evaluated.** `compare.py --targets`
needs every workload accounted for to give a verdict, and an accepted
timed record (output status `ok` or `recorded`) for every workload for
the verdict to pass: an excluded
workload fails the "no exclusions" target (docs/BENCHMARKS.md). The
runtime checks are computed over the measured workloads only, so they
can print `PASS` while the full verdict fails. So a failing verdict is
available earlier, and the full verdict, with the 1.15×
geometric-mean target, the 2× worst-workload target and the
compile-time target, can first pass when the last workload builds and
runs. That needs the rest of
milestone 4's language slices (strings, `void *` and pointer
conversions, varargs, floats, aggregates, function pointers, further
function forms, `volatile`, attributes, GNU extensions), and milestone
9's VLAs (`bg-fannkuchredux`, `bg-spectralnorm`) and atomics (SQLite).
The compile-time target needs `sqlite3.c`, which needs nearly the same
set. Some workloads have further prerequisites beyond the language
slices (Lua's, for example); they are deferred to the slices that admit
those workloads (section 3.3). The verdict and the tracker's ratios
also need `gcc -O1` references, and the size report `gcc -Os` ones,
whose recorded inputs and host match the candidate's; they are
remeasured on the pinned instance when they do not.

**The code-size target is checked separately.** Milestone 8 runs until
the performance, code-size and compile-time targets are met (PLAN.md,
milestone 8), but `compare.py --targets` prints the code-size check's
`FAIL` without failing its exit status, because PLAN.md's *Testing* item 9 calls it
a soft target. The verdict's `lean-cc` builds must also satisfy the zero-fallback
rule (section 6); how their outcome reports are collected without
changing the benchmark's recorded flags is deferred to the exit work's
PR (section 3.3). So milestone 8's exit needs, besides a passing
verdict, `compare.py`'s soft check on the same protocol results to hold:
`total loadable size geomean <= 1.25`, the unrounded geometric mean of
the ratios of `size.exe.load_memsz`, candidate over `gcc -O1`, over the
workloads' size records, one per distinct build (`build_id`;
CoreMark's validation build is not one), and evidence that each `lean-cc` exit executable passed the
linked-image check (evidence collection deferred to the exit PR), with every
timed workload's output check, for the `gcc -O1` reference and the
candidate alike, against the same independently established expected
output (not a `recorded` status from the candidate's own run;
CoreMark's validation build keeps its seed-validation check). The exit
report also gives `.text`, the
read-only tables and the total loadable size against both `gcc -O1` and
`gcc -Os`, as PLAN.md's *Testing* item 9 asks; the threshold is against
`gcc -O1` only. That check is mandatory while PLAN.md is
unchanged. Waiving it would be a change to milestone 8's exit criterion,
which only an amendment to PLAN.md can make.

So milestone 8 is not closed by its own PRs alone: its exit criterion
can first be met after milestone 9's VLA and atomics slices. Its passes
land independently as their prerequisites allow, each with its measured
benefit on what compiles.
Section 9, question 1, records how this is decided (milestone 8 stays open until that verdict).

## 5. The compile-time budget

The target is at most 3× `gcc -O1` on `sqlite3.c` (PLAN.md, *Testing*
item 9). `gcc -O1` takes 7.74 s there on the pinned machine
(docs/BENCHMARKS.md, *Sample results*), so `lean-cc -O1` has **about 23.2 s** (the criterion is the 3× ratio),
measured from source to object.

What the existing pipeline already uses, measured locally and
**non-protocol** on five generated programs (`gen_slice.py`, seeds 1–5,
`+loops,+switch,+goto`, 14–22 KB each):

* a start-up proxy of 1.7 s (`lean-cc --version`, which also queries
  the host `gcc`), about 0.22× of
  `gcc -O1`'s 7.74 s on `sqlite3.c`, and about 7 % of the 23.2 s budget;
* the frontend, `compileUnit` and the assembler together at 2.0–2.7× the
  time of `gcc -O1 -c` (whose own start-up is 0.01 s), with `compileUnit`
  at about 4 µs per byte of source.

If that ratio carries over to `sqlite3.c` (2.5× plus 0.22×), the passes
and validators have about 10 % of the base pipeline's time, under 3 % at
the upper extrapolation. The provisional local budget below is
recomputed when `sqlite3.c` compiles:

* **All passes together** (analyses, transformations and validators) add
  at most 20 % to the whole `-O0` invocation's time (frontend,
  `compileUnit`, assembler) on the test corpus and on the generated
  programs. This is measured as the change in the whole invocation, not
  the passes alone: a pass that shrinks the code makes selection,
  allocation, rendering and assembly cheaper (live-entry zeroing,
  SSA.md PR 6b, cut `compileUnit` by 20 %), and the net figure is the
  one the target sees.
* **Each pass** adds at most 5 % net. The caps are calculated as
  docs/OPTIMISATIONS.md, *Compile-time caps*, says (since PR 1a), from
  the per-file timings `scripts/codegen-baseline.sh` gives; the script
  does not judge them, and its exit status says nothing about a cap (PR
  1b-ii-b added the calculator that does, `scripts/compile_caps.py`,
  section 3.3).
  That its validator take no longer
  than the transformation it checks is a design preference, not a gate,
  since validators are not timed separately.
* **Complexity**: every checker is one pass over the function and its
  certificate, linear in their size up to set operations, with no
  iteration. Every iterative analysis is a worklist over a lattice of
  bounded height, with the bound stated in its PR. A stress test of large
  generated functions (deep loop nests, many live temporaries, as SSA.md
  3.4 tested construction) and of units with many small functions
  records each pass's growth.
* **Peak memory**: PLAN.md asks for peak memory to be measured from the
  first milestone. Every enablement PR reports peak resident memory
  (`/usr/bin/time -v`) of the test corpus and of the generated programs
  at `-O1` (initially, as above), before and after, next to the times. This is measurement,
  not a gate: a large increase is reported and discussed in the PR.
* **Per pass, reported**: `opt-timer` (section 2.3) reports each pass's
  and each back-end stage's time on a unit, in runs separate from the timed compiles, and is run
  on `sqlite3.c` alongside the protocol once `sqlite3.c` compiles.
  `lean-cc --time-report` keeps reporting its aggregate `compileUnit`
  interval (all of `CUnit.emitText`, lowering and rendering included) as
  today, plus the outcome counts; stage attribution is `opt-timer`'s.

When `sqlite3.c` first compiles, the budget is recomputed from its
measured base pipeline on the pinned machine. If the base already
exceeds 3×, the remedy is in the base pipeline (the start-up, the
frontend, the quadratic steps SSA.md 3.4 lists), and no pass is
removed to pay for it without a measurement.

## 6. Obligations that cut across the passes

* **Zero fallbacks** (PLAN.md, *Testing* item 7). The driver defaults to
  `-O0` (F3), and the existing intake and differential tests run
  `lean-cc` without a level, so at that level no optional pass runs and a count of
  zero would prove nothing. PR 1 therefore puts an `-O1` run and the
  report check in the shared harnesses, through one helper that every
  harness calls (so new areas are covered by default), not in
  `tests/run.sh` alone: `tests/run.sh`'s accepted-intake loop (its `-c`
  and GCC link path), the differential driver, the ABI harness, the
  external-corpus scripts, the build-system and image-check tests
  (including their explicit-source replays, which pass the build's
  level) and the corpus script. So the nightly workflow's direct
  invocations are covered as well. They fail
  unless every unit's report has a record for every pass of the level,
  each pass's three counts sum to the number of functions it was
  scheduled to process in that unit (so a pass skipped on some functions
  is caught, not only one that did not run at all), and the fallback
  count of every pass is zero. An optimiser internal error (F6) leaves
  the failed unit with no outcome record, even where a partial report of
  other units exists, and is classified as a failure first, before any
  expected-refusal or reference-rejects handling. The milestone exit
  builds are checked the same way. "No change" decisions are counted separately and are not
  failures. A pass whose analysis always found nothing would pass that
  check, so every enablement has a positive observation that fails
  unless it fires (section 3.3). That observation, with the corpus counts of `changed`, is evidence
  that the analysis fires and a measurement that can reveal regressions.
* **Concurrency (milestone 10).** Every enabled optimisation owes PLAN.md's
  concurrent preservation (milestone 10); section 3.2's column names only
  obligations beyond that (`none` is not an exemption), and milestone 10
  decides their discharge and disposition.
* **Volatile.** No pass changes the volatile accesses an execution
  performs or their order (PLAN.md, *Volatile accesses*); the volatile
  slice states the obligation in detail. Peepholes and every other pass
  over `Mx` code treat a volatile instruction (`Mx.Instr.vload`,
  `vstore`) as opaque: none is fused into another instruction's memory
  operand, merged with another access, removed, duplicated or moved
  across another memory access. Selection emits each by its fixed rule,
  outside the table that optional rules match. `SelectTests` checks
  selection's part: no fusion (`vol_no_fusion`), no merging or dropping
  (`vol_not_merged`, `vol_not_merged_block`), and no move across an
  ordinary store (`vol_ordered`); a future `Mx` pass owes its own.
* **Debug information (milestone 11).** A pass that moves or removes
  where a variable's value lives records it in its PR (PLAN.md, *Testing*
  item 5); milestone 11 designs the mapping.
* **Source positions (milestone 11, D1b1).** A `Cfg.Func` carries the
  presumed positions of its code, `pos`, a table by block label with one
  entry per instruction of a body, index by index, and one for the
  terminator (`VerifiedCC/IR/Pos.lean`; no semantics reads it). A pass
  keeps the positions in step with its code, by label and index: a kept
  instruction or terminator keeps its position, an added one takes the
  position of the instruction or terminator it replaces or derives from (or none, for
  code no source construct gives), a removed one takes its position with
  it, reordered instructions take theirs with them, an added block has
  its own entry or none, and a deleted block loses its entry. So a pass
  that rewrites instructions in place, keeping every block's label and
  its instructions' order (M1's `mapFunc`), keeps the table as it is
  (`{ f with blocks := ... }`). `Cfg.Func.posAligned` checks the shape;
  `VerifiedCC/Compile/PosCorpusTests.lean` checks it on the schedule's
  result over the intake's accepted programs that have no preprocessing
  directive, and that the printed assembly does not change with the
  positions erased or scrambled.
* **Interposition.** Only definitions known to bind locally are inlined
  or assumed (M9). No pass assumes anything about a foreign function
  beyond its contract.
* **Reproducibility** (F8).
* **Stack bound (milestone 9).** Milestone 9's stack-bound certificate
  covers the optimised code (PLAN.md); milestone 9 states how.
* **Cross-repository.** B2 needs the asm library to express and print a
  forced-near branch (section 3.3), requested upstream under PLAN.md's
  cross-repository process, and first the coordinated move of the asm
  library and the frontend to their `main`, which #294's docs/TOOLCHAIN.md
  update records (a separate `TRUSTED` PR, since both change interfaces the
  specification uses); B2 does not repin the asm library alone. Lua's labels as values, the one workload
  prerequisite in another repository, are in the frontend since
  lean-c-frontend#283. PR 1 changes the AST record format
  that `verified_extern` consumes; the handoff is tracked in #412. No other item needs a change in another
  repository.

## 7. Recording

`docs/OPTIMISATIONS.md` has one row per new optimisation (S1 keeps
#292's grouped historical measurement): where it lives,
its PR, its expected benefit (written before implementation, from this
design or the PR's own estimate) and its measured benefit (instructions,
time and `.text` on the micro suite, and the corpus row, with the commit
and host). Once workloads compile, it also records the protocol ratios. A
measured benefit that turns out negative is recorded too. The
enablement rule's principle: each enablement declares its deciding
metric before it is measured, a discretionary optimisation is enabled
only on a positive result on it within the compile-time caps of
section 5 (the local enablement gate; the milestone targets are the
exit gate, section 4.2, not a condition of each enablement). For an
enablement whose declared metric is the instruction count, the micro
suite's instruction verdict is PR 1's measurement script's (section
3.3); the caps are computed per set as section 5 describes, not from the
corpus script's exit status. A negative
optimisation stays disabled until it pays for itself: a pass stays out
of the pass list, an optional rule out of the level's rules, an optional
stage mode (B3, B6, B7) off at the levels it was measured for, and a baseline sequence
change (B2, B5) is not merged.

## 8. The pull requests, in dependency order

Two tracks, which can proceed in parallel. Within a track the order is
the dependency order. M-track PRs touch, for example, `Compile/Opt/*`,
`Proof/Opt/*`, `Compile/Pipeline.lean` and `Main/*`; B-track PRs
`Backend/X64/*` and `Proof/Emit/*`, `Proof/Select/*` or (B6)
`Proof/Alloc/*`. B3 crosses into the middle end.

0. **This design** (`docs/design/OPT.md`, `docs/OPTIMISATIONS.md`,
   `docs/SOURCES.md`). No compiler change.
1. **The framework and constant folding (M1).** `OptLevel` and
   `Opts.optLevel` (VerifiedCCSpec, no statement text), with the driver
   setting it from `Codegen.optLevel`. `Compile.middleAt o`, `Opt.Pass`
   with mixed-level application, `Opt.run` and its composition lemmas,
   `Opt.Refs`, `Opt.Start`, `Opt.TEq`, and the slot discipline with its
   checker and `SlotDisc → FreshAllocs'`. The new link in
   `Main/Compose.lean` and the generalised `middle` lemmas. Selection per unit
   (`Select.correct_per`), with the tiler's optional rules off at
   `O0`. The level in the unit record and its replay, the level in the
   AST record's identity with its version bump, the driver
   test that distinguishes levels, the audit equations, the outcome
   counts, `opt-timer`, and the `-O1` test runs that check the counts. The micro suite and its
   script. Then M1 with its tests and its measured row. PR 1 lands in
   three parts (2026-12-17; first planned as two, the framework and M1):
   1a the level, with selection per unit, the records, the audit
   equations and the micro suite; 1b the framework, with an empty pass
   list; 1c M1. 1b lands in two parts (2026-12-19, the split its plan
   allowed): 1b-i the pass type and the empty schedule in the pipeline,
   the outcome counts and `--time-report`'s `outcomes`, `Opt.Refines` and
   its composition, the contract (`Opt.Pass.Correct`, with `Pre` without
   its slot discipline), `Opt.run_refines`, `X64Keeps`, `opt-timer` and
   the tests of the counts; 1b-ii the slot discipline (section 2.2) and
   `Pre.slots`, the link of `Main/Compose.lean` over `Opt.run_refines`
   for any schedule, the model-only classification, `Opt.BSim` and
   `Opt.MxBSim`, `Opt.TEq`, the witness plan's computation and check, and
   the compile-time cap calculator. 1b-ii lands in three parts
   (2026-12-19): 1b-ii-a the slot discipline, `Pre.slots` and the
   Theorem 2 chain over `Opt.run_refines` for any schedule; 1b-ii-b the
   model-only classification, `Opt.BSim`, `Opt.MxBSim`, `Opt.TEq`, the
   witness plan and the cap calculator; 1b-ii-c (issue #770) totality
   for any schedule (section 2.4). 1b-ii-b and 1b-ii-c land, in either
   order, before 1c. Status (2026-12-20): 1a (#424), 1b-i (#713),
   1b-ii-a (#793), 1b-ii-b (#802), 1b-ii-c (#858, issue #770) and 1c (#863,
   constant folding, section 3.3, *M1*) have landed. 1a changes no `-O1` generated code before the unit note (the macros do not depend on the level,
   F2), but it does change
   `-O0` code, by turning `Rules.opt` off there (F3); that change has its
   own measured row. The base line of `docs/OPTIMISATIONS.md` predated
   #292 (the table at `892236cc0`, kept as historical), so PR 1a
   re-measured it on `8a10ad341`, the merge base of its measured revision `dce4b4aa9`, after #292, before
   M1's row.
2. **Identity conversions (B1)** (2a) and **compare-and-branch (B3)**
   (2b), after 1. 2b lands in two parts (2026-12-24): 2b-i the
   selection case and its mode, with the register-allocation corpus at
   each level (#1546); 2b-ii the `Cfg` pass that substitutes the
   comparison into its branch (section 3.3, *B3*).
3. **SSA of the non-floating temporaries (M2)**, after 1.
4. **Direct branches (B2)**, after its cross-repository change (section
   6).
5. **Slot promotion (M3)**, after 3.
6. **Dead code elimination (M4b)** and **forward substitution (M4a)**,
   after 1.
7. **SCCP (M5)**, after 3.
8. **Strength reduction (B4a–c)**.
9. **Operands in place (B5)**, after 4.
10. **Value numbering (M6)**, after 3 and 7 (M5's validated-pass framework).
11. **LICM (M7a)** and **induction-variable simplification (M7b)**, after
    3 and 7.
12. **Allocation improvements (B6a–c)**.
13. **Dead stores (M8)**, after 5.
14. **Inlining (M9)**.
15. **Tail calls (B7)**. Then section 3.2's later items, each measured
    before it is committed to.

Each PR's own split, and any dependency beyond these, is the PR's
(section 3.3). Landing order is not run order: `Opt.run` runs the
passes in one global order chosen for the code (inlining before the
passes that benefit from it, for instance), which each PR that adds a
pass states, with the order its estimate assumes.

Every optimisation has its own enablement, with its own before and
after measurement against the pipeline without it, so that a regression
in one cannot hide behind a gain in another. A PR that carries several
(M4a and M4b, B4a–c, M7a and M7b, B6a–c) measures each separately by
enabling them one at a time; the final split is the owning PR's. Where
a change's estimate assumes another (B3 after B2) or several are
enabled together, the change is also measured against the intended
combined pipeline without it, and that comparison decides its
disablement (section 7). A first enablement is decided on the pipeline
of the day (B1 and B3 before B2 if B2 has yet to land; M5 with M3 if M3 has landed, and
without it otherwise); the later PR it depends on or interacts with
(B2, M3, M9) remeasures it in the combined pipeline, and it stays enabled
only if it passes the same gate there.
A PR ordered after one whose change was declined at its gate (B5 after
B2, M8 after M3) proceeds on the pipeline that ships and is measured
there.

Each optimisation enablement records its expected benefit in
`docs/OPTIMISATIONS.md` before implementation (section 7) and its
measured benefit before it merges, with the corpus row in
docs/BENCHMARKS.md. A PR whose measured benefit is negative does not
enable its optimisation (section 7).

## 9. Decided questions

1. **Milestone 8's exit criterion** (decided 2026-12-18 by Kim, option
   (a), ledger 84). Milestone 8 cannot close until the last workload
   builds, runs and passes an independent output check, that is until
   milestone 9's VLA and atomics slices and the workloads' further
   prerequisites (sections 3.3, 4.2). So milestone 8 stays open, its PRs
   landing alongside milestones 4 and 9. It closes on the first passing
   protocol verdict that meets section 4.2: total loadable size geometric
   mean at most 1.25 against gcc -O1, zero fallbacks, linked-image-check
   evidence for the `lean-cc` images, and the reference and candidate
   checked against the same independently established expected outputs.
   A failing verdict may come earlier. PLAN.md is unchanged. (The options
   not taken: a dated PLAN.md note giving an interim exit on the
   workloads that compile, or reordering milestones 8 and 9.)

## 10. Left out, deliberately

* Removing unused slots and splitting aggregate slots above the bridge
  (M8's former items). Removing or splitting a slot changes the block
  table, so a pass above the bridge would have to keep what the `Cfg`
  semantics observes (section 2.3, *The relations*): the top-level
  caller's contract on the shared views, at the last return (or at startup
  before the first) and now (`Cfg.ContractOK`, with each shared block's extent and bytes,
  `Mem.sharedView`, `ShBlock`, `Mem.lastView`), the
  environment's operations and the returns' snapshots, and the
  observable outcomes that depend on placement, private objects'
  included: every outcome that a changed layout introduces needs an
  input witness (a comparison such as `s.a + 1 == s.b` of a private `struct { int
  a[1], b[1]; } s`, whose members a split places apart, and whether an
  allocation can be placed at all). The shared view's observations
  arise, for example, for a slot that is shared, and for a private slot
  whose pointer fragments reach shared bytes (a fragment copied into a
  shared byte, whose definedness and value `Mem.sharedView` shows, *The
  shared view* in docs/C-SEMANTICS.md).
  The source contracts are not checked at the `Cfg` level, so they are
  no obligation of such a pass. The work is deferred; a pass below the
  bridge has the flat trace and snapshot obligations instead
  (`Cfg.Flat.SnapAt`), and a C-semantics change to what contracts may
  see would be a trusted change and is not proposed.
* Profile-guided decisions: there is no profiling run in the build.
* Optimisations needing whole-program knowledge across translation units
  (link-time optimisation). Compilation is per unit and refinement is of
  the linked units (COMPILER-ARCH.md D1). No interprocedural assumption crosses a
  unit.
* Floating-point algebraic rewrites. The passes preserve the existing C
  floating-point profile (docs/C-SEMANTICS.md), and `-ffast-math` is
  refused (docs/DRIVER.md).
* Exploiting C17 6.3.2.1p2 (the read of an automatic object declared
  without an initializer and not assigned before the read, that could
  have been declared `register`: its address is never taken, and
  nothing such as `_Alignas` prevents the declaration). An ordinary load
  there can yield an indeterminate value (docs/C-SEMANTICS.md, *Bytes and
  the uninitialised-read rule*; volatile reads have their own rule), so no
  pass may treat the path that makes it as undefined on the strength of
  6.3.2.1p2 alone. Removing a read whose value is unused is still
  allowed where its refinement is proved (C17 5.1.2.3p4).
