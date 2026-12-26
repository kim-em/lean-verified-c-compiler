# SSA, the proved allocator and rule-based selection (milestone 7)

Status: **implemented; milestone 7 is complete.** Every pull request
of section 10 has landed, proved, and each pass is in the pipeline; the
*As implemented* notes record where the code departs from or refines
this design. The baseline measurement (section 9), a shell script and
its measured table, was a separate PR, #184. The refused signatures
that milestone 7 left in the coverage check (6.2; decision 41, PLAN.md,
*The compiler*) are gone: the floats slice emptied the list, the
floating operations in #692's S1 and a call's floating result and a
floating return in S2b2a, which removed it (6.2, *As implemented*).
What milestone 7 leaves open, and where each item now lives:

* floating temporaries are not renamed by construction (3.4), so a unit
  with a floating temporary defined twice (`SsaTests.floatTwice`), or
  whose definition does not dominate one of its reachable uses
  (`SsaTests.floatArm`), leaves construction outside `Cfg.Ssa` (a
  floating temporary with no definition is allowed);
  `Ssa.construct_ssa` is stated under
  `FloatSsa` for that reason. Selection takes floating block parameters
  since #692's S3a; `FloatSsa` stays until a later change renames
  floats (3.4). That was separate from emptying the refused list:
  the empty list did not make construction rename floats;
* local colouring of registers live over a single instruction, against
  the interference growth of per-function scratch registers: issue
  #262 (6.3, *As implemented*);
* that no scratch register is written twice in a whole function is
  tested, not proved (6.3, *As implemented*): what is proved is
  refinement (`Select.correct_with`);
* the work deliberately left out (section 11: live-range splitting,
  rematerialisation, caller-saved registers, iterated coalescing,
  cross-instruction selection such as folding a `ptrAdd` into an
  address, slot promotion): milestone 8, whose design is separate;
* the parameter placement is not minimal in general: an unreachable
  predecessor can keep a redundant parameter at a reachable join (3.1).
  That the **new** parameters are the minimal pruned placement for the
  renamed (non-floating) temporaries when every block is reachable and
  the graph is reducible is not proved
  and not scheduled: it stays a measured quality property (section 11;
  the tests count block parameters).

This design fixes where SSA form sits in
the pipeline, the SSA invariant and its checker, SSA construction and
destruction, the register allocator and its proof, instruction selection
from proved rules with its coverage check, how the new passes compose
with the existing simulation proofs, and the order of the pull requests.

It is designed from PLAN.md (*The compiler*, *Ground rules*, milestones 7
and 8), `docs/design/COMPILER-ARCH.md` (sections 3 and 6),
`docs/design/MEMORY-SPIKE.md` and the code of this repository. The
algorithms are textbook ones, from the sources recorded in
`docs/SOURCES.md`: Cytron et al. for the placement criterion, Braun et al.
for the removal of trivial parameters (recorded with this document),
Rastello and Bouchez Tichadou (eds.) for liveness, SSA destruction and
SSA-based register allocation, and Appel and Cooper and Torczon for
interference, colouring and tiling. No other compiler, verified compiler,
formal semantics or paper about a verified compiler was consulted.

**No trusted change.** Every pass here is compiler-side and untrusted. The
C semantics, the target lifting, the statements in
`VerifiedCCSpec/Correctness.lean` and the totality premises are
unchanged; the main theorems keep their statements and get new links in
the chain that proves them (section 8). If a later step finds that it
needs a trusted change, it stops and asks first.

Statements were marked *(to prove)* while not yet in Lean, each owed by
the PR named in section 10; every one has landed, and the marks now
name the PR that proved it (*proved, PR n*).

## 1. Where SSA sits in the pipeline

```
 Lc.Unit
   │  linearise                                    Compile/Linearise.lean
   ▼
 Cfg.Unit, temporaries mutable, no block parameters
   │  ssa         (construction, section 3)        Compile/Ssa.lean            new
   ▼
 Cfg.Unit in SSA form (Cfg.Ssa), block memory
   │   ┊ [milestone 8: SSA optimisations, Cfg → Cfg, proved on Cfg.lts]
   │  (memory bridge: same program, blocks → flat bytes)
   ▼
 Cfg.Unit, flat memory
   │  selectFor o (rules, section 6; per unit)     Backend/X64/Select*.lean
   ▼
 Mx.Unit: machine SSA (block parameters = Cfg's, one vreg per temporary)
   │  alloc       (section 5)                      Backend/X64/Regalloc.lean
   ▼
 Mx.Unit over colours (vreg k = colour k), still with block parameters
   │  destruct    (section 4)                      Backend/X64/Destruct.lean   new
   ▼
 Mx.Unit without block parameters
   │  emit o · (place m)   (place: colour → Loc, injective)
   ▼
 Obj
```

### Decisions

* **S1. SSA form is `Cfg` under an invariant, not a new language.** This
  was fixed in milestone 3 (COMPILER-ARCH.md, section 2 and 6): `Cfg`
  already has typed block parameters and edges whose arguments are
  transferred simultaneously, loop back edges included
  (`Cfg.Act.enter`, `Temps.setAll`, after every argument is evaluated).
  A block parameter is the φ-function of the textbooks; there is no φ
  instruction. SSA form is `Cfg.Ssa` (section 2), decided by a proved
  checker. Construction, the milestone-8 passes and the memory bridge
  share one syntax and one semantics.
* **S2. Construction runs on block memory, above the bridge.** The
  milestone-8 SSA passes need the C memory model (D3), so SSA form has to
  exist there. Construction itself touches only temporaries, so its proof
  is about `Cfg.lts` and relates equal memories (D2).
* **S3. SSA survives selection.** Selection maps each temporary to one
  virtual register and each block parameter to an `Mx` block parameter
  (COMPILER-ARCH.md 3.4), so the allocator sees machine SSA, and the
  full interference graph of its reachable part is chordal (section
  5.4). The graph the allocator actually colours omits copy pairs and
  need not be chordal (5.3), so on it dominance-order colouring stays a
  heuristic. Two things broke this, and section 5.4 removes both: the
  entry block's zeroing of every temporary (removed by PR 6b, which
  zeroes only the temporaries live at the entry), and tile scratch
  registers reused across tiles (removed by PR 7a, which numbers them
  per function). Floating temporaries are the exception: construction
  does not rename them (3.4), and selection maps each to one register,
  so a function with a floating temporary defined twice (floating
  loads and stores pass selection's checks) reaches the allocator
  outside machine SSA: `SsaTests.floatTwice` passes `checkLinearised`
  after construction, and selection gives its floating temporary's
  register two definitions. The C pipeline can do so too since #692's
  S3b turned the floats slice on: a conditional of floating type, as in
  `double f(int c, double a, double b) { return c ? a : b; }`, allocates
  one floating temporary before the branch and assigns that same
  temporary in each arm (`Compile/Lower.lean`, `.cond`).
  Chordality and the
  colouring's optimality then do not apply to it; the allocator's
  refinement proof (A3) does not need SSA.
* **S4. Destruction comes after allocation, on `Mx`.** The copies an
  edge needs depend on the colours: a parameter coloured like its
  argument needs no copy. So the parallel copies are sequentialised after
  colouring, on colours (section 4).
* **S5. The allocator is a renaming plus an injective placement.**
  Allocation substitutes a colour for every virtual register of a
  function (`Mx.Func.rename σ`) and is proved as an `Mx → Mx` refinement
  on `Mx`'s semantics (section 5). Emission then places the colours with
  an injective assignment, so `Assignment.Valid` stays as it is and
  emission's proof never reasons about liveness. The emission theorem
  holds for every `Assignment.Valid` assignment (section 5.6, PR 3,
  proved), so it covers `place` on colours. This replaces COMPILER-ARCH.md's plan of weakening
  `Assignment.Valid` to "distinct when simultaneously live" inside
  emission's Kraken-level proof: interference is reasoned about once, on
  `Mx`'s small register file of 64-bit values, not on Kraken states.
* **S6. Every pass is total and has no error branch.** None of the new
  passes can fail: each is a total function, and each is proved to
  establish what the next pass's proof assumes. The failure census
  (`docs/COMPLETENESS.md`) gains no row except where a pipeline check
  moves (section 8.3).

## 2. The SSA language and its semantics

**Syntax** is `Cfg`'s (`VerifiedCC/IR/Cfg.lean`): a function is a list of
labelled blocks, each with typed parameters (`List ATemp`), a body of
`Inst`s and a terminator whose edges carry argument expressions
(`List AExpr`). The arguments construction **adds** (one per new
parameter) are always temporaries. An existing argument is kept, only
rewritten (C4), so it is a temporary wherever the input's was:
selection's `ShapeExtra` asks for temporaries on a conditional
branch's edges, while an unconditional jump may pass any expression,
a constant say, to an existing block parameter, and still may after
construction.

**Semantics** is `Cfg.lts` (block memory) and `Cfg.flatLTS` (flat
memory), unchanged. The points that matter here:

* an edge evaluates all of its arguments in the source block's
  temporaries, then assigns the target's parameters at once
  (`Cfg.Take`, `Act.enter`), so a back edge may permute values;
* reading a temporary never fails: `Expr.eval` of `.temp x` is
  `some (ρ x)`, and a temporary that was never assigned holds `.undef`
  on block memory (`Temps.init`) and zero on flat memory. So passing a
  never-assigned temporary along an edge is defined, and means "the
  value is indeterminate on this path".

**The invariant `Cfg.Ssa f`** (new, `IR/Cfg/Ssa.lean`) is stated in terms
of the program's paths, independently of how a checker computes it
(PLAN.md, *SSA middle end*):

1. **Edge arity and types.** `Cfg.FuncOk f`: every edge has its target's
   arity, and the types match by construction (an argument is an
   `AExpr`, a parameter an `ATemp`; `EdgeOk` compares the type lists).
2. **One definition.** Every temporary has at most one *definition
   site*: a parameter of one block, the function's temp entry parameter
   (`Func.resParam`, assigned the first argument when the activation
   starts: a site at the entry, before every instruction), or the
   destination of one instruction (`set`, `load`, `ptrAdd`, `ptrCmp`,
   `ptrDiff`, `ptrToInt`, `intToPtr`, `ptrTruth`, the result of a
   `call`). A temporary with no definition site is *defined at the
   entry*, with the indeterminate value.
3. **Definitions dominate their uses, at the use site.** With
   `Cfg.Path f l₀ … lₙ` a path along the terminators' edges, a site `d`
   *dominates* a site `u` if every path from the entry block to `u`
   passes `d` before reaching `u`. Every use of a temporary is dominated
   by its definition site. The use site of an edge argument is the end
   of the *source* block (the argument is read there, before the
   transfer), not the target; the use site of a parameter's value is
   inside the target. Within a block, a definition dominates the
   instructions after it.
4. **Simultaneous transfer** is the semantics itself (above).

`Ssa.check f : Bool` decides it, with `Ssa.check_sound : Ssa.check f =
true → Cfg.Ssa f` *(proved, PR 5: `Cfg.Ssa.check_sound`, `IR/Cfg/Ssa.lean`)*. The
dominator sets are the greatest solution of the iterative data-flow
equations (`Dom(entry) = {entry}`, `Dom(b) = {b} ∪ ⋂ Dom(p)` over the
**reachable** predecessors `p`; Cooper and Torczon, *Engineering a
Compiler*, chapter 9; Appel, chapter 19), on the subgraph reachable
from the entry (an unreachable block is dominated by everything and its
uses are not checked, since no path reaches them). The checker does
not iterate the equations: it computes the sets from the definition,
`d ∈ Dom(b)` when `b = d` or `b` is not reachable from the entry
without passing `d` (one depth-first search per reachable label, 3.4),
which is the dominator relation itself, so the greatest solution.
Restricting to the reachable subgraph matters for an iteration, not for
the definition: with `entry → live` and `dead → live`, `dead`
unreachable (C17 allows it: a label reached only by a `goto` in dead
code), `Dom(live) = {entry, live}`, whereas an iteration that seeded an
unreachable block with `{dead}` (a least-style start, or one that
treats a block without predecessors as the entry) would give `Dom(live)
= {live}`, and a definition in `entry` used in `live` would be refused
though it dominates the use on every path. `SsaTests` has the case.
Soundness needs only that the sets satisfy `Dom(entry) ⊆ {entry}` and
`Dom(b) ⊆ {b} ∪ Dom(p)` for every edge from a reachable `p` to `b`,
which the check verifies: then, by induction on a path from the entry,
every label in `Dom(b)` lies on every path to `b`. Every solution
satisfies this, small ones too (`Dom(b) = {b}`), so soundness does not
depend on how the sets are computed (`checkWith_sound`). Completeness
does: for `entry → a → b` with a self-loop at `b`, `Dom(b) = {b}` is a
solution that omits `entry` and `a`, so the checker is complete only
because it computes the dominator relation, the greatest solution,
which tests check (`SsaTests`: the dominators of such a loop include
every block on the way to it).

Who relies on `Cfg.Ssa`: the milestone-8 SSA passes, each of which
states its proof against `Cfg.lts` under `Cfg.Ssa`. Neither construction
nor the allocator needs it for correctness (sections 3.3 and 5.5); the
allocator needs it only for the optimality of its colouring. A
milestone-8 pass obtains `Cfg.Ssa` from `ssa`'s output theorem,
`Ssa.construct_ssa` *(proved, PR 7c; 3.5)*, whose premise `FloatSsa`
asks that the input's floating temporaries already be in SSA form
(3.4). A pass whose input is not known to satisfy that runs `Ssa.check`
and, if the check fails, takes its explicit "no change" decision
(PLAN.md, *Verified optimisation*). That is a decision of the pass, not
a malformed certificate. Since M2 a pass that needs only the
non-floating temporaries in SSA form sets `needsSsa` and assumes
`Cfg.SsaInt` (docs/design/OPT.md, section 2.3), which the pipeline
proves, with no check; the full check is for a pass that needs
`Cfg.Ssa`.

## 3. Construction

### 3.1 The algorithm

`Ssa.func : Cfg.Func → Cfg.Func`, per function, in five steps. All of
them are ordinary total functions; the iterations terminate on explicit
measures.

1. **Liveness of the temporaries** of the input (section 7, the shared
   solver): `liveIn l`, the temporaries live at the start of block `l`'s
   body.
2. **Joins.** A block is a *join* if it has a number of predecessors
   other than one, or if following its unique predecessors from it
   comes back to it (a cycle of single-predecessor blocks, which can only
   be unreachable). If the entry block has a predecessor, a new entry
   block (a fresh label, no parameters) jumping to it is added first, so
   that the entry stays parameterless (`FuncOk.entry`) and the old entry
   becomes an ordinary block. The entry (which now has no predecessor)
   is never a join: it gets no new parameter, and a temporary live at
   its start reads version 0 (C5): the indeterminate value, or for the
   temp entry parameter the first argument, which the activation's start
   assigns it (an added entry passes version 0 into the old entry, a
   join if it has a back edge); a test
   covers a function whose first block returns an otherwise undefined
   temporary. Another covers the added entry: a `Cfg` function whose
   original entry has a live-in temporary updated on a back edge to it.
   The new entry stays parameterless and passes version 0, and the
   back edge passes the updated version. Every other join `l` gets one new parameter for
   every temporary in `liveIn l` that is not one of `l`'s own original
   parameters (an original parameter is already defined at the start of
   `l`, by its incoming arguments, and is renamed in step 3 like any
   other definition): the placement is *maximal over the joins and
   pruned by liveness*. It is a superset of Cytron et al.'s
   pruned placement, the iterated dominance frontier of the definition
   sites restricted to the live blocks (Cytron et al., sections 4 and
   5): every block of an iterated dominance frontier is a join.
3. **Renaming.** Every original temporary `x` of type `t` and index `i`
   gets *versions* `Temp t` of index `i + N·k` (`k ≥ 0`), where `N` is
   one more than the largest index in the function (of its blocks and of
   its temp entry parameter, which the blocks may not mention), so the
   original temporary of a version is its index modulo `N` and its type.
   Version `k = 0` is `x` itself. For a non-floating temporary no
   definition site of the output's body assigns it: it is the
   indeterminate value, or for the temp entry parameter the first
   argument, assigned when the activation starts; and every definition
   site of a non-floating temporary gets a fresh `k`. A floating
   temporary is not renamed: its sites keep version 0 (section 3.4). The
   renaming environment at the start of a block, `envIn l : ATemp →
   ATemp`, maps each temporary to its current version: at the entry,
   every `x` to version 0; at a join, every live-in `x` that is not an
   original parameter to its new parameter (the others to version 0);
   at a block with a unique predecessor, the predecessor's environment
   at its end (`envOut`). In every block, each original parameter `x`
   is a definition: it gets a fresh version, which is the output
   parameter in its place, and `envIn l x` is that version. The body is
   rewritten through the environment, each definition updating it. An
   edge from `l` to `c` passes the original arguments of `c`'s original
   parameters, rewritten from `envOut l`, followed by `envOut l x` for
   each new parameter of `c` for `x`.
4. **Removal of trivial parameters** (Braun et al., section 3.1, their
   `tryRemoveTrivialPhi`, here applied to a finished graph): a new
   parameter `p` of `c` is *trivial* if every edge into `c` passes either
   `p` itself or one other temporary `v`, **and at least one edge passes
   `v`**. A parameter with no incoming value, because `c` has no
   predecessor (an unreachable block whose `x` is live-in, step 2) or
   every edge passes `p` itself (a cycle of unreachable blocks), has no
   replacement and is **kept**: it is defined once, as a parameter, so
   the version invariant holds, and since no edge into `c` is taken, its
   value is never read. (Braun et al. use an undefined value there; the
   IR has none, and keeping the parameter needs no new construct.) The
   construction tests include both cases: a predecessor-free block that
   uses `x`, and a two-block unreachable cycle passing `x` round it. Substitute `v` for `p`
   everywhere and drop `p` from `c` and from its edges; repeat until no
   parameter is trivial. The measure is the number of new parameters.
   The algorithm treats edges from unreachable blocks like any other,
   so what it keeps is not, in general, minimal for SSA as `Cfg.Ssa`
   defines it, which asks for dominance on the reachable subgraph only.
   If `entry` assigns `x := 1` and jumps to `live`, and an unreachable
   `dead` assigns `x := 2` and also jumps to `live`, which returns `x`,
   then `entry`'s definition already dominates the return, so no
   parameter is needed; the algorithm keeps one for `x` at `live`,
   because the unreachable edge passes a different version. When every
   block is reachable and the graph is reducible, the **new** parameters
   are the minimal pruned placement for the renamed temporaries
   (floating temporaries are not renamed and get none, 3.4; the input's own block parameters
   are all kept, read or not, since the pass preserves them: a jump
   passing a constant to a parameter its target never reads keeps it), the one Cytron et al.'s algorithm computes;
   for an irreducible graph it may keep redundant parameters. Every
   parameter kept is correct (an unreachable edge is never taken), and
   the extra ones are only wasteful. Pruning unreachable blocks
   first is a later, separate cleanup, not part of this pass.
5. **Output**: the renamed blocks, with the new parameters, and the
   unchanged function header (`name`, `sig`, `slots`, `tables`, `params`).

Why this rather than Cytron et al.'s own algorithm, whose placement
criterion it reproduces: its correctness proof (section 3.3) is local and
needs no dominance theory. Cytron et al.'s renaming walks the dominator
tree and its proof of correctness is the theorem that a block outside the
iterated dominance frontier has one reaching definition on all of its
incoming edges, which needs dominators, dominance frontiers and their
relation to paths, all proved. Here that property is replaced by a
trivially established one (every join receives every live value on
every edge), and step 4 only ever substitutes equals for equals.

Cost: steps 2 and 3 are linear in the function's size times its live
temporaries; step 4 is quadratic in the worst case. The baseline
(section 9) tracks it.

### 3.2 What the construction gains now, and when

In the code the lowering produces today, a C local is a slot (memory),
not a temporary (D2: every automatic object stays a block until the
milestone-8 slot promotion). Temporaries hold the values of
subexpressions, and only a few are assigned on more than one path: the
results of `&&`, `||` and `?:`, assigned in both arms of an `ite`, and
the counter of the loop that zeroes the rest of a partly initialised
aggregate (C17 6.7.9p21). `Lower.zeroLoop` sets it to zero, and
`Lower.zeroBody` updates the same temporary on the back edge, so it is
already loop-carried and gets a parameter at the loop's head. PR 5's
SSA tests include such an aggregate (`int a[100] = {1};`), checking
`Cfg.Ssa` and the run, whereas `lower_zero_run` checks only the
lowering. So
construction changes little before milestone 8's promotion of slots to
temporaries, which turns every promotable local into a temporary
assigned on many paths and relies on this construction to put it in SSA
form. Promotion is then a simple pass (loads of the slot become reads of
one temporary, stores become assignments to it), and all of the φ
placement is here, proved once.

Until destruction and allocation exist, SSA form costs code: every new
block parameter is an edge move through emission's edge buffer (two
loads and two stores). That is why construction lands after them
(section 10).

### 3.3 How the construction is proved

**The certificate.** Construction returns, with the output, the
environments `envIn` it used and the new parameters of each block. The
theorem is about any output and certificate satisfying these
conditions, decidable and local (`Ssa.Consistent f f' cert live`):

* **C1 (versions).** Every temporary the output mentions is a version of
  an original temporary of the same type: its index modulo `N` is an
  original index (`Temp t` keeps the type by construction). And the
  certificate's environments own their entries: **`envIn l x` is a
  version of `x`**, for every block `l` and every **original** temporary
  `x`, one of the input function's finitely many temporaries (index
  below `N`). Entries for other temporaries are unconstrained: the
  input never reads them, and a version of an index `N` or above is
  not defined. (Without
  this, a block with no predecessor, whose `envIn` no edge constrains,
  could map a live-through `y` to the version its own assignment to `x`
  writes; C4 checks no incoming edge there, and the assignment would
  then overwrite `y`'s value.)
* **C2 (bodies and terminators).** The output has the input's labels
  and entry, and output block `l` is input block `l` rewritten from
  `envIn l`: each use `x` replaced by the current version of `x`, each
  definition of `x` by some version of `x` (which becomes current), and
  the terminator the input's, of the same kind, to the same targets
  (the same `jump`, `branch`, `ret` or `trap`, `Cfg.Term`'s four
  constructors: `goto`, loop back edges and `switch`, which
  `Linearise` has lowered to comparisons, are all `jump`s and
  `branch`es by now), with its operands
  rewritten from `envOut l` and its edges' arguments as C4 says. So the
  control-flow skeleton is the input's, and `return 1` cannot become
  `return 2`. The fresh entry block of step 2 (added only when the
  entry has a predecessor) is not covered by C1–C6: it is a separate
  transformation, `Ssa.addEntry`, proved on its own (a refinement whose
  one extra output step, the new block's `jmp` to the old entry with no
  arguments, is covered by the simulation's index), and C1–C6 relate
  its output to the renamed function.
* **C3 (parameters).** The output parameters of `l` are, in order, one
  version of each original parameter `x` of `l` and one new parameter
  per `x` in a set `φ l` disjoint from the original parameters, all
  distinct, **each new parameter for `x` a version of `x`** (as the
  original parameters' are of theirs: a certificate that named the new
  parameter for `x` with a version `y₁` of another temporary `y` would
  let a later `y₁ := 2` overwrite `x`'s value, and C5's rewriting would
  still accept it); `envIn l x` is the version for an original
  parameter `x` and the new parameter for `x ∈ φ l`.
* **C4 (edges).** An edge from `l` to `c` passes first the input edge's
  arguments rewritten from `envOut l` (one per original parameter of
  `c`, in order), then, for each new parameter of `c` for `x`, the
  temporary `envOut l x`; and for every `x` live at the start of `c`
  that is neither in `φ c` nor an original parameter of `c`, `envIn c x
  = envOut l x`.
* **C5 (entry).** `envIn entry x` is version 0 of `x`, that is `x`
  itself, for every original `x` (as in C1).
* **C6 (headers).** The output unit has the input's target, its ordered
  symbol list (`Cfg.Unit.syms`: `Cfg.resolve` gives each symbol the
  startup-memory block at its position in that list, so reordering it
  would make unchanged code read another global), globals,
  declarations and functions in the same order, and each output
  function the input's `name`, `sig`, `slots`, `params`, `resParam`, `va`, `tables` and `entry`:
  renaming touches temporaries and block parameters only, so which
  function a call or the environment finds is unchanged.

Construction's input has **distinct block parameters**. `Cfg.FuncOk`
allows a block with parameters `[x, x]` (the second argument wins,
`Cfg.Temps.setAll`), which C3 cannot express: the two output parameters
must be distinct, yet both would be `envIn l x`. So `Ssa.correct`'s
consistency theorem and `Ssa.construct_ssa` take distinct block
parameters as a premise, and the pipeline proves it at the call site:
construction's input is `linearise`'s output, which has no block
parameters at all (`Linearise` emits none), and a later pass that
reruns construction proves it of its own output. Selection requires the
same (`FuncShape.blockParams`). On a function with a repeated block
parameter, which the pipeline never builds, `Ssa.func` returns the
function unchanged; no theorem covers that case, and none needs to.

`live` must be a post-fixpoint of the liveness equations of the *input*
(section 7), which the solver proves of its result.

**The theorem.** The argument is for units `gs` with `Cfg.Ok` and any
outputs `gs'` consistent with them (C1–C5 function by function, C6 unit
by unit):

```lean
Refines (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])
```

What is proved (PR 5, `Proof/Ssa/Correct.lean`; section 3.4) is its
instance for the construction's own output: `Ssa.correct` gives this
refinement with `gs' = gs.map ssa`, for `gs` with `Cfg.Ok` and distinct
block parameters, from `correct_gen` and the consistency of every
certificate the construction uses (`good`). It is proved from a backward simulation (`Proof.Ssa.bsim`, an `Opt.MxBSim` since section 3.6) with the relation: equal memories, equal environment state
and logs; activations equal except for temporaries and code; at a point
of block `l` with current environment `σ`, **`σ` is the certified
renaming replayed to that point**: `envIn l` updated, as C2 rewrites,
by the version that each definition executed so far in the block
gives its temporary. So at the terminator `σ` is `envOut l`, the
environment C4 checks the edge arguments against, including for a
live-through temporary that no remaining instruction mentions (a bare
`jmp next`). Agreement on `ρ' (σ x)` is then agreement on the version
the successor reads. The output's remaining code is
the rewriting of the input's from `σ`, **`σ` maps every original temporary `x`
to a version of `x`** (true of `envIn l` by C1, and kept by each
definition, which C2 makes a version of the temporary it defines), and
**for every temporary `x` live at that point, `ρ' (σ x) = ρ x`**; suspended frames related in the same
way at the point after their call, with `σ` the replay up to and
including the call (its destination's new version among it), for every temporary live there other
than the call's destination (the frame is saved before the result is
written, so its destination's version may still hold anything; the
return writes the result to both destinations and re-establishes the
equality for it). The step cases:

* an instruction defining `x` as version `x_k`: its operands are live
  before it, so they evaluate to equal values; afterwards `x` maps to
  `x_k`, which holds the new value, and every other live `y` (original, as
  every temporary the input mentions is) maps to a version of `y` (the relation's ownership invariant), which `x_k` is
  not (versions of different temporaries are different), so its value
  is untouched;
* an edge from `l` to `c`: the version of an original parameter `x`
  receives the rewritten argument, which evaluates to the input's
  argument value (its operands are live at the end of `l`), so it holds
  what `x` receives in the input; a new parameter for `x` receives
  `ρ' (envOut l x) = ρ x`; a live `x` without a parameter keeps its
  version (C4), and that version is no parameter of `c` (C1 and C3);
* the entry: every temporary is `.undef` on both sides but the temp
  entry parameter, which holds the first argument on both (C5: version 0
  of it is the temporary itself, and no definition site of the body
  assigns version 0);
* calls, returns and the environment are the same on both sides, with
  the call's destination as a definition.

No dominance and no SSA property appears: correctness holds for every
consistent renaming, minimal or not, and even for one that assigns a
version twice. **That is how the φ placement is proved:** it does not
need to be. The placement decides only how many parameters there are.

**The construction is consistent** *(proved, PR 5: `Proof.Ssa.cert_consistent`, `Proof/Ssa/Construct.lean`)*: `Ssa.func` with
its certificate satisfies C1–C6, by construction for steps 2 and 3
(every join receives every live-in temporary on every edge, and a
single-predecessor block starts from its predecessor's end), and step 4
preserves C1–C6 because substituting `v` for `p` everywhere, in the
code and in the certificate, maps each condition to itself: C4's
equalities for the edges into `c` become `v = v`, since each of them
passed `v` or `p`.

**Consistency is proved, not checked.** There is no run-time check and
no fallback: `Ssa.correct` with the consistency theorem gives the
refinement for every input.

**`Ssa.construct_ssa`** *(proved, PR 7c; 3.5)*: `Cfg.Ok g → (∀ f ∈ g.funcs,
∀ lb ∈ f.blocks, lb.2.params.Nodup) → FloatSsa g → Cfg.Unit.Ssa (ssa g)` (the
distinct-parameter premise above: a function with a repeated block
parameter is returned unchanged and keeps its two definitions; and,
since floating temporaries are not renamed (section 3.4), `FloatSsa g`:
each floating temporary of `g` has at most one definition site, and if
it has one, that site dominates the temporary's uses in blocks reachable
from the entry, as `Cfg.Ssa` asks). One definition holds by construction
(fresh versions). Dominance is the dominance theory that consistency
avoided; it is needed only by milestone 8, and is proved by induction on
paths from the certificate's conditions (3.5).

### 3.4 As implemented (PR 5)

PR 5 settled these details; where they differ from 3.1 and 3.3, this is
what the code does.

* **The certificate** (`Compile.Ssa.Cert`) is the modulus `N`, the
  environment at the start of each block (`kIn`, a map from temporaries
  to version numbers `k`, version `k` of `x` being `verT N x k`), the
  new parameters of each block (`phi`, as the temporaries they stand
  for) and the position each body's definitions count from (`base`). The
  output is `rwBlocks` of the certificate: C2 and C6 hold by definition,
  so `Proof.Ssa.Consistent` keeps only C1 (`bound`: every temporary of
  the blocks and every new parameter's temporary has an index below `N`;
  an environment's entry is a version number, so it is always a version
  of its key), C3 (`nodup`: the original and new parameters of a block
  are distinct, which with `bound` makes their versions distinct) and C4
  (`edge`).
* **C5's entry part** (`eenv`). Both sides start an activation with
  every temporary `.undef` but the temp entry parameter, which holds the
  first argument (`Temps.start`); the relation asks agreement only on
  the versions of live temporaries, and the entry's environment gives
  every temporary but the entry's parameters version 0, the temporary
  itself, so the temp entry parameter is read where it was set
  (`entry_run`, `StartAt.runAt`).
* **Versions.** A parameter (original or new) gets an odd version, from
  a counter over the visit (`addParam`); the definition at body position
  `n` (counted over the whole function, `bases`) gets `2n + 2`
  (`defK`). So every definition site of a non-floating temporary has
  its own version, and version 0 of one is never assigned. A floating
  temporary is not renamed (`dRen` keeps version 0 for its
  definitions), so its definitions still write the one temporary.
* **Joins are decided during the visit.** The visiting order (`order`)
  starts from the entry and every block with a number of predecessors
  other than one, visits each single-predecessor block after its
  predecessor, and ends with every label in storage order; a
  single-predecessor block whose predecessor has not been visited when
  it is reached (one on or below a cycle of single-predecessor blocks,
  which is unreachable) becomes a join. Every join other than the entry
  gets a parameter for each temporary live at its start that is not one
  of its own parameters.
* **Floating temporaries are not renamed** (`Env.get` reads version 0
  for them, and no join gets a parameter for one). Selection refused a
  floating block parameter or edge argument when construction was
  written; it takes them since #692's S3a, and renaming floating
  temporaries is a later change. A floating temporary keeps its definitions and uses as they are, so the
  output is `Cfg.Ssa` only if each floating temporary already has at
  most one definition and it dominates the temporary's uses (a float
  assigned twice, or loaded in one arm and read after the join, stays
  so): `Ssa.construct_ssa` (PR 7c, 3.5) is stated for units whose
  floating temporaries satisfy that (`FloatSsa`), until a later change
  renames floats (selection takes them since #692's S3a).
* **Trivial parameters** are removed on the certificate, not on the
  code: `substAt` replaces the parameter's version by its one other
  incoming version `v` in every environment (`tryRemove`), and
  `removeBlock` drops a block's removed parameters from its list in one
  pass after trying each (`removePass` over the blocks, iterated by
  `removeLoop` while the number of new parameters falls; the proof's
  invariant over a block is the certificate with the parameters removed
  so far dropped, `removeBlock_ok`). The incoming versions are each
  predecessor's environment at its end, computed from its body's
  definitions (`defsOf`, `kOutFast`). For speed: the environments that
  hold each version are indexed (`Occ`, `occOf`; `OccOk` says the index
  is complete), so a removal rewrites only those, in place; the passes
  visit the blocks in reverse postorder, so in an acyclic function a
  join's incoming versions are settled before it is visited and one
  pass suffices; and liveness's worklist starts in postorder
  (`Cfg.blockOrder`). A function of 200 nested conditionals whose outer
  operands stay live across the inner ones compiles in 0.27 s (it took
  4.5 s with the removal over every environment and one level of
  nesting settled per pass). Loops are different: a loop header's
  parameter is settled only once the loops nested in it are, so a pass
  settles one level of loop nesting, and each removal moves every
  environment holding the removed version, the loops inside included.
  Both make the removal cost the nesting depth times the function's size
  (1000 nested loops with two live temporaries take 20 s in the
  interpreter, 250 take 1.2 s; C17 5.2.4.1 asks for 127 levels of
  nested blocks). Visiting in postorder as well settles the nesting in
  one pass but leaves the moves quadratic; a replacement map from
  version to version, resolved at the end, in place of rewriting the
  environments, would remove both, at the price of a certificate the
  proof would have to read through it. It is left for when a real
  input needs it.
  `Ssa.check` is quadratic in the number of reachable blocks whatever
  the nesting: `doms` runs one search, and one scan of the reachable
  blocks, per reachable block, and its sets hold every dominator (block
  `i` of a chain has `i + 1`). A test aid can afford that; it runs
  `checkFunc` and the one-definition test first, so a malformed function
  is refused in linear time.
* **The added entry** (`addEntry`, applied by `pre` when the entry has a
  predecessor) is not a separate refinement: the simulation relates the
  output's first state, at the new block's `jmp`, to the input's first
  state with index 1 (`StartAt`), and the `jmp` lowers the index to 0.
* **What `Ssa.func` needs** (`ok`): a `Cfg.FuncOk` function with
  distinct block parameters whose entry, after `pre`, has no
  predecessor (always true of a `FuncOk` function, `hasPred_pre`).
  Otherwise it returns its input. `ok_of` proves `ok` for every
  `FuncOk` function with distinct block parameters.
* **The statements.** `Proof.Ssa.correct gs E hok hnd m₀ : Refines
  (Cfg.lts (gs.map ssa) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait []
  m₀, [])`, for units with `Cfg.Ok` (`hok`) and distinct block
  parameters (`hnd`); the composition applies it to the prunes of
  `lcs.map linearise`, whose blocks have no parameters (`Linearise.every_blocks`), so distinct
ones (`Compile.Linearise.noParams`, the `Nodup` SSA construction takes).
  The middle end is `Compile.middle lc = ssa (prune (linearise lc))`
  (the prune since milestone 9's PR 1d), and
  `Main/Compose.lean`, `Main/Start*.lean`, `Main/DataImage.lean`,
  `Proof/Iface/*` and `Proof/Emit/Total*.lean` were stated for it; since
  milestone 8's PR 1b-ii-a the first three, and the refinement chain's
  interface lemmas in `Proof/Iface/*`, are stated for the units after
  the passes (`middles`, docs/design/OPT.md, section 2.1), as are
  totality's (`select_middleAt`, `unit_select_middleAt`; section 2.4
  there).
* **Preservation** (`Proof/Ssa/Preserve.lean`): `ssa_ok` (`Cfg.Ok`),
  `ssa_shapeExtra`, `ssa_progExtra`; totality's selection-side facts
  are kept through `BlockGood` (`Proof/Emit/TotalSource.lean`), which
  allows the edge arguments construction adds.
* **The bridge's premises on `gs'`** (the route before milestone 8's PR
  1b-ii-a, which states the bridge over the units after the passes and
  takes `FreshAllocs'` from the slot discipline,
  `Proof.Opt.freshAllocs_of_slotDisc`, docs/design/OPT.md, section 2.2):
  `FreshAllocs'` by
  `Proof.Ssa.freshAllocs`, from the reachability lemma `Proof.Ssa.reach`
  (every step of the output from a related state corresponds to zero or
  one steps of the input, `step_back`: zero for the added entry's jump,
  after which the input state is unchanged, one otherwise; so no case
  needs the input to go wrong); `ProgOk`,
  `FuncSymsUnique`, `InitRel` and the layout's well-formedness are proved
  directly for the middle end's units, whose headers are the linearised
  ones (`middle_eq`).
* **`Cfg.Ssa`** (`IR/Cfg/Ssa.lean`) also asks for distinct block
  parameters (two equal parameters are one definition site holding two
  values). `Ssa.check` computes the reachable labels by a depth-first
  search (`dfsGo`, which expands each label once and pushes only the
  successors of the label it expands) and the dominator sets from the
  definition (`d` dominates `b` if `b` is `d` or is not reachable
  without passing `d`: one search per reachable label), not by the
  iterative formulation, whose list-based form took minutes on the
  intake's `memcpy.c` in `#eval`. The search's measure is the labels
  not yet expanded, then the stack's length. `check_sound` (through
  `checkWith_sound`, for any reachable set and dominator sets) reads
  neither computation, only the facts the check verifies (3.3's two
  inclusions, the entry in the reachable set, the set closed under
  edges). The checker is a test aid; the pipeline does not run it.
* **Liveness is solved once per function** (`cert` binds `liveSol f`):
  `liveIn f l` reruns the solver at every call.
* **Tests** (`Compile/SsaTests.lean`): the cases of 3.1, 2 and 6.1
  (loop-carried temporary, trivial parameter, unreachable self-loop
  aliasing, predecessor-free block, unreachable cycle, undefined
  return, added entry, dominators over a dead predecessor and of a
  self-loop, a join with an original and an added parameter), the
  checker's refusals (including an undominated edge argument and a block listing a parameter twice,
  which construction returns unchanged), a branch whose two edges
  target one block with different arguments, a join where an integer and a
  floating temporary are live (only the integer gets a parameter, and
  `ShapeExtra` holds), and `?:` (integer, pointer-valued, with a null
  pointer constant arm, and `d ? -1 : 4294967299UL`, whose join parameter is an
  `unsigned long`) and `int a[100] = {1};` from C.
  `RegallocTests.checkCorpus` (run by `tests/regalloc-corpus.sh`, on
  the driver's preprocessed inputs) checks `Ssa.checkUnit` after the
  middle end for every program of its corpus, and the script runs
  `tests/regalloc/cond-div.c`, `tests/regalloc/zero-agg.c` (which
  also checks that every omitted element is zero, in a reused frame),
  `tests/regalloc/cond-ptr.c` (pointer-valued `?:`, one written
  through and one with a null pointer constant arm, both outcomes) and
  `tests/regalloc/cond-conv.c` (`d ? -1 : 4294967299UL`, `ULONG_MAX` and 2^32 + 3), both
  in strict C17, through lean-cc. The body rewrite is tail
  recursive in compiled code (`rwBodyTR`, a proved `@[csimp]`
  replacement of `rwBody`), so a long straight-line block does not grow
  the native stack, and it rewrites each instruction before updating
  the environment, so the update is in place. The liveness solver runs
  `Cfg.transferFastIn`, one forward pass per block with hash-set tests
  (the same members as `transferIn`, `mem_transferFastIn`), so a block
  with many live temporaries is not quadratic.

### 3.5 As implemented (PR 7c): `Ssa.construct_ssa`

`Proof/Ssa/Form.lean`. The statement is 3.3's, with `FloatSsa g`
(`FloatSsaF` of every function: `Cfg.Ssa`'s `oneDef` and `dom`
restricted to floating temporaries). `func_ssa` proves `Cfg.Ssa (func
f)` for one `Cfg.FuncOk` function with distinct block parameters, and
`construct_ssa` maps it over the unit. `FuncOk` of the output is
`func_ok` (`Proof/Ssa/Preserve.lean`), and distinct block parameters
are `rwBlock_params_nodup`.

Without `FloatSsa`, the same proof gives SSA of the non-floating
temporaries (`Cfg.SsaInt`, M2): `func_ssaInt` and `construct_ssaInt`,
whose dominance clause is `dom_nf` (the non-floating case `dom_func`
also uses). The schedule's proof takes it of every input unit, and a
pass that sets `needsSsa` may assume it of each unit it transforms
(`Pass.Some.apply`; docs/design/OPT.md, section 2.3).

* **The certificate's new conditions.** `CertOk` (the invariant of the
  construction, `Proof/Ssa/Construct.lean`) gains three fields, with
  the statement of `cert_consistent` unchanged: every non-floating
  parameter, original or new, has an odd version (`pver`); no two blocks
  give one non-floating temporary's parameters one version (`puniq`);
  and the entry's environment gives version 0 to every temporary other
  than its parameters (`eenv`). The visit's invariant (`Inv`) carries
  them, with the counter's range so far: a block's parameters take
  versions `2c + 1` for counter values `c` not used before. A removal
  keeps them because the only parameter with the removed version for
  its temporary is the removed one (`puniq`), so every remaining
  parameter keeps its version (`removeAt_ok`, which now takes the
  removed temporary's membership in the block's list; `removeBlock_ok`
  carries, over its fold, that the temporaries still to try are in the
  list and not yet removed).
* **One definition** (`oneDef_func`). A definition site of the output
  is a version `verT N y k` of a temporary `y` of the input below the
  modulus, so the version determines `y` and `k` (`verT_inj`). For a
  non-floating `y`, two parameter sites with one version are one block
  (`puniq`); a parameter's version is odd and a definition's,
  `defK (base + i)`, even; and two definitions with one version are at
  one position of one block, since `bases` gives distinct blocks
  disjoint ranges of positions (`fold_bstep_disj`). A floating `y` keeps
  version 0, its output sites are its input sites (`defAt_flt`), and
  `FloatSsa` gives the rest.
* **Dominance** (`dom_func`). The output has the graph of `pre f`, the
  input with its added entry if it has one (`path_func`), so its paths
  may pass a label the input does not have. A use reads the version its block's environment has at
  that point: a definition earlier in the block, which gives the first
  case of `dom` (`envAfter_cases`), or the block's starting version, in
  which case the temporary is live at the block's start (`live_at`,
  `liveIn_fix`; a new parameter's argument on an edge is live at the
  target). `envSite` proves, by induction on a path from the entry, that
  if the starting version of a temporary live at `l` has a definition
  site, that site is `l`'s parameter or lies at a block earlier on the
  path (a version may have none: version 0, read by `undefRet`): at the entry it is a
  parameter or version 0, which only the temp entry parameter's site, at
  the entry, defines (`eenv`, `def_zero`);
  along an edge into `l`, if `l` has no parameter for it, C4 gives it
  the predecessor's version at its end, defined in the predecessor's
  body or, by induction, earlier still. On a path that reaches the use's
  block only at its end (`path_simple`), an earlier block is another
  block; on every path it is an earlier block, so it dominates. No step
  reasons about the removal loop: the conditions are those of the
  final certificate (`cf_ok`). Floating temporaries take `FloatSsa`
  through `pre` (`floatSsa_pre`: a path from the added entry is the
  entry followed by a path of the input).
* **Tests** (`SsaTests`, *Floating temporaries*): `floatTwice`, a
  floating temporary loaded twice, stays defined twice and fails
  `Ssa.check` after construction (the case `FloatSsa` excludes), while
  `intTwice`, the same with an integer, passes it; `floatArm`, a
  floating temporary loaded in one arm and stored after the join, keeps
  its one definition and fails the check on dominance, while `mixed`,
  whose load precedes the diamond, passes it.

### 3.6 Construction of selected functions (OPT.md section 8, M3-a)

A pass whose rewriting breaks SSA form, slot promotion's (docs/design/OPT.md,
section 8), rebuilds it for the functions it rewrote and leaves the
others as they are: `Compile.ssaSel q g` constructs the functions of
`g` that `q` selects. No pass calls it: slot promotion's pass
(M3-c-2, `Compile/Opt/PromoteRw.lean`, the schedule's first pass since M3-c-3b) first
rewrites each function (`rwFunc`), then calls `Ssa.func` directly on
each rewritten function it changes, the function `ssaSel` applies to
the selected ones. So its output is `ssaSel`'s over an intermediate
unit, in which only the changed functions are replaced by their raw
rewrite (not the original unit, whose `ssaSel` keeps the loads, nor the
unit with every function rewritten, which would keep a kept function's
added `set`s), with those functions selected; its proof (M3-c-2b)
composes with `ssaSel`'s lemmas below. The form built is that of the
non-floating temporaries (`Cfg.SsaIntF`). Where `Cfg.Ok` admits two
functions of one name, a selection by name may not express the choice;
the proof then selects by occurrence or argues `Mix` directly.

* **The relation, generalised** (`Proof/Ssa/Rel.lean`). The output units
  are a `Mix En gs gs'`: the same symbols and declarations, and every
  function the lookup `funcIn gs' u sym` finds is `Ssa.func fn`, for the
  function `fn` the input's lookup finds, where `En u fn` holds, and `fn`
  itself elsewhere (`swF`). `Mix` constrains lookups only; `SelRel`
  below maps every function. An activation of a
  function left as it is runs the same code with the same temporaries
  on both sides (`SR.runId`), and its suspended frames are equal
  (`FrRel.internalId`, `FrRel.pendingId`); the mode is the constructor
  of the relation, not a premise. `AllOk En gs` asks constructibility
  only of the functions constructed.
* **The steps** (`Proof/Ssa/Ident.lean`). The output resolves every
  symbol as the input does (`Mix.resolve`), so an activation left as it
  is steps as the input's (`step_backId`, `step_fwdId`, through
  `ctx_mix`, `retVal_mix` and `take_mix`). An internal call, from either
  kind of activation, starts the callee in the mode `En` gives it
  (`callStep_gen`, `callStep_genFwd`), and so does a callback from the
  environment (the `callIn` cases of `step_back` and `step_fwd`); an
  external call suspends the caller in its own mode. A return resumes a
  suspended frame of either kind.
  The constructed activations' steps are 3.3's, with `gs'` for
  `gs.map ssa` (`step_back`, `step_fwd`).
* **The theorems.** `Ssa.bsim` is now an `Opt.MxBSim`: the output
  fails only where the input does and takes no escape, so
  `correct_mixOpt` gives `Opt.Refines MO` for every marking `MO`, the
  form a pass's contract asks (`Opt.Pass.Correct.correct`), and
  `correct_mix` gives `Sem.Refines`; `correct_gen` and `correct` are
  the case `mix_ssa` (every function constructed), with their
  statements and binders unchanged. `freshAllocs_mix` carries the bridge's fresh
  allocations.
* **For passes** (`Proof/Opt/SsaSel.lean`). Units each of which is its
  counterpart through `ssaSel` (`SelRel`) are a `Mix` (`mix_sel`), so
  they refine with no escape for well-formed units with distinct block
  parameters (`correct_sel`). The output keeps `Pre` (`pre_ssaSel`) and
  every header (`header_swF`), and, for a well-formed unit with distinct
  block parameters, is in SSA form of its non-floating temporaries where
  the functions left as they are already were (`ssaInt_ssaSel`).
* **Tests** (`SsaTests`, *Construction of selected functions*):
  `twoLoops`, two copies of `loop`, which is not in SSA form: selecting
  one constructs it and leaves the other as it was; selecting none or
  every function gives the unit's functions or `ssa`'s, and every
  selection keeps the unit's other fields (compared by their printed
  forms, with the lengths, and by `Ssa.check`).

## 4. Destruction

`Destruct.func : Mx.Func → Mx.Func`, after allocation (S4), on colours.

1. **A conditional edge that needs moves leaves the branch.** A conditional branch
   (`Mx.Term.br`) whose edge needs a move gets a new block on that
   edge (a fresh label, no parameters, the edge's moves, `jmp` to the
   target). This splits every conditional edge that needs a move,
   critical or not (an edge into a block with one predecessor too, as
   `DestructTests.brEdge`'s). Emission's trampolines (`Seq.lean`,
   `SCtx.edgeLabel`) use another criterion, any edge with a nonempty
   argument list, identity copies included; after destruction no edge
   has arguments, so they are never made.
   *As implemented:* an edge is split only when its sequentialised
   moves are not empty, so an edge whose copies the colouring all
   coalesced stays on the branch, which then passes nothing (its
   transfer in the input assigns each parameter its own value). Edge
   `j` of block `l` gets the label `splitLabel base l j = base + 2l + j`,
   with `base` one above every label of the function (`splitBase`), so
   the new labels are distinct from each other and from the old ones;
   the new blocks follow the original ones.
2. **Each edge's parallel copy is sequentialised**, a `jmp` edge's and a
   split conditional edge's alike. The copy is
   `pᵢ := aᵢ` for the target's parameters, simultaneously. Pairs with
   `pᵢ = aᵢ` (the colouring coalesced them) are dropped. The rest are
   emitted as 64-bit `mov`s by the standard algorithm (Rastello and
   Bouchez Tichadou, *Standard construction and destruction
   algorithms*): while some pending copy's destination is no pending
   copy's source, emit it; when only cycles remain, take a pending copy
   `a ← b` on a cycle and emit, in one step, `t ← a` and then `a ← b`,
   replacing `a` by `t` as the source of the pending copies that read
   it. The destinations are distinct (`Mx.Func.Ok.blockParams`, which
   the allocator keeps), and the scratch `t` is none of them (with `a`
   as scratch, `a ← b, b ← a` would leave `b`'s old value in both):
   these are the algorithm's preconditions. It
   terminates on the number of pending copies, which every step lowers
   by one: an ordinary step emits a copy, and a cycle-breaking step
   emits `a ← b` with its save (saving alone would not decrease it: in
   `a ← b, b ← a`, saving `b` into `t` leaves two pending copies).
   *As implemented* (`Destruct.seq`, by well-founded recursion on the
   number of pending copies): the free copy emitted is the first in list
   order, and the cycle-breaking step takes the first pending copy. A
   `jmp` edge's moves end its predecessor's body (the edge is the
   block's only exit); a split `br` edge's are its block's body.
3. **Block parameters are removed.** Every edge into a block now passes
   nothing; the blocks keep their bodies, except that a 64-bit
   self-move `mov .b64 d (.reg d)` is dropped. Coalescing produces
   them from ordinary copies (5.2), not only on edges, and such a move
   writes `d` with its own value, so dropping it is a no-op in `Mx`
   (every write is 64 bits). Here the **source** takes the extra step, which
   the index does not cover (it is for extra target steps, the inserted
   copies). Instead, the relation lets the source run ahead over erased
   self-moves: a target state relates to the source state at the same
   point, or just before a run of self-moves that destruction erased.
   The target's next step is matched by the source's self-moves followed
   by its step, a `Plus` with no output, as `BSim.step` allows. A
   self-move just before a `ret` is matched by the self-move and the
   return together.

The scratch colour is one fresh colour per function, above every colour
the allocator used, so it interferes with nothing by construction:
PLAN.md's "scratch availability for parallel copies". Spill reloads need
no allocator scratch at all: emission's sequences already move a
spilled operand through its own scratch registers (`rax`, `rcx`, `rdx`,
`r11`), which are never allocatable (`allocatable` is the callee-saved
registers).

**Proof** `Destruct.correct` *(proved, PR 4, `Proof/Destruct/Correct.lean`)*: for `ms` with
`Mx.Ok` (in particular `Mx.Func.Ok.blockParams`: each block's
parameters distinct, and each edge's argument count its target's
parameter count), `Refines (Mx.lts
(destruct ms) FL) (Mx.init FL f₀) (Mx.lts ms FL) (Mx.init FL f₀)` for
every `FL`, as a `BSim` with an index. The premise is needed:
`Mx.takeEdge` lets a later duplicate parameter win, so for parameters
`[p, p]` and arguments `[q, p]` the edge keeps `p`, while the copy
sequence, dropping the self-move `p ← p`, would write `q` into `p`. Outside an edge, the relation is
"registers equal except `t`, same code modulo the inserted moves and
blocks". **During an edge** the output executes moves that the source
does in one atomic step (its edge transfer), so there is a second case:
the source is still at the edge, before its transfer, with registers
`ρ`; the output is `k` moves into the edge's sequence `ms`, with
registers equal to the first `k` moves of `ms` run on `ρ'`, where `ρ'`
agrees with `ρ` except at `t`. Only `t`'s **initial** value is
unconstrained (`ρ'` may hold anything there); `t` itself is compared
like every other register against the replayed prefix, so once a move
has saved a value into `t` the relation fixes it, and in `t ← a;
a ← b; b ← t` the last move must reproduce the swap. Halfway through a swap
the output's registers match neither the source's before the edge nor
its after, which is why the relation names the prefix. The index
bounds the output's steps before the source's next one: at a `br`,
before the branch decides, it is `|ms₁| + |ms₂| + 1` for the two edges'
move sequences (neither edge is chosen yet, so it covers both); the
output's branch into a split edge's copy block lowers it to that edge's
`|ms|` (no move run yet, and by at least one), and each move lowers it
by one, with no source step. The output's **last
step of the edge** is matched with the source's edge transfer: the
copy block's `jmp` for a split `br` edge; the predecessor's own `jmp`
for a `jmp` edge (its moves at the end of the predecessor); and, for a
`br` edge that is not split (no moves: all its copies coalesced), the
output's branch itself, which goes straight to the successor (`br_edge`
in `Proof/Destruct/Back.lean`). In each case both arrive at the successor in the same step, so the pair
after it is at corresponding ordinary program points, and no state
has the output at the successor while the source is still at the
branch. At that step the sequentialisation lemma closes the case: the whole of `ms`, run on
`ρ'`, gives `ρ'` updated by the parallel assignment except at `t` (by
induction on the algorithm's steps, with the invariant "every pending
copy's source holds its original value, or `t` holds it").

*As proved:* the sequentialisation lemma is `Proof.Destruct.seq_spec`:
for pending copies with distinct destinations, none of them `t`, the
moves `seq t ps` run on `ρ` agree with the parallel copy of `ps` on `ρ`
everywhere except at `t`. The invariant of its induction is stated on
the copies, not the registers: the parallel copy of the pending copies,
on the registers so far, is the parallel copy of the original ones on
the initial registers, except at `t`. A free copy's step keeps it since
no pending copy reads the register it writes. A cycle step `t ← a;
a ← b` keeps it since the copies that read `a` now read `t`, which holds
`a`'s old value, provided no pending copy still reads an older value of
`t`. That follows from a counting argument (`srcs_dsts`): when no
pending copy is free, every source is a destination (the destinations
are distinct and as many as the copies), and `t` is no destination, so
no pending copy reads `t`. The parallel copy of
the filtered pairs equals `Mx.takeEdge`'s assignment except at `t`
(`par_copies`, which uses the distinct parameters). The index is
`Proof.Destruct.idx`: `|seq e|` at a `jmp` with edge `e`, and `|seq e₁| +
|seq e₂| + 1` at a `br`, before the branch decides; during an edge, `k`
moves in, `|seq e| − k`. The relation's edge case starts once the
source's body is done and the output's remaining code is the edge's
moves; the output's branch to a split block, and every move, is a step
of the output alone. Emission's edge buffer (`SCtx.edgeMoves`) then only ever
sees edges without arguments; it stays, unchanged, so that emission's
proof is untouched, and can be removed later.

Destruction is in the pipeline (PR 4): `Backend.x64.emit` emits
`prepare m = Destruct.unit (Regalloc.unit m)` (`Backend/X64/Prepare.lean`) placed by `place`,
so emission's edge buffer only sees edges without arguments. Its
totality premises are kept by destruction: `Mx.Ok`
(`Proof.Destruct.unit_ok`), `NamesOk'` (`Proof.Destruct.namesOk'_destruct`)
and `unitChecks` (`Proof.Destruct.unitChecks_unit`); placeability is
`Placeable.emitUnit_placeable'` of the emitted unit, as for the allocated
one. The direct `Mx` tests are `Backend/X64/DestructTests.lean` (also
`dupParams`, the duplicate-parameter case above, which `Mx.Ok`
excludes), run natively by tests/regalloc-corpus.sh.

## 5. The register allocator

### 5.1 Proved allocator, not a validator

PLAN.md asks for a register allocator proved correct, terminating and
total, with a validator at most as a debugging aid. This design proves
the allocator, and that choice is cheap here for a structural reason:
**the allocator's correctness depends on no SSA property, no chordality
and no optimality**. Any colouring that is proper for an interference
relation built from a sound liveness is correct (5.5), and greedy
colouring is proper in *every* order. SSA form and the dominance order
only make the colouring use few colours. So the proof is about three
simple facts (liveness is a post-fixpoint, greedy colouring is proper,
renaming by a proper colouring refines), none of which a validator would
avoid: a validator would still need the liveness proof to check
interference, and its failure branch would be an internal error that
totality would have to prove unreachable, which is the same proof again.

### 5.2 The algorithm

`Regalloc.func : Mx.Func → Mx.Func`, then destruction (section 4), then
`place` on the destructed code, whose registers include destruction's
scratch colour (`Backend/X64/Prepare.lean`):

1. **Liveness** of the virtual registers (section 7). An edge from `b` to
   `c` contributes `(liveIn c \ params c) ∪ args`, and the terminator
   adds its own operands (a `ret`'s value, a branch's operands).
2. **Interference** (Appel, chapter 11; Chaitin's rule), symmetric by
   construction:
   * at each instruction, each register it defines interferes with each
     register live after it, except that a 64-bit register copy
     `mov .b64 d (.reg s)` does not make `d` interfere with `s` (they
     hold the same value afterwards). A narrower move is not a copy:
     `mov .b8 d (.reg s)` zero-extends the low byte, so with `s = 256`
     live afterwards, merging `d` with `s` would make `s` read 0. PR 2's
     direct tests include this case (`narrowMove`, #166: `s := 256; d := s`
     at 8 bits; `ret s` at 64 bits, which must give 256);
   * the registers one instruction defines interfere with each other
     (`div`'s quotient and remainder);
   * a block's parameters interfere with each other and with every
     register live at the start of the block that is not a parameter;
   * the function's parameters interfere with each other (pairwise;
     what else is live at the entry is not paired with them).

   Every write in `Mx` is a full 64-bit definition (`Regs.setW`
   zero-extends, as x86-64 does for 32- and 64-bit writes, and `movx`
   and `setcc` write all 64 bits), so there is no partial-register
   liveness: a definition kills the whole register.
3. **Colouring**: greedy, visiting the definitions in a dominator-tree
   preorder of the blocks and program order within each (for strict SSA
   that is a perfect elimination order reversed; Rastello and Bouchez
   Tichadou, *Register allocation*), each register taking the least
   colour no already-coloured neighbour has, **biased** towards the
   colour of a copy-related register (the other side of a 64-bit copy, an
   edge argument for a parameter, a parameter for an edge argument) when
   no neighbour has it. The bias is the coalescing (section 5.4).
   The order is completed by every register of the function not yet
   visited (in `f.vregs` order), so that every register is coloured:
   registers of unreachable blocks, and registers with no definition
   (a function may define `v1` and return the incoming value of `v0`,
   so `v0` interferes with `v1` without a definition site). Correctness
   does not depend on the visiting order (5.5), so the dominator tree
   needs no proof: an unproved approximation of it only costs colours.
   (PR 2's order is the function's registers in `f.vregs` order, then
   every register of a pair, which covers the whole graph; PR 7b puts
   a dominance order first.)

   **As implemented** (PR 7b; `Regalloc.domOrder`). The order put first
   is not a dominator-tree preorder but a reverse postorder of the
   depth-first walk from the entry (`Mx.postGo`, the walk liveness
   already uses), each block's parameters and then its instructions'
   definitions in program order, after the function's parameters. What
   the optimality argument needs of the order is only that every block
   comes after the blocks that dominate it, and any reverse postorder
   of a walk from the entry has that property (a dominator of a block
   is an ancestor of it in the walk's tree), so no dominator tree is
   computed: the walk is linear and already proved to terminate. Blocks
   the walk does not reach and registers with no definition follow, in
   `f.vregs` order and then the adjacency's keys, as before; `respects`
   is unchanged, since it holds for any order that includes both ends of
   every interference, which the adjacency's keys ensure. Tests
   (`RegallocTests`, *Dominance order*): a diamond stored out of order
   (`3, 1, 2, 0`) lists the parameter, then the entry's definition, then
   the arms', then the join's; and a chain stored out of order
   (`chainShuffled`), whose interference is a path, gets two colours
   through `Regalloc.func` where colouring in storage order gives
   three. Measured on two corpora (BENCHMARKS.md): on the regalloc
   corpus (`tests/regalloc-corpus.sh`, the intake and regalloc sources)
   the colour total is unchanged (281 over 122 functions; per-function
   counts are not compared); on the codegen baseline's corpus (pinned
   at `8460710b`) `.text` shrinks by 0.03 %.
4. **Renaming**: the output is `f.rename σ`, every virtual register `v`
   replaced by `⟨σ v⟩` everywhere (operands, parameters, edges, call
   arguments and results). `rename` is a structural map that changes
   nothing but register identifiers.
5. **Placement (spilling)**: the colours sorted by spill weight (static
   uses and definitions, each weighted by `8 ^ loop depth`), the heaviest
   `|allocatable|` colours placed in the callee-saved registers
   `allocatable`, every other colour in its own spill slot: an injective
   `Assignment` using only `allocatable`, which is `Assignment.Valid`
   as it stands. Ties are broken by colour, so the output is
   deterministic (PLAN.md, *Reproducibility*). As built (`place`,
   `Backend/X64/Place.lean`, PR 3): the loop depth is approximated
   without a dominator tree, as the number of back edges of the
   depth-first walk liveness uses (`Mx.blockOrder`; an edge to a block at
   or before its source in reverse postorder, so storage order plays no
   part for the blocks reachable from the entry) whose span in reverse
   postorder contains the block, capped at 6, computed in one sweep over
   the spans' endpoints. A span can miss some of a loop's blocks and
   include blocks outside it (Place.lean's docstring has an example); a function parameter
   counts 1 as such, whatever the entry block's depth; the spill slots are numbered by rank after the
   registers, so the frame has one slot per spilled colour. The weight
   only orders the colours, so the approximation costs registers, never
   correctness: `place_valid` holds for any ranking.

### 5.3 PLAN.md's constraints, one by one

* **Precoloured registers and overlapping x86 views.** None in `Mx`: it
  has no physical registers. Instructions with fixed registers
  (division in `rax`/`rdx`, shift counts in `cl`, the System V argument
  and result registers) are pseudo-instructions over virtual registers,
  and emission meets their constraints through its scratch registers.
  A virtual register is 64 bits, each instruction says which low bits it
  reads, and every write defines all 64 (5.2), so views never overlap
  in the allocator's model.
* **Register classes and tied operands.** One class: the
  general-purpose registers. The floats slice keeps it: a floating value
  lives in a 64-bit virtual register (a `float`'s bits zero-extended),
  coloured like any other. Emission moves it into the SSE scratch
  registers `%xmm13`-`%xmm15` for the floating instructions that compute
  in SSE (arithmetic, conversions between formats or with integers,
  comparisons, which read the flags) and back; negation, a sign-bit
  `xor`, and a conversion to the same format stay in general registers
  (docs/design/FLOATS.md, section 9, *As built: emission*). So no SSE
  register is allocated and no second colouring runs. `Mx` is
  three-address, and emission makes it two-address through scratch, so
  no operand is tied in `Mx`.
* **Spilling.** For strict SSA, restricted to the blocks reachable from
  the entry, the full interference graph is chordal (dominance, and so
  `Cfg.Ssa`, constrains only reachable code: four unreachable blocks
  that each define one of `a, b, c, d` and return the next cyclically
  give the chordless cycle `a–b–c–d–a`; the allocator colours them all,
  correctly, but the bound below is for the reachable part, or for a
  function whose unreachable blocks have been removed). There greedy
  colouring of it in reverse perfect-elimination order uses
  exactly as many colours as its largest clique. That is the most
  registers live at once **counting each destination at its write
  point**, dead or not: in `a := 7; dead := 8; return a` only `a` is
  ever live, but the dead write clobbers its destination, so `dead`
  interferes with `a` and two colours are needed. The
  allocator colours a slightly smaller graph: at a 64-bit copy it does
  not add the pair of the copy's two sides (5.2, step 2). That exception
  is local to the copy: any other instruction still adds the pair. In
  `a := 7; b := a; b := 8; return a` (before SSA), the second write to
  `b`, with `a` live, makes them interfere, and merging them would
  return 8. PR 2's direct tests include this case. That graph need not be
  chordal (`b := a` with `a` and `b` both live after it, `x` live across
  the copy and dying after it, `y` defined after `x` dies while `a` and
  `b` are live: the cycle `a–x–b–y–a` has no chord). So the optimality
  guarantee is for the full graph only; on the copy-aware graph the same
  greedy order is a heuristic, which measurements judge (section 9).
  Correctness depends on neither. If that exceeds `|allocatable|`, spilling is choosing which
  colour classes live in memory (5.2, step 5): the whole class, for its
  whole life. No spill or reload code is generated, because emission
  already moves memory operands through its scratch registers. Splitting
  live ranges to spill less is a milestone-8 improvement; it changes the
  program (new copies) before allocation and keeps this proof.
* **Coalescing.** By biased colouring: a register takes the colour of the
  first already-coloured register in its preference list (its
  copy-related registers: a copy's other side, or an edge's argument or
  parameter) whose colour none of its coloured neighbours has. The list
  (`prefOf`) is built by one pass over the blocks, each block's copies
  and then its edges' argument-parameter pairs, each pair put at the
  front of both registers' lists, so the pair met last comes first;
  with two legal preferences of different colours, that one wins. A
  copy whose sides end with one colour is then dropped by destruction. The
  bias keeps the colouring proper, since it chooses only among colours
  no coloured neighbour has, but it can raise the number of colours:
  on the path `a–b–c–d` visited as `b, a, d, c`, plain greedy uses two
  colours, while `d` preferring the colour of a copy-related `a` leaves
  `c` facing both and needing a third. Section 9's measurements decide
  whether the bias pays. Iterated coalescing (George and Appel) on the
  non-chordal graph is not needed for correctness; its use, if any, is
  decided by measurements in milestone 8.
* **Scratch availability** for spill reloads and parallel copies:
  section 4.
* **Live across calls.** `Mx`'s calls preserve every virtual register,
  and the allocatable registers are the callee-saved ones, so no
  constraint is needed. Allocating caller-saved registers to registers
  not live across a call is a later improvement, which would add those
  registers to `allocatable` with a per-register class constraint
  ("not live across a call").

### 5.4 Quality, not correctness

Selection keeps the `Cfg` program's SSA form only if two things change.

* **Scratch registers.** Before PR 7a, each tile numbered its scratch
  registers from zero (`Select.tmpReg k`, reused by every tile), which
  is correct but not SSA. Section 6 makes them fresh per function; PR
  7a (section 10) does so: the scratch index is threaded through the
  whole function (`Select.selBody`, `Select.selBlocks`), from 0, so
  each scratch register is written by one instruction of the function.
* **Entry zeroing.** Before PR 6b, the entry block wrote every temporary
  (`Select.zeroTemps`) to give the flat semantics' zero to a temporary
  read before any definition. A temporary with a later definition is
  then defined twice, so the output is not SSA, whether or not the
  entry write is dead. Section 6 restricts the zeroing to the
  temporaries **live at the start of the entry block** (`Cfg` liveness,
  section 7). That is correct for every input: a temporary not live
  there is written before it is read on every path, so its initial
  value is never observed, and the selection proof's register relation
  needs to hold only for live temporaries; for that, any post-fixpoint
  will do. Restoring SSA needs more: a sound over-approximation may
  report `x` live at the entry of `x := 1; return x`, and zeroing it
  then defines `x` twice. It needs the **least** solution, the
  temporaries some path from the entry reads before writing: in strict
  SSA none of those has a definition (a use dominated by its definition
  is not reached from the entry without passing it), so the zeroing is
  its only definition. The solver computes the least solution (it
  starts from empty sets and adds only what the transfer gives), and
  PR 6b proves it (`Live.solve_least`: for a monotone transfer, the
  result is contained in every post-fixpoint above the initial sets, by
  induction on the worklist loop; `Cfg.liveIn_least` for `Cfg`
  liveness) and tests it on such a function
  (`SelectTests`: the `#guard` on `zeroTemps setF`, and `edgeF`, whose
  successor reads an undefined temporary and the parameter its edge
  passes, zeroing only the first). Another selection test checks the
  other side: a function returning a temporary with no definition
  must return 0 even when the initial `Mx` register is nonzero
  (`undef_select_runs`, from 7), so selection that dropped all entry
  zeroing fails. This closes COMPILER-ARCH.md's open point *Entry
  zeroing of temporaries*.

**As implemented** (PR 6b; `Select.entryTemps`, `Select.zeroTemps`,
`Proof/Select/Live.lean`). The entry block zeroes the registers of
`Cfg.liveIn f f.entry`, each once. The settled details:

* The flat semantics is unchanged but for the temp entry parameter: an
  activation starts with every other temporary zero, and that one
  holding the first argument (`FTemps.start`; the entry block moves the
  argument's register into it, `resMov`, and does not zero it). The selection proof's relation
  is `Select.RS`, `R` up to `SEq`: the flat state `R` relates to may
  differ from the flat semantics' state in its activations'
  temporaries, but agrees with it on every activation's live
  temporaries: a running activation's at the rest of its block
  (`liveAt`, `Cfg.liveBefore` over `Cfg.liveIn`), a suspended one's
  after its call, other than the call's destination (`liveAfter`).
* `SEq` is an equivalence and a simulation both ways (`step_sim`): an
  instruction reads only its uses; an edge reads its arguments and
  lands at a block whose live-in set covers what is live there
  (`Cfg.liveIn_fix`, the post-fixpoint); the steps that go wrong do so
  on both sides. Executions, silent undefined behaviour, stuck states
  and final states carry over (`star_sim`, `plus_sim`, `silentBad_sim`,
  `stuck_sim`), so `Select.bsim` with relation `RS` is the old proof plus
  one transport per field.
* Only a new activation (an internal call, a call in from the
  environment) picks a different flat state: its temporaries are zero
  where live at the entry and what the registers hold elsewhere
  (`mergeT (entryTemps fn) (FTemps.start fn.resParam vs) ρ`, `entry_seq`), so the
  register relation on the typed temporaries the function's blocks
  mention (`funcTemps`) but the write-only ones (`wonlyB`), `selTemps`,
  holds at the entry as before.
* The proof uses only that `Cfg.liveIn` is a post-fixpoint; leastness
  (`solve_least`) is the SSA property of the output, not a premise of
  `Select.correct`.
* The selection tests of whole functions are `#guard`s: whole-function
  selection now runs the well-founded liveness solver, which the kernel
  does not reduce. The `Mx` runs are kernel proofs about the `Mx`
  function the `#guard` checks selection produces.

Both changes have landed (PR 7a, PR 6b). The graph the allocator
colours is still not the full interference graph of strict SSA code (a
copy's two sides do not interfere, and unreachable or non-SSA code is
included), and the copy preferences can add a colour, so greedy
colouring remains a heuristic; correctness does not change.

### 5.5 Proof obligations

* **A1. Liveness is sound**: the solver's result is a post-fixpoint
  (section 7).
* **A2. The colouring is proper**: for every interfering pair `v ≠ w`,
  `σ v ≠ σ w` *(proved for x86-64 in PR 2, as `Regalloc.colour_sep`; since R5-ii it is
  `Mach.Regalloc.colour_sep`, at `Mx.lang` for x86-64)*. Greedy colouring keeps the invariant
  "the coloured registers are properly coloured", since each new register
  avoids its coloured neighbours, and the interference relation is
  symmetric; the bias only chooses among the colours that keep it.
* **A3. Renaming by a proper colouring refines** `Alloc.correct`
  *(proved, PR 2: in general `Proof.Alloc.correct_gen`, for any renaming
  that respects liveness, `Regalloc.Respects`; for the allocator,
  `Proof.Alloc.correct`, over `Regalloc.unit`, the implementation's name
  for the `Alloc.unit` below)*: for every `FL` and `f₀`,

  ```lean
  Refines (Mx.lts (ms.map Alloc.unit) FL) (Mx.init FL f₀) (Mx.lts ms FL) (Mx.init FL f₀)
  ```

  as a `BSim` whose relation keeps memory, frames, heaps, stack and
  control equal and relates registers by **`ρ' (σ v) = ρ v` for every
  `v` live at the current point**, suspended frames at the point after
  their call for every `v` live there **other than the call's result
  register**: `Mx`'s call saves the caller's registers before the result
  is written, and the result's colour may be shared with an argument
  that dies at the call, so in the saved registers it holds the
  argument, not the source's old result. The return writes the result
  to `σ d` and to `d`, which re-establishes the equality for it. An
  instruction's operands are live before it, so they
  agree; its definition `d` is written to `σ d`, which no register live
  after it shares (interference) except a copy's source, which then holds
  the same value. An edge assigns `σ p` for the parameters `p`; no two
  coincide and none coincides with a live non-parameter (interference
  at block entry). Where the `Mx` semantics chooses registers freely (a
  callee's registers other than its parameters, `ArgsIn`; a call in), the
  source side chooses `ρ := ρ' ∘ σ`, which satisfies the same premise
  because `σ` is injective on the parameters. `FL` is a parameter, so the
  frames are whatever the layout says on both sides: renaming changes no
  slot, no name and no signature.
* **A4. Totality.** `Mx.Unit.Ok (Alloc.unit m)` from `Mx.Unit.Ok m`
  (labels, slots, arity and signature widths are untouched; parameters
  stay distinct by interference). Of the facts emission's totality
  takes, the ones about the `Mx` program (`NamesOk'`, and `unitChecks`'
  checks of calls, signatures and declarations) are register-blind, and
  each is transported by a `rename` lemma. **Encodability is not**:
  `unitChecks` also checks `dirPlaceable` on the emitted directives, and
  renumbering the spill slots changes their offsets, placing colours in
  registers (PR 3) changes the instruction sequences, and destruction
  (PR 4) adds moves. No new proof is needed for it: emission already
  proves that every directive it produces is placeable for every unit
  and every assignment (`emitUnit_placeable'`,
  `Proof/Emit/Placeable.lean`), so each pass instantiates that theorem
  and transports only the program-level checks.
* **A5. Placement is valid**: `(place m).Valid f`, injective and inside
  `allocatable`.
* **Termination**: liveness on its measure (section 7); interference,
  colouring and renaming are structural; colouring scans a register's
  finite preference list, and otherwise picks the least colour outside
  a finite list of excluded colours.

### 5.6 Emission with registers

*The spill-only stage (before PR 3; history).* `EmitCorrectStatement`
(`Proof/Emit/Correct.lean`) was first proved for any `Mx.Ok` units and
the assignment `spillAll`: every register in its own spill slot. Applied to the allocator's output, that is "every colour in
its own spill slot", already a valid use of the allocator: frames shrink
from one slot per virtual register to one per colour, and the theorem
needs no change. The spill area is sized by the largest spill index plus
one (`Frame.spillCount`), and `spillAll` uses the register's id, so
frames under `spillAll` are sized by the largest virtual-register id, not by the
number of registers. Selection's ids are sparse, so many slots go
unused. The allocator's colours are dense, from 0, so the first saving
is the compact renumbering, and coalescing adds to it. The baseline
comparisons report the two separately: colours against the maximum id,
and colours against distinct registers. These counts are not columns
of the baseline table (section 9 records acceptance, `.text` and
timings). PR 2b collects them per function in RegallocTests'
corpus check (`checkCorpus`, which already compares register counts
before and after allocation), and reports them in its description.

*Now (PR 3).* `compileUnit` emits with `place`: the colours in registers
get save slots, and only the spilled colours get spill slots, numbered
densely by rank (section 5.2, step 5). Putting colours in callee-saved
registers needed
emission's proof generalised from `spillAll` to every `Assignment.Valid`
assignment *(proved, PR 3)*. `FCtx.ldV`/`stV` emit register moves for
`Loc.reg`, and the prologue saves the registers of `Frame.saves`. The
settled details:

* **The assignment is part of the context.** `ECtx.al` is the assignment
  emission used for each function, `EmitCorrectStatement` quantifies over
  it with the hypothesis that it is valid for every function of the units
  (`(al f).Valid f`), and `Placed.valid` carries that to the obligations.
  `Main.Chain.refines` instantiates it with `place` and `place_valid`.
* **What a caller sees** (`callerView`): the frames below an activation
  read the callee-saved registers as its epilogue will give them back, a
  register its frame saves (`Frame.saves`, the registers that are homes)
  from its save slot, any other from the machine. `Rest` and `Pend` are
  stated over that view, so a step of the activation that keeps the bytes
  from its return address up, its save slots (`SaveByte`), and the
  callee-saved registers its frame does not save keeps them (`Rest.step`).
  At an entry the view is the machine's registers (`EntryAt`); the
  prologue stores them in the save slots before the parameters' moves,
  and `entry_reach` shows the view unchanged across it.
* **Across an internal call** the caller's register homes are those
  registers at the callee's entry, and the callee's view of the
  registers below it is exactly them (`Rest.internal` with the caller's
  `ActHomes`); its epilogue restores them (`seq_restore`, `seq_retL`).
  The callee's non-parameter homes start from what its locations hold
  (`homeRegs`).
* **Across an external call** the pending call records the registers at
  the call (`Saved.of`), the caller's homes are read through that record
  (`savedView`), and the open semantics' return (`extRet`) restores
  exactly those callee-saved registers (TARGET-SEMANTICS.md).
* **The frame's other contents** are unchanged because a home store
  writes only its register or its own spill slot (`StoredHome`,
  `InstrPost`), spill slots and save slots are disjoint
  (`SaveByte.not_spill`, `spill_below`), and both lie below the return
  address.

## 6. Instruction selection from proved rules

### 6.1 The rule DSL

A rule (`Backend/X64/Rules.lean`, new) is data plus a proof:

```lean
structure Rule where
  name : String
  /-- The IR pattern: an `Expr`/`Instr` shape with typed holes. -/
  pat : Pat
  /-- Side conditions on the match, decidable (a constant fits 32 bits,
  a scale is 1, 2, 4 or 8, a constant is a power of two). -/
  side : Option (Match → Bool)
  /-- The `Mx` code, over the match, the holes' lowered operands and
  scratch registers from `k`, with the result: an expression rule's
  result operand (`Out.opnd`), an instruction rule's write to its
  destination (`Out.dest d`, given), or none (`Out.none`, an
  effect-only rule). -/
  code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat
  /-- The rule's proof against `Mx`'s semantics. -/
  sound : RuleSound pat side code
  /-- An instruction rule's code is never empty (below). -/
  code_ne_nil : pat.isInstr → ∀ m o d k, (code m o d k).1 ≠ []
  /-- The code names only the slots and symbols of the match (below),
  for operands of the tiler's shape. -/
  refs_ok : RefsOk pat code
  /-- Each scratch register is written once and read after (below). -/
  scratch_ssa : Rule.ScratchSsa pat code
```

**Straight-line code.** `Mx.Straight` is the subtype of `Mx.Instr`
without `call`, `callInd` and the volatile accesses `vload` and
`vstore` (terminators are not instructions). So a tile, optional or
baseline, contains no call and no volatile access, even for a source whose
evaluation is undefined. Emission's checks on calls (argument counts)
can then never refuse a tile, and an optional rule cannot introduce a
compile-time failure (PLAN.md's totality requirement). Calls and the
volatile accesses are `FixedRule`s (6.2).

**The operands' shape** (`Operands.Shaped m k o`) is what the tiler
produces, whether or not the source evaluates:
* a `?x` hole's operand is exactly `.reg (tempReg x)`;
* a `?c` hole's operand is exactly the immediate of its bit pattern;
* an `?a` hole's operand has base `.slot s` or `.sym g` only when the
  match's IR pointer is that `.slot s` or `.sym g`, and otherwise `.reg`;
* every register operand is a temporary's register or a scratch
  register below `k`.

`RuleSound`, `RefsOk` and `ScratchSsa` all assume it, so an arithmetic
rule is never given `tmpReg k` as an input (its fresh destination, read
before it is written), and a load matched against a pointer temporary is
never given a `.slot` address that the match does not name. The tiler
proves `Shaped` by construction: it tiles the holes from `k`, threading
the index past each, and each child's result satisfies `ScratchSsa`'s
result invariant. That proof does not mention evaluation.

**Two bindings.** A match (`Match`) is syntactic: what the pattern's
holes bound in the IR, that is the subexpressions, the constants' bit
patterns, the temporaries, the address holes' IR pointers and the
metadata. The operands (`Operands`) are what tiling each subexpression
hole returned. The tiler matches, tests `side` on the match, then tiles
the holes and passes their operands to `code`. So a side condition can
only be syntactic. A rule that depends on how a child was lowered (an
immediate or a register, say) decides that inside `code`, and its proof
covers both cases. It cannot do so in `side`, which runs before the
child is tiled.

**References** (`RefsOk`). The code of every instance names only slots
and symbols that the match names: the slot of a `.slot s` address or
metadata hole, the `SymRef` of a `.sym g`. It names nothing else, even
on a path that the code reaches only when the source is undefined. Then
the selected function's slot references are among the source's, and
`Mx.Func.Ok.slotRefs` and the emission premises on symbols carry over
from the IR. That holds even for code that never runs: a tile for `1 /
0` that `lea`s an undeclared slot would be refused by `Mx.Func.Ok`.
Like `ScratchSsa`, it is a property of the code's shape, proved once per
rule.

A rule's pattern decides what it produces. An **expression** rule
returns its result as an `Mx` operand, as `Select.selExpr` does today,
with no destination imposed: a constant as an immediate (no code), a
temporary as its own register (no code), a narrowing conversion as its
unchanged operand, a computed value in a scratch register; the
consumer (a parent rule, or the instruction rule that stores it)
decides whether it needs a register and materialises it only then
(`toReg`), so a parent that accepts an immediate gets one without a
move. A value-producing **instruction** rule (`set`, `load`, `ptrAdd`,
...) is given its destination (`Dest.reg d`) and writes it. An
**effect-only** rule (`store`, `init`, `copy`, which write memory and no
register) has `Dest.none`, and its code writes scratch registers
only. An instruction rule's code is **never empty** (`Rule.code_ne_nil`,
a field proved once per rule, as `Select.selInstr_ne_nil` is today):
the simulation matches the source's instruction step with the tile's
last `Mx` instruction, so an empty tile would leave the step with
nothing to match. A zero-byte copy therefore keeps today's lowering,
one scratch move (`Rules.copyTile` at size zero), and the selection
tests include it. Below, "the destination" is an instruction rule's `d`, and for an
expression rule the result operand's register when it is a scratch
register the rule wrote. `Pat` is a small inductive mirroring `Expr`'s and `Instr`'s
constructors, with holes `?e : Expr t` (any subexpression, tiled on its
own), `?c : const` (a constant, bound to its bit pattern), `?x :
temp`, `?a : addr` (6.2), and **metadata holes** `?m : τ` that bind a
constructor's fields other than its operands, each at its own type:
the `SymRef` of `.sym g` (so the rule's `lea` names `g`), a slot's
index, a `copy`'s length, an access's width and signedness. A match
carries every metadata field of the matched node, so a rule's code can
tell a zero-byte copy from a 16-byte one with the same operands, and a
rule covers a signature only if it lowers every legal instance whatever
its metadata (PLAN.md's coverage requirement). `RuleSound` says: for every match of the pattern that
the side condition accepts and that is **legal** (`Legal`, the IR
facts selection's proof already assumes, `ShapeExtra`: a `ptrDiff`
scale that fits the tile, say (`ptrAdd` needs no bound: its tile
multiplies modulo `2^64`, as the flat semantics does); a `ptrDiff` with
scale `2^64`
evaluates in the flat semantics while today's tile truncates the divisor
to zero and traps), and every `Mx` state related to the flat `Cfg`
state by `Select.correct`'s simulation relation (`Proof/Select/Rel.lean`:
the same memory, the activation's and the suspended frames'
reservations equal (`ARel.reserved`, `StkRel.reserved`, so a load or a
store that the flat semantics allows is not refused by `Mx.exec` as
touching a reserved address, nor the reverse), the same layout, the
same heap (`ARel.heap`) and the same write permissions: `Mx.exec`
refuses a store by the machine unit's symbol metadata and heap
(`Mx.writable`), the flat semantics by `Cfg.writableB`, and
`writable_select` (`Proof/Select/Syms.lean`) equates them on selected
units, so a store or a copy that the flat semantics allows is allowed
by `Mx.exec` and the rule's memory effect is the flat one) and
in which each hole's **operand** (any operands, as `code` receives them) evaluates to the hole's flat
value at its IR width. A subexpression hole's operand is what its own
tiling returned. A `?x` hole's operand is the temporary's own
register, `.reg (tempReg x)`, and a `?c` hole's is the immediate of its
bit pattern; the tiler supplies both with no code. So the baseline rule
for `.temp x` returns `?x`'s operand with empty code, as
`Select.selExpr` does today, and the result invariant below admits it
as a hole's operand. In general an operand is an immediate (`Opnd.imm`, which evaluates to its bit
pattern in every state, so a child that returns the constant `1`
without materialising it is covered) or a register; a register operand
is **outside the scratch range from `k`** (a temporary's register, or a
scratch register below `k` holding an operand already computed; the
tiler establishes this by tiling the holes first and threading `k` past
them, so a `ptrDiff` operand held in scratch cannot be overwritten
before it is read again; the disjointness condition is on register
operands only, an immediate having no register), running `code` from scratch index `k`
**refines** the matched expression or instruction: if the flat `Cfg` evaluation is
defined, the result operand evaluates to the value (an instruction
rule: the code gives the destination its value; an effect-only rule:
performs the instruction's memory effect); if it is undefined
(`Expr.feval` is `none`, as for a signed addition that overflows, C17
6.5p5), nothing is required of the code's memory effect: a source that
goes wrong licenses any target behaviour. The only bound on such a run
is the register discipline below (`ScratchSsa`, on every match);
`RefsOk` bounds the slots and symbols the code names, not the addresses
it reaches, so no memory footprint is guaranteed on undefined inputs. Today's signed-addition tile in fact completes with a
wrapped result; the division and remainder tiles do not: for a zero
divisor or an unrepresentable quotient (C17 6.5.5p5-p6) they emit
`Mx.Instr.div`, whose execution is `.wrong`, which the same discipline
also allows. That is the backward simulation's own discipline. Where the
evaluation is defined, the code touches memory exactly as the matched
instruction does, and leaves the flags dead (D4).

The **register discipline** is not part of `RuleSound`. `RuleSound`
assumes every hole has a defined flat value, so for a hole such as
`1 / 0` it says nothing. The discipline is part of `Rule.ScratchSsa`
(below), a property of the code for every match, every `k` and every
operands of the tiler's shape (`Shaped`), whatever the values. The code returns an index `k' ≥ k` and writes only
the destination (if any) and the scratch registers in `[k, k')`, the
destination not among them, so a sibling tiled from `k'` cannot
overwrite it, and no tile redefines a register of an earlier tile. An
expression rule's
result operand is an immediate, one of the holes' operands (a `?x`
hole's register among them), or a
scratch register in `[k, k')` that the code writes. This is a property
of the code (part of `Rule.ScratchSsa`), so it also holds when the
source is undefined: a rule cannot return `tmpReg k` with empty code
and `k' = k`. A register the parent reads therefore has a definition in
the tile, and no sibling reuses it.

The destination **may be a hole's register**. Before SSA, `Cfg` is not
in SSA form, and an instruction such as `i := i + 1` (legal `Cfg`,
though today's lowering of C's `i++` computes into fresh temporaries and
stores through the lvalue, `Compile/Lower.lean`; the test is a
hand-built `Cfg` instruction) reads the old `i` and writes the new one in `i`'s own register;
`Select.correct` covers such programs, so the baseline rules must. The
state premise therefore lets the destination be among the holes'
registers (only scratch is excluded), and the code reads the old value
correctly because of the discipline below: the destination is written
once, by the tile's **last instruction**, and every read of a hole
happens in or before that instruction (an `Mx` instruction reads its
operands before it writes; today's tiles end in `mov d o` or a
three-address `alu`/`setcc` into `d`). After SSA construction no
destination in reachable code is a hole's register (each temporary is
defined once, and every use is dominated by its definition). Unreachable
code may still alias: in an unreachable self-loop containing
`x := x + 1`, the loop's parameter for `x` has only the assignment's
result as incoming value, and removing it as trivial rewrites the
assignment to `x₁ := x₁ + 1`. So every rule supports the aliased case
on every path, and the selection tests keep such a case (an aliased
destination before SSA, and the unreachable self-loop after it).

The lowering of `IR.Instr.copy` before the rules (`__builtin_memcpy`,
C17 7.24.2.1; `Select.selCopy` and `selPieces`) moved every chunk through one
scratch register, so a 16-byte copy writes it twice. Its baseline rule
keeps the chunks exactly as they are, those of the flat semantics
(`Cfg.copyBytes`): eight bytes at a time while at least eight remain,
then the rest **one byte at a time**, each chunk loaded and stored
before the next is loaded. It changes only the numbering: a **fresh
scratch register per chunk** (`k`, `k + 1`, ..., returning the index
past the last), which `Rule.ScratchSsa` below requires. No wider tail
chunk (4, then 2, then 1) is introduced: overlapping `memcpy` is
undefined in C (C17 7.24.2.1p2), but flat `Cfg` does not refuse
overlap, and with a destination one byte past the source a 4-byte tail
chunk read before its bytes are written gives different memory from the
byte copies. The selection tests include a multi-chunk copy (16 bytes:
two 8-byte chunks), an odd-sized one (15 bytes: one 8-byte chunk, then
seven single bytes), and a flat-level overlapping copy (15 bytes to
`src + 1`) whose selected code must give the memory `Cfg.copyBytes`
gives.

A separate property, `Rule.ScratchSsa`, says that in the code of every
instance each register it writes is written exactly once: the
destination by the last instruction only, each scratch register by one
instruction, and each scratch register is **read only after it is
written** within the tile; the holes' registers (the destination among
them, when aliased) are the only registers read that the tile does not
write first. (A rule that writes an intermediate value to its
destination and then updates it would give one SSA temporary two
machine definitions, and would read a clobbered operand when the
destination aliases it; a fresh `t` read by `mov .b64 t (.reg t)`
before any write would be written once and change nothing, yet break
machine SSA.) Machine SSA (6.3) needs it of every rule. A rule's
code is a function of its match and operands, so this is a proof obligation of
each rule (a field of `Rule`), not a check of one instance. Where the
code's shape does not depend on the match, the proof unfolds it.
Where it depends on a metadata hole, the proof covers every value: the
copy rule's chunk sequence depends on the length, so its `ScratchSsa`
and `code_ne_nil` proofs go by induction on the length (the 8-byte
chunks, then the single bytes), not by unfolding one instance. The
selection tests cover the lengths that change the sequence: 0, 7, 8,
15 and 16. Each
rule's proof uses `Mx.exec`'s lemmas only, never Kraken: `Mx`'s
instructions are proved against Kraken once, in emission.

### 6.2 Baseline rules and coverage

**Addresses** are a hole kind of their own, `?a : addr`: the pointer
operand of `load`, `store` and `init` is not tiled as an ordinary
expression, but by the three cases of the address lowering before the
rules (`Select.tileHoleR`; the volatile accesses' fixed rules use the
same cases, `Rules.selAddr`), kept as they are: a
symbol `.sym g` becomes the address base `.sym g` and a slot `.slot s`
the base `.slot s`, both with no instruction, and any other pointer
expression is tiled as an expression, put in a register (`toReg`) and
becomes the base `.reg r`. A rule's operand for `?a` is an `Mx.Addr`,
and `RuleSound`'s premise for it is that the address evaluates to the
pointer's flat value. Tiling a direct symbol or slot as an expression
would emit a `lea` into a register that today's code does not have, a
change of code generation this design does not make. The selection
tests include a load and a store at a symbol and at a slot, whose
selected code must have no `lea`, as today's does not.

Each of today's expression tiles (`Select.selExpr`) and straight-line
instruction tiles (the cases of `selInstr` other than calls and, since
volatile part (c)'s c-1b-ii, the volatile accesses) becomes a
**baseline rule**: one constructor at one typed signature, no side
condition, with the proof that `Select.correct`'s per-tile lemmas
already contain, under `Legal` (`ShapeExtra`, as today: the pipeline
checks it, `checkLinearised`). Coverage is likewise over the legal
signatures, so the baseline has no gap for a legal program. Rules are only for code that `Mx.exec` runs:
`Rule.code` is a list of `Mx` instructions, and `RuleSound` is stated
over `Mx.exec`. **Calls, terminators and volatile accesses are outside
the rule table.** A call's `Mx` instruction is a step of its own
(`Mx.Step.callInt` and `callExt` suspend the frame; `exec` is stuck on
it), a terminator is an `Mx.Term`, a transfer of control, and a
volatile access is a step labelled with its event (`Mx.Step.vol`; `exec`
is stuck on it). Their lowering stays the tiler's
fixed, proved lowering (today's `selInstr` call case and `selTerm`),
with `Select.correct`'s existing lemmas; only their operand expressions
are tiled by rules.

The **coverage check** is over the *typed signatures* of the IR, not
over a product of operations and types, which would demand impossible
cases (an integer addition at `ptr`) and miss distinctions (a
conversion's source and result types). `Sigs.all : List OpSig`
enumerates every legal signature: an expression or instruction
constructor with the types of its operands and result, so `.bin op` at
each integer type, `.conv` at each pair of integer types (source and
result), `.shift` at each pair of value and count types, `.load` and
`.store` at each scalar type, and so on. A signature records only
finitely many types, so `Sigs.all` is a finite list: the operations
whose operand count is unbounded are recorded without their argument
types. A call's signature is its callee kind (direct or indirect) and
its result type, not the types of its arguments, which are unbounded in
number (`IR.Instr.call` takes a `List AExpr`); each argument is an
expression with a signature of its own in the table, and the fixed
lowering passes any argument list (the slice's limit of six register
arguments stays checked where it is today, not in the signature). A jump's or branch's signature is the
terminator alone, not the types of the block arguments it passes, which
are also unbounded (SSA adds parameters); the parallel copy of block
arguments is lowered and proved for any list of them, parametrically,
not per type. Two build-time theorems in the test library:

```lean
theorem sigs_complete (e : Expr t) : sigOf e ∈ Sigs.all     -- and for `IR.Instr`, `Cfg.Inst`, `Cfg.Term`
theorem coverage : ∀ s ∈ Sigs.table, Rules.baseline.any (fun r => r.pat.covers s && r.sideFree) := by decide
```

`sigs_complete` is proved by cases on the constructor (with no
induction over argument lists, which the signatures do not record), for every
syntactic class selection lowers: `Expr`, `IR.Instr`, `Cfg.Inst` (which
adds the lifetime operations `alloc` and `free`, which selection erases)
and `Cfg.Term`; so `Sigs.all` is exhaustive, and an omitted signature,
of a terminator say, fails `sigs_complete` rather than passing
unnoticed. `coverage` checks that some baseline rule covers each table
signature (those of expressions and straight-line instructions) with no
side condition. Calls, the volatile accesses (`vload`, `vstore`),
terminators and the lifetime erasures, outside the table of tiles, are **fixed baseline rules**: a second kind of rule,
`FixedRule`, whose lowering is a function of the operation and whose
soundness is a simulation-step lemma (a call suspends the frame, a
terminator transfers control, a volatile access is a step labelled with
its event, run by `Mx.vexec`: none is a straight-line `Mx.exec`
run, so `RuleSound` cannot state them): `item_call`, proved for every
argument list (stated over `List`, as `Select.correct`'s are today), the
terminators' `item_*`, and `item_vol`, for any address and stored value. The baseline is
`Rules.baseline` together with `Rules.fixed : List AFixed` (`AFixed`
is `Σ s, FixedRule s`), and
`fixed_coverage : ∀ s ∈ Sigs.fixed, Rules.fixed.any (·.covers s)`
checks the second kind as `coverage` checks the first. The selector
lowers these operations only through `Rules.fixedFor : (s : FSig) →
FixedRule s`, defined by exhaustive matching, with `fixedFor_mem :
s ∈ Sigs.fixed → ⟨s, fixedFor s⟩ ∈ Rules.fixed`. These are the
same checked link that `baselineFor` gives the table. A call, a
terminator, a lifetime erasure or a volatile access is therefore lowered by the very
proved entry that `fixed_coverage` counts, not by a separate
function. With `Sigs.all
= Sigs.table.map .table ++ Sigs.fixed.map .fixed`, the two theorems give every IR operation
at every type that selection lowers a baseline rule, of one kind or the other, which is
PLAN.md's *Coverage* requirement as written. A missing rule or case
fails the build
(PLAN.md, *Coverage*). The tiler has no separate fallback: its
baseline case is a function `Rules.baselineFor : Sig → Rule` defined
by exhaustive matching on the signature, **returning rules of the table**
(`baselineFor_mem : baselineFor s ∈ Rules.baseline`, and `(baselineFor
s).pat.covers s` with no side condition, proved by cases), and the
tiler runs the chosen rule's `code`. So every tile the tiler emits is
a rule's code with that rule's proof, `coverage` follows from
`baselineFor`'s two lemmas (it is kept as the build-time check over
the table that PLAN.md names), and there is no second, unchecked
lowering that could bypass a proved rule or emit a different
sequence, for the table's operations or for the fixed ones. Selection's totality rests on `baselineFor` being total.

**As implemented** (PR 6a). A signature is an `OpSig`: `.table s` with
`s : TSig` (expressions and straight-line instructions), `.fixed s`
with `s : FSig` (calls by callee kind and result type, `alloc`, `free`,
the terminators, and the volatile accesses by type); `sigOf` is the method of a class
(`HasSig`), with an instance for each of `Expr t`, `IR.Instr`,
`Cfg.Inst` and `Cfg.Term`. A fixed rule is indexed by its signature
(`FixedRule s`, whose lowering takes the signature's node type
`FSig.Node s`), and `Rules.fixed` lists them as `Σ s, FixedRule s`
(`AFixed`), covering its own signature. **Refusal.** Until #692's S2b2a,
the signatures selection did not lower were a third kind (`RSig`,
listed by `Sigs.refused`): the floating-point operations until S1, then
a call whose signature returns a floating value and the return of a
floating value. S1 made the operations table signatures, each with a
baseline rule over `Mx`'s floating instructions (except `fconst`, an
immediate of its bits with no instruction; docs/design/FLOATS.md
section 9), and S2b2a made the calls and returns fixed signatures at
every scalar result type, whose rules record the SSE class of a
floating argument and result (`Mx.Arg.flt`, the call's result class)
and whose return's class is the function's result type's; so every
signature is lowered. Since #692's S3a the pipeline's check before
selection (`ShapeExtra`, `checkLinearised`) has no floating condition,
and `Select.correct` covers floating code. Since S3b the compiler lowers
with the floats slice, so lowered code has floating operations and
floating types in call signatures (the flag-off invariant `exprFltFree`,
`instrFltFree`, `sigFltFree` is gone). A floating temporary, `set`,
`load`, `store` or `init` is a table signature, and its baseline tile moves the value's bits at its width (`Mx.width`: 32 or 64). Coverage is over the table and
the fixed signatures, which are all of them. The tests
(`Backend/X64/RulesTests.lean`) prove `sigs_complete` by cases on the
node and then on every type it records (`table_complete`, and
`decide` for each fixed signature), and
`coverage` and `fixed_coverage` by `decide`.

### 6.3 Tiling, termination and composition

The tiler is maximal munch over each expression tree (`Select.pick`,
`Select.munch`): at each node other than a temporary it takes the
largest matching optional rule whose side condition accepts, the
first in list order on a tie (`Select.larger`), else the baseline rule, and tiles the
holes' subexpressions recursively; a temporary always takes its
baseline rule.

* **Termination**: holes bind strict subterms (the matcher returns them
  with `sizeOf` proofs), so tiling is well-founded on the expression's
  size, with no fuel.
* **Composition** (PLAN.md: live flags, clobbers, memory effects, traps
  and shared uses): flags are never live across an `Mx` instruction
  (D4); a rule writes only its destination and fresh scratch registers,
  so values computed for an enclosing rule survive (the scratch index is
  threaded through the tiles, and since PR 7a through the whole
  function); among the rules, memory is touched only by the
  load, store, initialisation and copy rules, each at the matched
  instruction's accesses (a copy's, chunk by chunk, in the flat
  semantics' order, 6.1), with the permissions of `RuleSound`'s state
  premise; calls, outside the rule table, keep the fixed lowering and
  its existing proof (6.2);
  traps (division) carry the instruction's undefined cases as
  `RuleSound`'s "goes wrong only where `Cfg` does"; and `Cfg`
  expressions are trees, so no subexpression is shared within a tile
  (sharing is by temporaries, which are registers). The tiler's
  correctness is `Select.correct`, reproved once over `RuleSound` rather
  than tile by tile.
* **Machine SSA**: the tiler numbers scratch registers per function, not
  per tile (S3), so a tile's scratch registers are defined once, and the
  entry block zeroes only the temporaries live at the entry (5.4), so a
  temporary with a definition is not also defined at the entry.

The first optional rules are those that need nothing but one expression
tree or one instruction: immediates in more operand positions, and `lea`
for additions with a scaled operand (as implemented, PR 6c below: the
`ptrAdd` instruction's scaled offset; an integer `+` has no scale in
`Cfg`). Folding a `ptrAdd` into the address of
a load or store is not among them: `ptrAdd` is an instruction
(`IR/Instr.lean`), not an `Expr .ptr` constructor, so the load sees only
the temporary that holds its result, and no single expression tree
contains the pattern. That fold, like every pattern that spans
instructions (an address computed by one instruction and used by the
next), needs the single-use facts SSA provides and belongs to the
milestone-8 cross-instruction rules.

**As implemented** (PR 6a; `Backend/X64/Select.lean`,
`Proof/Select/Tiler.lean`). PR 6 is split in three: 6a the rule
framework, the baseline rules and `Select.correct` over them, with
generated code unchanged; 6b the entry zeroing of only the live
temporaries (`solve_least`; 5.4, *As implemented*); 6c the optional
rules, measured. Per-function scratch numbering, first planned for 6b,
moved into PR 7 (section 10), as its prerequisite, and landed as PR
7a. Until 6b, the entry block zeroed every temporary the function
mentions; until PR 7a, scratch registers were numbered per instruction
from 0, so machine SSA (the last bullet above) was not established. The
settled details:

* The tiler (`Select.selExpr`) takes the optional rules as a list
  `opt`, takes the largest that matches and accepts at each node other
  than a temporary, the first in list order on a tie (`Select.munch`,
  `Select.larger`), and with none `baselineFor` of
  the node's signature; it is well-founded on the expression's size
  (`Pat.matchTop_size`). A temporary is a leaf: no optional rule is tried at it (`Select.pick`
  gives it its baseline rule),
  so its operand is always its own register with no code (a branch's
  edge arguments, temporaries, have no code whatever `opt` is).
  `selectWith opt` was selection with the rules `opt`, and `select` was
  `selectWith []` until PR 6c, which made it `selectWith Rules.opt`
  (below); since milestone 8's PR 2b-i it is `selectWith opt cb`, with a
  compare-and-branch mode `cb` (docs/design/OPT.md section 3.3, *B3*),
  and `select` is `selectWith Rules.opt true`.
* Besides `?e`, a hole `?r` tiles the subexpression and puts it in a
  register (`toReg`) at once, so that a constant child's move comes
  right after the child's code, as the tiles before the rules had it.
* `Legal i` is `ShapeExtra`'s fact on a single instruction: a
  `ptrDiff`'s scale is in `(0, 2 ^ 63)` (`ScaleLegal`, replacing the
  per-tile `ScaleOk`). Until #692's S1 it also asked for no floating
  operation (`instrFltFree`), and `ExprSound` for `exprFltFree`; the
  rules are sound on floating operations now.
* `RuleSound` is stated for sources whose flat step is defined: the
  register discipline that bounds an undefined source's code is
  `ScratchSsa`'s, which holds for every match. `ScratchSsa` and `RefsOk`
  quantify over the matches that have the pattern's holes and metadata
  in order (`Pat.Binds`), which every match does.
* `Select.correct_with` is `Select.correct` for any list of sound
  optional rules (every `Rule` carries its proofs). Until milestone 8's
  PR 1a, `correct` was the pipeline's instance: `[]` until PR 6c,
  `Rules.opt` from PR 6c (below). Since PR 1a the pipeline selects each
  unit with its own options' rules (`selectFor o` = `selectWith (rulesFor
  o)`: `[]` at `-O0`, `Rules.opt` otherwise; since PR 2b-i also the mode,
  `selectWith (rulesFor o) (cmpBrFor o)`), and its theorem is
  `Select.correct_units O`, with `correct_with` and `correct` its
  constant-rule corollaries. The activation relations (`ARel`, `Bnd`)
  take a rule list `opt` (since PR 2b-i, with the mode `cb`) witnessing the selection of the activation's own
  function (not necessarily the unit's assigned list, where both select
  alike); the state relation (`R`, `RS`) takes the unit-indexed
  assignment `O` for new calls and call-ins, and each suspended frame
  (`StkRel`) carries its own saved witness, which the return uses.
* The slot and symbol facts of the selected code (`Proof/Select/Refs.lean`)
  come from each rule's `RefsOk` through one predicate, `CodeIn`, rather
  than tile by tile (a volatile access's direct symbol or slot address
  from `selAddr_in`); a straight-line instruction's symbols are
  `Mx.Instr.refSyms`, which `Proof/Emit/TotalSource.lean` equates with
  emission's.
* Scratch numbering (PR 7a). `Select.selInstr`, `selTermK` and the
  fixed rules (`FixedRule.lower`) take the scratch index and return the
  next (`selTerm` is `selTermK` without the index). `selBody` threads it
  through a block's instructions; `selBlock` passes `selBody`'s final
  index to `selTermK` and returns the terminator's; `selBlocks` threads
  it from one block to the next in the function's block order, starting
  at 0 (the entry block `entryBlock` uses no scratch). `blockK` is the
  index a block is tiled from. The compiled code runs accumulator
  versions of `selBody` and `selBlocks` (`@[csimp]`, proved equal), so
  long bodies and many blocks do not grow the native stack. The
  simulation's boundary (`Bnd`), stutter code (`stut`) and frames
  (`FrRel`) carry the index; the tile lemmas were already stated for
  any `k`, and `RegsOn` constrains only the temporaries' registers, so
  the proof is otherwise unchanged. What is proved is refinement
  (`Select.correct_with`, which held under the old numbering too) and,
  per table rule, `ScratchSsa` (the fixed lowerings of calls,
  terminators and volatile accesses, `FixedRule`, carry no such proof); that no scratch
  register is written twice in a whole function is not a theorem. Tests
  check it on fixtures (`SelectTests.scratchDefs`): across a block
  boundary (`twoF`), through an indirect call and a jump (`callJumpF`),
  past a value return (`retF`), through both edges of a branch
  (`branchF`), into and past a copy's chunks (`copyF`), and restarted
  for each function of a unit (`selectWith [] false allU` and `select allU`). A test also checks,
  on the compiled code, that `selBlock` calls the accumulator version
  of `selBody` and `selFunc` that of `selBlocks` (a `@[csimp]` lemma
  applies only to code compiled after it).
  Fresh scratch registers enlarge the interference graph where many
  virtual registers stay live across many tiles: each fresh register
  has its own edges to them, where a reused one shared them, so the
  graph grows with the live registers times the function's scratch
  registers rather than times one tile's. On a probe of 64 call results
  (temporaries, not C objects, which live in slots) live across 128
  copies of 4 KiB (65 536 chunks), `compileUnit` goes from 2.5 s to
  8.4 s and peak memory from 374 MB to 638 MB; the corpus's
  `compileUnit` total is unchanged (BENCHMARKS.md). The growth is
  bounded by that product, with no blow-up beyond it, and is accepted
  for now; local colouring of registers live over a single instruction,
  which would remove those edges, is a follow-up (#262), for when real
  code hits it.
* The copy rule uses a fresh scratch register per chunk (6.1). The
  copy's chunks, their order and widths are as before, but the fresh
  registers change the allocator's interference, so the code after
  allocation can differ in its spill slots (on the corpus, `memcpy.c`
  and `compound-seq-builtin.c`, with the same instructions otherwise).

**As implemented** (PR 6c; `Backend/X64/Rules/Opt.lean`,
`Proof/Select/OptSound.lean`). In PR 6c the pipeline's `select` was
`selectWith Rules.opt` at every level, and `Select.correct` its
theorem, `correct_with Rules.opt`. Since milestone 8's PR 1a the
pipeline runs `selectFor o`, `Rules.opt` at every level but `-O0` and
`[]` at `-O0` (since PR 2b-i also compare-and-branch at the same levels),
with `Select.correct_units`. The
optional rules, in list order:

* `ptrAddImm`, `x := p + c * scale` with a literal constant offset `c`
  in the `ptrAdd` (`Expr.const`): one 64-bit `Mx` `add` of the immediate
  `c * scale`, wrapping at 64 bits as the flat semantics' `ptrAdd` does
  (the baseline: `c` into a register, `imul` by the scale, `add`: three
  instructions and two scratch registers). Lowering gives a literal
  offset for a member's address and for `++`/`--` on a pointer
  (`Compile/Lower.lean`); C pointer arithmetic `p + k`, even for a
  constant `k`, converts `k` into a temporary first (`ptrAddFresh`), so it
  takes `ptrAddLea` (or the baseline), not this rule. The saving is in
  `Mx`: emission today loads every ALU operand that is an immediate into a
  register (`SCtx.ldOp`, `Backend/X64/Seq.lean`): the emitter
  materialises the immediate in a register (`ldImm`) before the
  register `add`, besides loading the base and storing the result to
  their homes, so the x86 saving is the baseline's `imul` and its
  registers' moves, not a one-instruction native tile.
* `ptrAddLea`, `x := p + n * scale` with a scale of 1, 2, 4 or 8 (the
  side condition `leaScale`): one `lea` with `n` as the scaled index
  (the baseline: `imul` and `add`). It has the size of `ptrAddImm`'s
  pattern, so a constant offset takes `ptrAddImm`, the first in the
  list.
* `binSwap`, `c op b` for a commutative `op` (`+`, `*`, `&`, `|`, `^`)
  and a literal constant `c` (`Expr.const`), at every integer type
  (`Rules.ints`): `b op c`, with `c` as the immediate (the
  baseline: `c` into a register first). Subtraction, division,
  remainder and the shifts keep the baseline.
* `cmpSwap`, the integer comparison `c op b` (`Expr.cmp`, at every
  integer type) for a literal constant `c`: `b op' c` with `op'` the
  mirrored comparison (`cmpMirror`: `<` and `>` exchanged, so are `<=`
  and `>=`; `==` and `!=` kept), `c` as the immediate. Pointer comparisons
  (`ptrCmp`) and floating operations match neither swap rule.
* `set64` (milestone 8, OPT.md B1), `x := e` at a 32-bit integer type
  (either signedness) whose value's tile gives a register (a temporary,
  a conversion of one to the same or a narrower width, or a computed
  value; the side condition `setRegSide`, by `regTiled`, leaves a
  constant, and a same-width or narrowing conversion of one, to the
  baseline's one `Mx` `mov` of the immediate): one 64-bit `mov` of that
  register (`copy64Code`; the baseline: a 32-bit `mov`, which emission
  writes as a zero-extension, `movl %eax, %eax`, between the moves from
  and to the homes). When colouring gives `x` and the source one
  register, the 64-bit copy is a self-move that destruction drops
  (`Destruct.dropSelf`). Proved at 32 bits: the copy leaves the source's
  upper half in `x`'s register, and `RegsOn` relates only a register's
  low bits to its temporary, so nothing selection's proof relies on
  reads `x` as zero-extended. `char` and `short` keep the baseline
  (OPT.md section 3.3, *B1*).

The swap rules tile the operands in the same order as the baseline
(left, then right), but with the holes `?c ?r` in place of the
baseline's `?r ?e`: the left constant becomes the immediate with no
`Mx` move, and the right operand is put in a register. That saves a
virtual register when the right operand's tile already gives one (a
temporary, or a tile computing into a scratch register); when it gives
an immediate (a literal, or a narrowing conversion of one, which
`convCode` forwards unchanged), the right operand is moved instead of
the left, with no net saving. Native emission still loads
the immediate into `rcx` (`SCtx.ldOp` and `ldImm`, as for `ptrAddImm`):
the `.text` saving comes from the virtual register and its moves to and
from its home, not from an x86 immediate encoding. On the corpus
(BENCHMARKS.md), `.text` shrinks by 4.0 %: 124 files smaller, none
larger; `compileUnit` time is 3.9 % higher, not separable from the
host's noise. With `Rules.opt` (every level but `-O0`, where
`X64.rulesFor` gives no optional rule, since milestone 8's PR 1a), the
tiler tries all 92 rules (`ptrAddImm`, `ptrAddLea`, `binSwap` and
`cmpSwap` at each integer type, and `set64` at each 32-bit one) at every node the tiler
visits: each straight-line instruction (`Select.ipick`), and each
expression it tiles (`Select.pick`), the operands of calls and
terminators included, except a temporary (a leaf), a constant a
`?c` hole binds, and a symbol or slot an `?a` hole binds (`tileHoleR`
makes it the memory operand's base directly, so a load's or store's
direct address costs no scan). A call's, terminator's or volatile
access's own root takes its fixed lowering and tries none; a volatile
store's value expression, and a volatile access's address other than
a symbol or slot, are tiled as any operand, optional rules included.

## 7. Liveness: one solver, two languages

Both construction (on `Cfg` temporaries) and allocation (on `Mx`
registers) need liveness, and both proofs need only that it is a
**post-fixpoint**: for every block `b`,
one equation, for both the solver and the per-point sets: `liveIn b`
contains what is live at the start of `b`'s body by the backward walk
over the body from `liveOut b`, and `liveOut b` is **the terminator's
own operands** (`Term.uses`: a `ret`'s value, a branch's operands, the
edges' arguments) together with the union over `b`'s edges of what the
edge contributes (5.2). There is no separate `uses b` from the body
alone: so in `r := 7; dead := 8; jmp next` with `next: ret r`, `r` is
in `liveIn next` (from `ret r`'s operand), hence in `liveOut` of the
first block, and interferes with `dead` (PR 2 tests this cross-block
case as well as the same-block `ret`). The solver
(`IR/Live.lean`, new) is generic over a flow graph (blocks with use and
definition lists per instruction, successor edges with their
contribution):

* a worklist, initially every block in postorder of a depth-first walk
  (successors before predecessors, so a chain converges in one pass
  whatever its storage order): the first block adds to its `liveIn`
  what its transfer gives from the current sets, and if that added
  something, its **predecessors** go to the front of the worklist (the
  blocks whose transfer reads its set, the solver's `Local` premise,
  which the caller proves); a block that adds nothing is dropped; the
  solver stops when the worklist is empty. Re-scanning every block
  until nothing changes would cost a full scan for every block a
  register travels against the order: in a ladder of blocks each of
  which can also jump back, a register read only in the first rung
  takes one scan per rung (PR 2 tests 8 000 rungs);
* termination: the sets grow and stay inside the function's finite set
  of registers `U`, so each visit either lowers `Σ_b (|U| − |liveIn b|)`
  or, adding nothing, shortens the worklist (PLAN.md, *No fuel*: a
  dataflow solver on lattice height, over a finite domain);
* soundness: every block off the worklist satisfies its inequality (a
  set that grows puts back every block that reads it), so the empty
  worklist is the post-fixpoint.

The per-point sets inside a block are computed backwards from `liveOut`,
the set live at the terminator **before it reads its operands**: the
union of what its edges contribute and the terminator's own operands
(`Term.uses`: a `ret`'s value, a branch's operands, an edge's
arguments). So in `r := 7; dead := 8; ret r`, `r` is live after `dead`'s
definition, and the two interfere (PR 2 tests exactly this). The
per-point sets are post-fixpoints by construction. Neither correctness proof needs
the *least* fixpoint; a larger set is still sound, only it interferes
more. One quality property does: entry zeroing preserves SSA only with
the least solution (5.4), which the solver computes and PR 6b proves
(`Live.solve_least`, `Cfg.liveIn_least`). Bit sets are a compile-time improvement behind the
same theorem.

## 8. How the existing proofs compose with the new passes

This section describes the composition as milestone 7 built it. Since
milestone 8's PR 1b-i the pipeline runs the passes of each unit's level
between SSA construction and selection (`compileWith`). Since PR 1b-ii-a
the proof composition follows it: selection, the bridge and emission are
stated over the units after the passes (`middles`), and `Opt.run_refines`
links them to `gs'` (docs/design/OPT.md, section 2.1). Since PR 1b-ii-c
totality reads the units after the passes too (docs/design/OPT.md,
section 2.4).

### 8.1 The chain

With `gs = lcs.map linearise`, `gs' = gs.map ssa`, `ms = selUnits (rulesOf os) gs'`
(`os = units.map (·.1)`, the input units' options in link order; each
unit selected with its own options' rules and compare-and-branch mode,
`rulesFor` and `cmpBrFor` of its `os[u]`;
before milestone 8's PR 1a, `ms = gs'.map select`),
`ms₁ = ms.map Alloc.unit`, `ms₂ = ms₁.map Destruct.unit`, emitted with
`place`:

```
Open.lts (Open.image L st F) ⊑  Mx.lts ms₂ FL         Emit.correct  (any valid assignment, place: PR 3)
Mx.lts ms₂ FL               ⊑  Mx.lts ms₁ FL          Destruct.correct                  (PR 4)
Mx.lts ms₁ FL               ⊑  Mx.lts ms FL           Alloc.correct                     (PR 2)
Mx.lts ms FL                ⊑  Cfg.flatLTS gs' FL     Select.correct_units (PR 6; PR 1a)
Cfg.flatLTS gs' FL          ⊑  Cfg.lts gs' E          Bridge.correct, on gs'
Cfg.lts gs' E               ⊑  Cfg.lts gs E           Ssa.correct                       (PR 5)
Cfg.lts gs E                ⊑  Lc.lts lcs E           Linearise.correct
Lc.lts lcs E                ⊑  C.openLTS …            Lower.correct
```

the first (emission) a `RefinesBy` up to the ABI event relation
(`Abi.EvMatch`), the others each a `Refines`, chained in
`Main/Compose.lean`, as today: the `Refines` links with one another by
`Sem.Refines.trans`, and the emission link with their composite by
`Sem.RefinesBy.trans_refines`. Every new link is between two instances of one existing
semantics, from initial states of the same shape (`(.wait [] m₀, [])`,
`Mx.init FL f₀`), so the links need no new semantics and no trusted
definition.

### 8.2 The premises the existing lemmas take, for the new programs

* **The memory bridge on `gs'`** takes `ProgOk gs'`, `FuncSymsUnique
  gs'`, `FreshAllocs' gs' E m₀`, `InitRel gs' FL m₀ f₀` and `ImageAreaOK`.
  Construction changes only blocks' parameters, instruction operands and
  destinations, and edge arguments: names, symbols, globals,
  declarations, slots, calls' signatures and returns' types are the
  same, so `ProgOk`, `FuncSymsUnique`, `InitRel` and `ImageAreaOK` are
  transported by lemmas that the functions' "skeletons" are equal.
  `FreshAllocs'` is about every reachable output state, but a
  backward simulation alone does not relate them all: `BSim.star` may
  stop matching once the source goes wrong (undefined behaviour, or a
  broken environment contract, `VerifiedCCSpec/Sem/Behaviour.lean`), and
  the target may run on. So PR 5 owes an explicit **reachability lemma**,
  `Ssa.reach`: every state reachable in the output is related, by
  `Ssa.correct`'s relation, to a state reachable in the input with the
  same memory and the same slot instances at the same `alloc` (the
  output takes a step only where the input takes the matching one:
  construction changes no memory operation), and likewise for the
  separate `Ssa.addEntry`, whose new entry block only jumps. It gives
  `FreshAllocs'` on the output from `FreshAllocs'` on the input, as
  `Linearise.freshAllocs` follows from `Linearise.reach`.
* **Selection on `gs'`** takes `Cfg.Ok` and `ShapeExtra` of `gs'`:
  construction keeps `Cfg.Ok` (new parameters at their arguments' types)
  and `ShapeExtra` (distinct parameters, edge arguments that are
  temporaries); `Compile.checkLinearised` moves after construction, and
  totality owes it from the two preservation lemmas (8.3).
* **Emission on `ms₂`** takes `Mx.Ok`, `IfaceMx` (function names,
  parameter widths and signatures: untouched by renaming and
  destruction), and for totality `NamesOk'` and `unitChecks`, all
  register-blind or label-blind, transported by lemmas about `rename`
  and `Destruct.func`. Emission's `layout_wf` and `bridge_init` are about
  the emitted objects and the link, and are restated for `ms₂`.
* **The interface and the data image** (`Main/Compose.lean`
  `iface_lower`, `Main/DataImage.lean`) are about the prepared units of
  8.1's chain, the units emission takes: `(selUnits … (lcs.map
  middle)).map prepare` (selection with each unit's rules and mode, `selectWith`,
  after `middle`, then allocation and destruction; before milestone 8's
  PR 1a, `prepare (select (middle q))`).

### 8.3 The pipeline and totality

```lean
def compileWithPasses (ps : List Opt.Pass) (B : Backend) (o : Opts) (p : Ast.Program) :
    Except CompileError B.Obj := do
  let lc ← lowerFor B.cTarget p   -- the back end's C-level target (milestone 13's R3)
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt ps o.optLevel) (ssa (IR.Cfg.prune (linearise lc)))  -- the level's passes
  let g := IR.Cfg.prune r.1      -- milestone 9's prunes (VLA.md 4.3): identity on static units
  checkLinearised B g            -- B.ready, then progExtra (milestone 13's R1), then Cfg.DynOk, after the passes
  let obj ← B.emit o (B.select o g)  -- x64.emit = emit o (destruct (alloc m)) place; select o = selectFor o
  pure (B.report obj r.2)
-- compileWith B o p := compileWithPasses Opt.schedule B o p
```

The allocator and destruction live inside `Backend.x64.emit`, as
COMPILER-ARCH.md 6 planned, so `Backend` keeps its fields. Each pass is
total and has no error branch, so `Main.compile_total` needs only the
preservation lemmas: `Cfg.Ok`, `ShapeExtra` (the proposition x86-64's
`ready` decides: `ShapeExtra.check_iff`, and `checkLinearised_ok` for
the whole check; carried in its strict form `ShapeExtraI`, which gives
it, `ShapeExtraI.toShapeExtra`) and `progExtra` through `ssa` and the level's passes
(for `checkLinearised x64`, whose rows 8 and 9 in `docs/COMPLETENESS.md`
stay, now after construction and the passes; `Proof.Opt.middleAt_x64`),
and `Mx.Ok`, `NamesOk'`, `unitChecks` through
`Alloc.unit` and `Destruct.unit`. The compiler's schedule's passes
(`Opt.schedule`, through `compileWith`) also add no reference
(`Opt.run_refs`), which carries the reference facts of
emission's name and call checks on the selected unit, stated over the
references the lowering gave; and they preserve `Pre`
(`Opt.run_pre`), which supplies the call and return typing. Together
these give `Proof.Emit.post_good`; placeability is separate, a fact of the
emitted sections (`Placeable.emitUnit_placeable'`).

Each pass enters the pipeline in the PR that proves it, replacing the
previous behaviour (in milestone 7 there was no option: an option would
need both branches proved, and the unproved branch would be the one in
use). Since milestone 8's PR 1a the optimisation level is such an
option, for selection's optional rules and compare-and-branch mode
(`Select.correct_units` over each unit's `rulesFor` and `cmpBrFor`), and since PR 1c for the middle end's passes
too (`Opt.run_refines`, `Opt.middleAt_x64`; docs/design/OPT.md): both
branches of each are proved. `compileWithPasses` also takes any pass
list, which tests use to supply unchecked passes (a pass adding a
reference to slot 999 is refused by `Backend.ready`, `noShape` in
tests/lean/DriverTests.lean); the general preservation results hold
only for passes that meet their obligations. The main
theorems stay proved at every merge.

## 9. The baseline

Before any of this changes the generated code, `scripts/codegen-baseline.sh`
(its own PR, #184) measures it on the existing test corpus: every C source under `tests/`
(except generated output, intake rejections and build-system
fixtures) and the difftest generator's programs at seeds 1 to 50, with default features and with
`+loops,+switch,+goto`. Per file it records whether `lean-cc` accepts
it, the object's `.text` size, and the median over three compilations of
the `compileUnit` pass (`--time-report`) and of the whole invocation.
The result at the base of this series, `bench/results/codegen-baseline.tsv`
and its summary in docs/BENCHMARKS.md (*Code size and compile time on
the test corpus*), are #184's deliverables, together with the script. Every later PR in the
series reruns it and reports the change; `compileUnit` is one pass in
the time report, so the per-pass split inside it is a follow-up for the
driver.

## 10. The pull requests, in dependency order

The allocator's correctness depends on nothing else here, construction
costs code until destruction and allocation exist (3.2), and emission's
generalisation is the largest proof, so the order is:

1. **This design and the sources** (`docs/design/SSA.md`,
   `docs/SOURCES.md`). No compiler change.
1b. **The baseline** (#184: `scripts/codegen-baseline.sh`,
   `tests/bench-smoke.sh`, `bench/results/codegen-baseline.tsv`,
   `docs/BENCHMARKS.md`). No compiler change; it lands before PR 2b,
   the first that changes the generated code.
2. **Liveness and the allocator**: the generic solver (A1), `Mx`
   liveness, interference, biased greedy colouring (A2),
   `Mx.Func.rename` and `Alloc.correct` (A3). The pass lands proved but
   outside `compileUnit`.
2b. **The allocator in the pipeline**: `compileUnit` emits the allocated
   units with `spillAll` on colours; totality (A4), and the
   emission-side composition lemmas (layout, interface, data image,
   totality), today stated for the selected units, generalised to the
   allocated ones. In the pipeline: frames shrink and spill slots are renumbered, so
   `.text` changes too (smaller frame adjustments, stack offsets that
   fit shorter displacements: `Backend/X64/Frame.lean`), though every
   register is still spilled; the baseline table is remeasured. (Split from PR 2 because the generalisation touches about
   a hundred lemma statements.)
3. **Emission with registers** *(proved)*: `EmitCorrectStatement` and emission's
   totality for every `Assignment.Valid` assignment; `place` (A5). In
   the pipeline: colours in callee-saved registers. The first large
   code-size change. Its tests include an emitted `Mx` fixture with
   explicit valid assignments in which a caller's value live across an
   inner call and the callee's write share one callee-saved register.
   The fixture checks the caller's value after the inner call, and a
   foreign (C) caller's sentinel in that register after the outer
   return.
4. **Destruction** *(proved)*: edge splitting, sequentialised parallel copies,
   coalesced copies dropped, `Destruct.correct`. `Linearise` produces no
   block parameters and no edge arguments today, so no C program reaches
   the new copy and edge-splitting code before PR 5; the PR adds direct
   `Mx` tests: a back-edge swap of two parameters (a cycle that needs the
   scratch colour), an acyclic dependency (`p ← q, r ← p` with distinct
   initial values: `r` must get the old `p`, which emitting the copies
   in list order would get wrong) and a conditional edge with arguments
   whose copies must run only when that edge is taken.
5. **SSA construction** *(proved; 3.4)*: `Cfg` liveness on the shared solver, `ssa`,
   `Ssa.Consistent`, `Ssa.correct`, the consistency theorem, the bridge's
   premises on `gs'`; `Cfg.Ssa` and `Ssa.check` with its soundness proof.
   Its end-to-end tests include `d ? 100 / d : 210 / (5 - d)` at `d = 0`
   and `d = 5`. Both runs are defined, and evaluating the arm not
   selected divides by zero in either. Only the selected arm may be evaluated (C17 6.5.15p4), so an
   arm's computation must not move into the eagerly evaluated edge
   arguments.
6. **Selection from rules**: `Rule`, `Pat`, `RuleSound`, the baseline
   rules, `Sigs.all`, `sigs_complete` and `coverage`, the tiler,
   `Select.correct` over rules, entry zeroing of only the temporaries
   live at the entry (5.4) with `solve_least`; the first optional
   rules, measured. Split as 6a (the rules, the baseline and the tiler,
   code unchanged; *proved*), 6b (live-entry zeroing and `solve_least`;
   *proved*) and 6c (the first optional rules: a constant or scaled
   `ptrAdd` offset, a constant left operand; *proved*); see 6.3 and 5.4,
   *As implemented*. Per-function scratch registers moved to PR 7.
7. **Per-function scratch registers** (S3, 5.4; moved here from PR 6
   as this PR's prerequisite: machine SSA needs them), then
   **`Ssa.construct_ssa`** and the dominance-order colouring, the
   prerequisites of milestone 8's SSA passes. Split as 7a (per-function
   scratch numbering only; 6.3, *As implemented*; #259), 7b (the
   dominance-order colouring alone; 5.2, *As implemented*; #272) and 7c
   (`Ssa.construct_ssa`, *proved*; 3.5, *As implemented*: one definition
   per version from the certificate's numbering, and dominance by
   induction on paths from the proved consistency and liveness), in that
   order.
   The colouring changes
   only the visiting order. Optimality is guaranteed for the full
   interference graph, but the allocator colours the copy-aware graph
   with a bias (5.3), so its colour count stays a measured quality
   property.

Each PR records its effect on the baseline (code size and compile time)
in its description and in docs/BENCHMARKS.md.

## 11. Left out, deliberately

* Live-range splitting, rematerialisation and spill-cost refinements:
  milestone 8, behind the same allocator proof.
* Caller-saved registers for values not live across calls (5.3).
* Iterated register coalescing (George and Appel) and optimal
  coalescing: measured first, in milestone 8.
* Cross-instruction selection patterns (6.3): milestone 8.
* Slot promotion (`mem2reg`): milestone 8, the first client of
  construction (3.2).
* The proof that Cytron et al.'s placement is minimal, or that step 4
  reaches it on reducible graphs: a quality property, measured (the
  number of block parameters is in the tests), not proved.
