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

It is designed from PLAN.md (*The compiler*, *Testing* items 7 and 9,
milestones 7, 8, 9, 10 and 11), `docs/design/COMPILER-ARCH.md` (sections
1, 3, 4 and 6), `docs/design/SSA.md`, `docs/BENCHMARKS.md`,
`docs/TRACKER.md` and the code of this repository. The algorithms are
textbook ones, from the sources recorded in `docs/SOURCES.md`: Wegman and
Zadeck for sparse conditional constant propagation, Granlund and
Montgomery for division by constants, and Muchnick, Cooper
and Torczon, and Rastello and Bouchez Tichadou for copy propagation, dead
code elimination, value numbering, loop-invariant code motion, strength
reduction, inlining and tail calls. No other compiler, verified compiler,
formal semantics, or paper about a verified compiler was consulted. GCC is
used only as a black box, as the baseline (`gcc -O0`, `gcc -O1`) and to
estimate the effect of keeping locals in memory (section 3.1).

**No statement change.** The statements in
`VerifiedCCSpec/Correctness.lean` are unchanged by everything planned
here. One trusted definition changes: `Compile.Opts`
(`VerifiedCCSpec/Compile/Error.lean`) gains the optimisation level
(decision F2). The statements already quantify over every `Opts`, so the
main theorems then cover every level with unchanged text. The C semantics,
the target lifting and the totality premises are unchanged. If a later
step finds that it needs a change to statement text, it stops and asks
first; such a change waits for Kim's review.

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
   │     copy propagation, slot promotion, SCCP, DCE, GVN, LICM, inlining, …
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
3. **An optional selection rule, or a change to emission**: no new link.
   An optional rule is proved against Kraken by `RuleSound` and covered by
   `Select.correct` over rules (SSA.md, section 6). A change to an emitted
   sequence is proved inside `Emit.correct` (SSA.md, section 5.6). Strength
   reduction, addressing modes and direct branches live here.

### Decisions

* **F1. Passes go between SSA construction and the checks after the
  middle end.** `Compile.middle o lc = Opt.run o (ssa (linearise lc))`.
  `checkLinearised` stays where it is, after the last pass, so its row in
  `docs/COMPLETENESS.md` is unchanged and totality owes its two checks
  through every pass (section 2.4).
* **F2. The optimisation level is part of `Opts`.** PLAN.md asks that
  `-O0` run no optional optimisation, and that the driver accept `-O`,
  `-O1` and `-O2` (docs/DRIVER.md, the `optLevel` row). The driver already
  records the level (`Driver/Flags.lean`, `Codegen.optLevel`), but the
  compiler cannot see it. `Compile.compileUnit` is the function the
  theorems are about, so a level that chose another function would put
  the compiled code outside the theorems. PR 1 therefore adds
  `optLevel : OptLevel` to `Compile.Opts` in
  `VerifiedCCSpec/Compile/Error.lean`, a compiler-side option like
  `unitTag`. `OptLevel` has one value for each level the driver accepts
  (`O0`, `O1`, `O2`, `O3`, `Os`, `Og`), so that no level is silently
  identified with another in the trusted type. The statements quantify
  over `Opts`, so `Correctness.lean`'s text is unchanged and the proofs
  cover every level (settled ruling 3; the same holds for the code-model
  field of PR #266). Until a level gets its own pass list, every level
  other than `O0` runs the same passes. `Opts.TagOk` does not mention the
  level.
* **F3. `-O0` means no `Cfg` pass, no `Mx` pass and baseline rules
  only.** The optional selection rules (SSA.md, PR 6c) are optional
  optimisations, so at `O0` the tiler gets an empty list of optional
  rules. Changes to emission (direct branches, operands in place) are not
  optional: they change the one emission that every level uses, as the
  milestone-7 emission with registers did.
* **F4. Backward simulations throughout** (COMPILER-ARCH.md, D6). Every
  `Cfg` and `Mx` pass is proved by a `Sem.BSim` from the output to the
  input, then `BSim.refines`. A forward simulation would need determinism
  of the target, and `Cfg.lts` is not deterministic: the environment, the
  memory model's address choices and evaluation order are choices. There
  is no determinacy or receptiveness lemma to flip a forward simulation,
  and none is planned.
* **F5. A pass is proved, or checked by a proved validator, never
  trusted.** Section 2.3 gives the shape of each. A pass that decides to
  do nothing returns its input, which is an explicit "no change"
  decision (PLAN.md, *Verified optimisation*).
* **F6. No error branch.** Every pass is a total function. A validator's
  rejection is a fallback to the pass's input, not an error. A malformed
  certificate is made unrepresentable by the certificate's type where
  possible. Where a residual shape check remains, its failure is an
  internal error with a row in `docs/COMPLETENESS.md` and a proof that it
  is unreachable, as PLAN.md asks.
* **F7. Every pass keeps the units' headers.** The headers are the
  target, the ordered symbol list, the globals and the declarations, and
  for each function its name, signature, slots and parameters, in order.
  `Cfg.funcIn`, the bridge's `InitRel`, `FuncSymsUnique` and the layout,
  the interface and the data image (`Main/Compose.lean`,
  `Main/DataImage.lean`, `Proof/Iface/*`) are stated through these
  headers (`middleFunc_name`, `middleFunc_slots`, `syms_middle`, …). If
  every pass keeps them, those lemmas carry over unchanged. Inlining is the
  one planned pass that changes them, because a caller gains its callee's
  slots, and its PR generalises those lemmas (section 3, item M9).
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
output: the facts the rest of the chain needs. -/
structure Opt.Pre (g : Cfg.Unit) : Prop where
  ok     : Cfg.Ok g                                    -- selection, the bridge
  nodup  : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup   -- Ssa.correct, selection
  shape  : X64.Select.ShapeExtra g                     -- checkLinearised
  prog   : progExtra g = true                          -- checkLinearised, Bridge.ProgOk

structure Opt.Pass where
  name   : String
  func   : Cfg.Unit → Cfg.Func → Cfg.Func
  /-- F7: the header of every function is kept. -/
  header : ∀ g f, Opt.Header (func g f) = Opt.Header f
  pre    : ∀ g, Opt.Pre g → Opt.Pre (Opt.Pass.unit func g)
  /-- The new link of the chain. -/
  correct : ∀ gs E m₀, (∀ g ∈ gs, Opt.Pre g) →
    Sem.Refines (Cfg.lts (gs.map (unit func)) E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])
  /-- The bridge's premise about the output's reachable states. -/
  fresh  : ∀ gs E m₀, (∀ g ∈ gs, Opt.Pre g) →
    Bridge.FreshAllocs' gs E m₀ → Bridge.FreshAllocs' (gs.map (unit func)) E m₀
```

`Opt.run o` runs the pass list of `o.optLevel` in order (`[]` at `O0`).
`Opt.run_refines`, `Opt.run_pre`, `Opt.run_header` and `Opt.run_fresh`
*(to prove, PR 1)* compose the fields over the list by
`Sem.Refines.trans`, so a later PR adds a pass by adding it to the list,
with no change to `Main/Compose.lean`. `ShapeExtra` is the x86-64
selection's own premise, so `Pre` is the x86-64 instance. A second back
end (milestone 13) states its own `Pre` with the same fields.

**How a pass joins the chain.** SSA.md 8.1's chain gains one link, in
`Main/Compose.lean`, between the bridge and SSA construction:

```
Cfg.flatLTS gs₁ FL   ⊑  Cfg.lts gs₁ E     Bridge.correct, on gs₁ = gs'.map (Opt.run o)
Cfg.lts gs₁ E        ⊑  Cfg.lts gs' E     Opt.run_refines                  (new)
Cfg.lts gs' E        ⊑  Cfg.lts gs E      Ssa.correct
```

The bridge's premises on `gs₁` come from the contract:

| Premise | From |
|---|---|
| `ProgOk gs₁` | `Pre.ok` and `Pre.prog`, as `Main.progOk_of_pipeline` does today |
| `FuncSymsUnique gs₁`, `InitRel`, `ImageAreaOK`, the layout's well-formedness | the headers (F7), through the existing lemmas about `middle` |
| `FreshAllocs' gs₁ E m₀` | `Opt.run_fresh` |

Selection's premises, `Cfg.Ok` and `ShapeExtra`, are `Pre.ok` and
`Pre.shape`. `Main/Theorems.lean` proves the four statements of
`Compile.compileObj` as before. Its type, `Compiler`, is unchanged, so
`scripts/CheckStatementType.lean` is unaffected. The statement-deps
goldens move with `Opts`, as they move with every trusted change.

### 2.2 `FreshAllocs'` without a reachability lemma

`Bridge.FreshAllocs'` says that in every state the output can reach, an
`alloc` finds no live instance of its slots. SSA construction proves it
by `Proof.Ssa.reach`: every reachable output state is related to a
reachable input state, because the output takes a step only where the
input takes the matching one. That argument fails for any pass that
removes undefined behaviour. Examples are dropping a dead `x := a / b`,
folding a branch on an indeterminate value, or evaluating a substituted
expression later than the source did. After such a change the output
can run past the point where the input went wrong, so `BSim` is still
sound there (its `SilentBad` escape), but the output's later states have
no reachable input state to inherit freshness from.

So the framework provides a second route, proved once *(to prove, PR 3)*.
A decidable **slot discipline** on a unit, `Opt.SlotDisc`, is a function
from labels to the set of live slot instances that is consistent on every
edge, has `alloc ss` only of slots not in the set (and `ss` without
duplicates), and `free ss` only of slots in it. Then `SlotDisc g →
FreshAllocs' [.., g, ..] E m₀` for every environment, by induction on the
output's own executions, with no reference to the input. `linearise`'s
output satisfies it because `Lc`'s scopes nest. A pass that keeps every
`alloc` and `free` where it was, and adds no path, keeps it. A pass
whose output fails it takes "no change". A UB-preserving pass (one whose
output steps only where its input does) may keep using the reachability
route instead.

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
def run (g : Cfg.Unit) (f : Cfg.Func) : Cfg.Func :=
  let (f', c) := transform g f
  if check f f' c then f' else f      -- rejection: no change, counted
```

`check_sound : check f f' c = true → Opt.LocalSim f f' c` *(to prove,
per pass)*, and one generic theorem gives the `BSim` from `LocalSim`. A
dataflow certificate is the analysis's fact at the start of each block.
The checker verifies, in **one pass over the blocks**, that these facts
are a post-fixpoint of the transfer functions and that each rewritten
instruction is justified by the fact at its point. It never iterates.
The analysis, which iterates, is native unverified code. Only its
completeness is at stake, and that is tested, not proved: PLAN.md's
*Testing* item 7 asks for zero validator rejections across the whole test
suite. A rejection is therefore reported, never silent. `X64.Obj` gains
a compiler-side field with each pass's counts of rejections and "no
change" decisions, which `Obj.toObject` forgets as it forgets the frames.
The driver reports them with `--time-report`, and the test harnesses fail
on a non-zero rejection count.

**Which to choose.** A validator is cheaper to prove where the analysis
is a fixpoint computation (SCCP, available copies, value numbering,
loop structure). Proving the algorithm itself would mean proving a
worklist's termination and its result's fixpoint property for each
lattice. Checking a post-fixpoint is a local argument about one block at
a time. A pass whose analysis is already proved (liveness), or that has
none, is proved outright. Each pass's choice is in section 3.

**The relations.** Most passes need only one of three relations, which
PR 1 and PR 4 provide once:

* **Equal states up to temporaries** (`Opt.TEq`): equal memories,
  environment state and logs; activations equal except for temporaries
  and code. The temporaries agree on every temporary live at the current
  point, as `Select.RS` already does on flat memory (SSA.md 5.4). This is
  the relation for copy propagation and dead code elimination.
* **Facts at points** (`Opt.FactSim`): `TEq`, plus a certified fact at
  the current point that holds of the source's temporaries (an equality
  `x = y`, a constant `x = c`, an available expression). The validator's
  post-fixpoint check maintains it. This is the relation for SCCP,
  available copies, value numbering and LICM.
* **Memory equal except unobservable contents** (`Opt.MEq`, PR 5): equal
  block structure and addresses, equal contents everywhere except the
  bytes of promoted slots' current instances. On the target side those
  bytes are never read, because the promoted slot's address appears
  nowhere but in the accesses that promotion rewrote. This is slot
  promotion's relation (M3).

**What SSA gives a pass.** `Ssa.construct_ssa` proves `Cfg.Ssa` of the
construction's output when the input's floating temporaries are already
in SSA form (`FloatSsa`, SSA.md 3.4), which the pipeline does not
establish. Floating temporaries are not renamed until selection accepts
floating block parameters. Passes that rely on single definitions and
dominance therefore use **SSA of the non-floating temporaries**,
`Cfg.SsaInt`. Its proof is `construct_ssa`'s argument restricted to the
non-floating temporaries, which needs no `FloatSsa` *(to prove, PR 4)*.
They touch no floating temporary. PR 4 also proves the **SSA value
lemma** *(to prove)*: in a `Cfg.SsaInt` function, at a reachable point
that a pure definition `x := e` dominates, `x` holds the value `e` has
there. The operands' definitions dominate the definition, and a path
that re-executes an operand's definition must pass `x`'s definition again
before it reaches the point. This is the fact that copy propagation,
value numbering and LICM use. A pass that consumes `Cfg.SsaInt` either
proves that its output keeps it, or comes before the passes that need it.
Construction may also be rerun, as slot promotion does (M3). It is
proved for every `Cfg.Ok` input with distinct block parameters
(`Ssa.correct`).

### 2.4 Totality

Every pass is total and has no error branch (F6). `Main.compile_total`
needs only `Opt.run_pre`. `Pre` contains `Cfg.Ok`, `ShapeExtra` and
`progExtra`, the facts the checks after the middle end and selection
take. A pass that cannot keep `Pre` for some input returns that input
unchanged, so `pre` is always provable. `docs/COMPLETENESS.md` gains no
row unless a pass keeps a residual certificate-shape check (F6).

### 2.5 An `Mx` pass

The same contract on `Mx`: `Mx.Ok`, `NamesOk'` and the unit checks as
`Pre`, a `BSim` on `Mx.lts`, and the headers kept (function names,
parameter widths, signatures: what `IfaceMx` and emission's checks read).
Its link goes between `Select.correct` and `Alloc.correct` in the chain.
No such pass is in the first repertoire. It is the home of later
machine-level clean-ups (section 3, item B6).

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
are counted with direct branches already substituted (the next
paragraph), so they show the instructions that remain.

Even with direct branches, `lean-cc` executes 3 to 9 times the
instructions of `gcc -O0` (5 to 20 times those of `gcc -O1`), at a high
rate of instructions per cycle. In its static code, 42 % of
instructions are register-to-register moves, 8 % compute a slot's
address with `lea`, 7 % are 32-bit zero-extensions (`movl %eax, %eax`),
7 % load a constant into a register, and every jump is `lea r11; jmp
*r11`. A conditional branch is `lea; lea; cmp; cmov; jmp *r11` after a
`setcc` and a compare with zero. Three experiments on the same programs
separate the causes. All three are rewrites of the emitted assembly or
of the C source, made only to estimate, and each output was checked
against `gcc -O1`:

* **Direct branches**: rewriting each `lea; jmp *r11` to `jmp l`, and
  each `cmov`-selected target to `jcc l_false; jmp l_true`, takes the
  geometric mean from 8.79 to **6.31** (−28 %). Also dropping the jumps
  to the next block changes nothing measurable (6.36).
* **Identity conversions**: also dropping `movq %rX, %rax; movl %eax,
  %eax; movq %rax, %rX`, an integer conversion between equal types whose
  operand and result share a register, takes the geometric mean from 6.17
  to **5.40** (−12 %; 8–25 % fewer instructions). This was a second run,
  in which direct branches alone gave 6.17. Lowering emits these conversions for C's
  usual arithmetic conversions. In the `Cfg` of `s += x * 8 + i` they are
  two of nine instructions.
* **Locals in memory**: compiling the same sources with `gcc -O1` and
  every local `volatile` costs **1.59×** against `gcc -O1` (worst
  `isort`, 3.26×), most of `gcc -O0`'s 1.79× in that run. `lean-cc`
  keeps every C local in a slot (COMPILER-ARCH.md, D2), so slot promotion
  is the largest middle-end item.

What remains after those three is instruction overhead in selection and
emission. Every operand is copied through `rax` or `rcx`, every
constant is materialised, every result is copied back, and there are no
immediate or memory operands. The middle-end passes cannot remove it. So
the repertoire has a **back-end track** (B) next to the **middle-end
track** (M). The two touch different files and proofs and can proceed in
parallel, one agent per PR.

### 3.2 The ordered repertoire

Proof cost is low, medium or high, relative to milestone 7's PRs: low is
an `Opt.TEq` simulation with local obligations, medium is a new relation
or a validator with a lattice, and high is a change to the memory
relation, to the frames or to the Kraken-level proof. Expected benefits
are the estimates above, or reasoned where no estimate exists. Each is
replaced by a measurement in `docs/OPTIMISATIONS.md` when its PR lands.

| # | Optimisation | Where | Expected benefit | Proof | Cost |
|---|---|---|---|---|---|
| M1 | Copy propagation of copies and identity conversions, and removal of dead copies | `Cfg` pass | about 10 % fewer instructions and 10 % less time (the identity-conversion estimate) | validated: available-copies certificate, `Opt.FactSim` | low |
| B1 | Direct branches (`jmp rel32`, `jcc rel32`) | emission | 28 % less time (estimate); conditional branches from 21 to 11 bytes | inside `Emit.correct` | medium |
| M2 | Slot discipline and the SSA value lemma (no code change) | proofs | none by itself: it enables M4–M8 | proved | medium |
| M3 | Slot promotion of scalar locals whose address does not escape, then construction rerun | `Cfg` pass | the largest middle-end item: of the order of the 1.59× that memory locals cost `gcc -O1` | proved: `Opt.MEq`, a liveness side condition | high |
| M4 | Forward substitution of single-use pure temporaries, dead code elimination, a comparison folded into its branch | `Cfg` pass | larger trees for the tiler, fused `cmp; jcc`; medium | proved: `Opt.TEq`, liveness; UB removed, so slot discipline | medium |
| M5 | Sparse conditional constant propagation (SCCP), with branch folding and unreachable-block removal | `Cfg` pass | small before M3; medium after it and inlining | validated: lattice certificate and executable edges | medium |
| B2 | Strength reduction: division and remainder by constants, multiplication by powers of two | optional rules | large on division-heavy code (`collatz`, digit printing), none elsewhere | `RuleSound` against Kraken | medium |
| B3 | Operands in place and the result convention: register homes used directly, redundant zero-extensions dropped | emission | large: most of the 42 % moves and 7 % zero-extensions | inside `Emit.correct` | high |
| M6 | Global value numbering / common subexpressions | `Cfg` pass | medium: repeated address arithmetic (`v + 4 * j` twice per `isort` iteration) | validated: value-number certificate, SSA value lemma | medium |
| M7 | Loop-invariant code motion and induction-variable simplification | `Cfg` pass | medium on loops, after M3 | validated: loop and preheader certificate, SSA value lemma | medium |
| B4 | Caller-saved registers for values not live across calls; rematerialisation of constants and symbol addresses; live-range splitting | allocator, emission | medium: fewer spills and saves (only six callee-saved registers are allocated now, SSA.md 5.3) | behind `Alloc.correct` and `Emit.correct` | medium |
| M8 | Dead store elimination and scalar replacement of aggregates | `Cfg` pass | small to medium, after M3 | `Opt.MEq` | high |
| M9 | Inlining, with a size model, of functions known to bind locally | `Cfg` pass (unit-level) | low on the micro suite; medium on real code (Lua, SQLite helpers), and it enlarges every other pass's scope | proved: two activations against one; changes headers (F7) | high |
| B5 | Tail calls | new terminator through `Mx` and emission | low: few calls in the suite are in tail position | new `Mx` and Kraken obligations | high |
| B6 | Later, each measured first: if-conversion to `cmov`, jump threading, block layout, unrolling, iterated coalescing | various | unknown; block layout measured at zero (B1's estimate) | per item | — |

**Why this order.**

1. **M1 first.** It has the best ratio of benefit to proof cost. It
   removes a measured 10 % with the simplest relation, it needs no SSA
   fact and no memory reasoning, it removes no undefined behaviour
   (copies and identity conversions never fail, so the reachability
   route for `FreshAllocs'` still works), and it gives the framework of
   PR 1 a real client. The framework must exist before any pass, and a
   framework without a client would go unexercised.
2. **B1 next, in parallel.** It is the largest single measured item and
   needs nothing from the middle end. Its cost is in the proofs of the
   terminator sequences and one cross-repository check (section 6).
3. **M2 before M3–M8.** Every later middle-end pass either removes
   undefined behaviour (needing slot discipline) or relies on SSA facts
   (needing the value lemma). Proving both once is cheaper than
   re-proving a special case in each pass.
4. **M3** has the largest middle-end benefit but the highest cost: the
   first memory relation above the bridge that is not equality. It comes
   after M2 because it reruns construction and its clients (M4–M7)
   become worthwhile only once locals are temporaries.
5. **M4, M5** are cheap once M2 exists, and after M3 they work on real
   variables.
6. **B2, B3** are back-end items scheduled by benefit. B3 has a larger
   benefit than any middle-end pass after M3, but its proof is the
   emission proof's, so it goes after B1 has settled the terminator
   sequences. B2 waits for the optional-rule framework of SSA.md's PR 6c.
7. **M6, M7, B4** are medium on both counts.
8. **M8, M9, B5** are high-cost items with smaller or later benefit.
   Inlining's benefit shows on real programs, which the intake does not
   yet accept (section 4).

### 3.3 The passes, one by one

**M1. Copy propagation and dead copies.** For each non-floating
`x := y`, and each `x := conv y` between equal types, a use of `x` is
replaced by `y` wherever the certificate's fact `x = y` holds. The facts
are available copies: a forward, intersecting analysis, with a fact killed
when either temporary is redefined. A definition of `x` left with no live
use is then removed. The certificate is the set of facts at each block's
start. The checker verifies the post-fixpoint and each replacement in one
pass. The relation is `Opt.FactSim` for the replacement and `Opt.TEq` for
the removal (only copies and identity conversions are removed, and they
never fail). The pass touches no floating temporary, no block parameter
and no memory instruction, so it keeps `Pre` (an edge argument that was a
temporary stays one), keeps `alloc` and `free`, and the reachability
route gives `FreshAllocs'`. It does not need SSA form. In SSA form,
which the pipeline provides for non-floating temporaries, the facts are
rarely killed. Tests: the identity conversions of `s += x * 8 + i`, a
copy whose source is redefined on one path, a loop-carried copy, a copy
into an edge argument of a conditional branch, a floating copy left
alone, and a corpus check that the validator never rejects.

**B1. Direct branches.** `Backend/X64/Seq.lean` emits jumps as `lea r11,
[rip + l]; jmp r11` and selects a conditional target with `cmov`, so
that no sequence contains a branch the assembler relaxes and sizes do not
depend on the layout. B1 keeps that property with the near forms:
`jmp rel32` and `jcc rel32` with a 32-bit displacement always, which the
asm library's encoder can choose (`X86Asm.Encode.BranchSize.near`). Each
terminator's sequence and its Kraken proof change (`Proof/Emit/Seq*`).
The linked-image check already compares resolved branch targets (PLAN.md,
*Testing* item 6). A jump to the next block is kept: removing it would
make code size depend on layout and measured nothing.

**M2. Slot discipline and the SSA value lemma.** Proofs only (sections
2.2 and 2.3): `SlotDisc` with its checker and `SlotDisc → FreshAllocs'`,
`Cfg.SsaInt` of construction's output without `FloatSsa`, and the value
lemma. Tests: the slot-discipline checker accepts every corpus unit and
rejects a hand-built `alloc` inside a loop without a `free`.

**M3. Slot promotion.** A slot is *promotable* when it is not floating,
every access to it is a whole `load`, `store` or `init` of one
non-floating scalar type whose size is the slot's, and its address
`.slot s` appears nowhere else: not in pointer arithmetic, comparison or
conversion, a call, a copy, or a stored value. Then no pointer to the
current instance exists anywhere, by provenance (the address is never
revealed). The environment cannot reach it, and no other function can.
Each access becomes a temporary's definition or use. A parameter's slot
is read once at the entry. Construction then reruns, putting the new
temporaries in SSA form (SSA.md 3.2, written for this client). The side
condition that makes the stale value harmless is that **the promoted
temporary is not live just after any `alloc` of its slot**: on every path
from an `alloc`, a store comes before a load. This is checked with the
proved liveness of the promoted function. Without it, a fresh instance in
a loop would read the previous iteration's value where the source reads
an indeterminate one. With it, the source never reads the indeterminate
contents, and the load-after-store lemma at one type *(to prove)* gives
the value the temporary holds. The relation is `Opt.MEq`. The `alloc` and
`free` stay, so the frame is unchanged and slot discipline holds; removing
the now-unused slots (smaller frames) is part of M8. The concurrency
obligation is trivial: a promotable slot is never shared (section 6).

**M4. Forward substitution and dead code.** A pure, non-floating
temporary with exactly one use, in the same block and with no
intervening redefinition of its operands, is substituted into its use, so
the tiler sees `branch (x < y)` rather than a `setcc`, a compare with zero
and a branch, and sees `store p (a + b * 8)` as one tree. A pure
instruction whose result is not live is removed. Both can remove or delay
undefined behaviour (a division that is never evaluated, or is evaluated
later), so the pass relies on slot discipline (M2) rather than
reachability. The relation is `Opt.TEq`. `BSim`'s `SilentBad` escape
covers the source's earlier failure, because the source's failure is
silent at the related pair (no event comes between it and the pair).

**M5. SCCP.** Wegman and Zadeck's algorithm over non-floating
temporaries: a lattice of unknown, a constant bit pattern, and varying,
with executable edges. The certificate is each temporary's lattice value
and the set of executable blocks. The checker verifies that every
definition in an executable block evaluates, under the certified
constants, to its temporary's certified value; that every edge out of an
executable block whose condition is not a certified constant is
executable; and that each folding is justified. An indeterminate value
(`.undef`) is never folded to a constant. An operation that is undefined
on constants (signed overflow, a division by zero) is left unfolded.
Folding a branch and dropping blocks that no executable edge reaches
changes the graph, so the pass relies on slot discipline. This replaces
the milestone-2 spike's toy constant propagation (`Spike/ConstProp.lean`,
COMPILER-ARCH.md section 5).

**B2. Strength reduction** as optional selection rules: unsigned
division and remainder by a constant through a high multiplication and
shift, signed ones with the correction step, and multiplication by a
power of two as a shift or `lea`. Each is a `Rule` with its side
condition and its `RuleSound` proof against Kraken (SSA.md 6.1). Off at
`O0` (F3).

**B3. Operands in place.** Emission reads an operand from its home
register directly and writes the result to its home, instead of copying
through `rax`/`rcx`, and drops a zero-extension where the result
convention (`Seq.lean`: a 32-bit result is already zero-extended) makes
it a no-op. It is a change to every sequence and to its proof, so it goes
after B1 and is split by instruction class.

**M6. Value numbering.** Dominator-based global value numbering over pure
non-floating expressions. A later occurrence of an available expression
is replaced by the earlier temporary. The certificate is the replacement
map with, for each entry, the earlier definition. The checker verifies
dominance (from the certificate's dominator tree, itself checked against
the edges) and syntactic equality of the expressions after
substitution. The SSA value lemma gives the equality of values. Pointer
instructions (`ptrAdd`, `ptrCmp`, …) are memory-model operations, not
expressions, and are excluded until a later PR shows that two
evaluations of them agree.

**M7. LICM and induction variables.** Pure, non-failing, non-floating
expressions whose operands are defined outside a loop are hoisted to a
new preheader. Failing ones stay, unless the loop provably executes them
on its first iteration. The certificate is the loop's blocks, header and
preheader. Induction-variable simplification rewrites an address
recomputed from the loop counter (`v + 4 * j`) into an incremented
pointer where the increment stays in bounds of the object. That is a
memory-model fact (`ptrAdd` in the C semantics), so this part is
validated against the loop's bounds certificate, or left for later.

**M8. Dead stores and aggregates.** Removing a store that no load can
observe, and splitting an aggregate slot into scalars, both extend
`Opt.MEq`. Removing an unused slot changes the frame and the block
allocation, and is the first pass to need a memory relation that maps
blocks, so it comes last in the middle-end track.

**M9. Inlining.** The callee's body is copied into the caller, with the
callee's slots renamed into fresh caller slots and its parameters passed
through stores to their slots (then promoted by M3). The relation maps a
source activation pair, caller and callee, to one target activation, and
the internal call to silent steps (calls between our units have no event,
COMPILER-ARCH.md D1). A callee is inlined only when it is known to bind
at run time to this definition (PLAN.md). In the first version that
means internal linkage only. Functions with external linkage follow the
code-model rules for local binding (docs/design/CODE-MODELS.md) once
those land. A callee whose address escapes keeps its own definition as
well. The size model limits growth against the code-size soft target. It
is the one pass that changes headers (F7), so its PR generalises the
skeleton lemmas. A deeper frame can only exhaust the stack sooner, which
the statements already allow as a fault after a source prefix.

**B5. Tail calls** need a terminator for a call in tail position, through
selection, `Mx` and emission. They are sound only when no pointer to the
caller's slots can be live in the callee. That holds when no slot's
address escapes, decided as for M3. Low benefit on the suite, so last.

## 4. Measurement

### 4.1 What can be measured now

`lean-cc` compiles none of the thirteen protocol workloads today. The
software tracker lists their blockers: string literals, `void *`
conversions, calls of variadic functions, floats, aggregates as values,
function pointers, further function forms, VLAs (the two Benchmarks Game
programs that need them, milestone 9), atomics (SQLite), `volatile` and
attributes (Lua), and the intake's name and bound restrictions. So each optimisation is measured on:

1. **The micro suite** (PR 1, `bench/micro/`, this repository's own
   sources, Apache-2.0). These are the six programs of section 3.1,
   written inside the current intake: integers, pointers, one-dimensional
   global arrays, loops, `switch`, calls, and output through `putchar`.
   Each is built with `lean-cc -O0`, `lean-cc -O1`, `gcc -O0` and `gcc
   -O1`, and its output is checked against `gcc -O0`'s. A script reports,
   per program, `perf stat` instructions and cycles (user space) and the
   median wall time of five runs. **Instruction counts are the primary
   local metric**: they barely depend on the host's load, which on the
   shared development host is 40 to 300 on 192 CPUs. Wall times there are
   indicative only, and so labelled. The suite grows with the intake,
   each new slice adding programs that exercise it. It is not part of
   the benchmark protocol and gets no target.
2. **The test corpus** (`scripts/codegen-baseline.sh`, SSA.md 9): `.text`
   bytes and `compileUnit` time per file, with both compilers run from
   one directory on the corpus pinned at `8460710b`, as every milestone-7
   PR reported (docs/BENCHMARKS.md). Each PR adds a row to that table.
3. **The register-allocation corpus** (`tests/regalloc-corpus.sh`):
   colours and spills, for the back-end items.
4. **Generated programs** (`tests/difftest/gen_slice.py`): every pass's
   correctness on the difftest seeds (PLAN.md, *Testing* item 1), and
   compile time on the largest functions, for the speed budget (section 5).

### 4.2 The protocol workloads

As each protocol workload enters the intake, its `lean-cc -O1` ratio
against `gcc -O1` is measured on the pinned instance under the protocol
(docs/BENCHMARKS.md, *Running*: target mode, five runs, the idle rule of
load at most 1 at the start and 2 at the end) and reported informally,
without `--targets`. The tracker shows it. From the blocker lists, the
first candidates are the Embench workloads and `bg-fannkuchredux`. The
Embench workloads wait for strings, `void *`, variadic calls, aggregates
and further function forms. `bg-fannkuchredux` waits only for VLAs, in
milestone 9.

**When the 1.15× target can first be evaluated.** `compare.py --targets`
gives a verdict only when every workload is measured: an excluded
workload fails the "no exclusions" target (docs/BENCHMARKS.md). So the
geometric-mean target, and the 2× worst-workload target, can first be
evaluated when the last workload compiles. That needs the rest of
milestone 4's language slices (strings, `void *` and pointer
conversions, varargs, floats, aggregates, function pointers, further
function forms, `volatile`, attributes, GNU extensions), and milestone 9's
VLAs (`bg-fannkuchredux`, `bg-spectralnorm`) and atomics (SQLite). The
compile-time target needs `sqlite3.c`, which needs nearly the same set.
Milestone 8 is therefore not closed by its own PRs alone: its exit
criterion, the three targets met under the protocol, is first checkable
after milestone 9's VLA and atomics slices. Its passes land before then,
each with its measured benefit on what compiles. (Question 1 in section
9 asks how this is to be recorded.)

## 5. The compile-time budget

The target is at most 3× `gcc -O1` on `sqlite3.c` (PLAN.md, *Testing*
item 9). `gcc -O1` takes 7.74 s there on the pinned machine
(docs/BENCHMARKS.md, *Sample results*), so `lean-cc -O1` has **23.2 s**,
measured from source to object.

What the existing pipeline already uses, measured locally and
**non-protocol** on five generated programs (`gen_slice.py`, seeds 1–5,
`+loops,+switch,+goto`, 14–22 KB each):

* a fixed start-up of 1.7 s (`lean-cc --version`), about 0.22× of the
  `sqlite3.c` budget;
* the frontend, `compileUnit` and the assembler together at 2.0–2.7× the
  time of `gcc -O1 -c` (whose own start-up is 0.01 s), with `compileUnit`
  at about 4 µs per byte of source.

If that ratio carries over to `sqlite3.c`, the base pipeline is near
2.5×, which leaves the optional passes and their validators roughly
**a quarter of the present compile time**. Until `sqlite3.c` compiles,
that is the budget:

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
* **Per pass, reported**: each pass gets its own record in
  `--time-report` (`opt:<name>`), so the protocol's per-pass report on
  `sqlite3.c` (docs/BENCHMARKS.md, *Compile time*) covers it once
  `sqlite3.c` compiles.

When `sqlite3.c` first compiles, the budget is recomputed from its
measured base pipeline on the pinned machine. If the base already
exceeds 3×, the remedy is in the base pipeline (the start-up, the
frontend, the quadratic steps SSA.md 3.4 lists), and no pass is
removed to pay for it without a measurement.

## 6. Obligations that cut across the passes

* **Concurrency (milestone 10).** PLAN.md asks that the concurrency
  theorem be preserved by every optimisation. Until milestone 10 states
  it, each memory-touching pass keeps a rule that its PR records: no pass
  moves, merges or removes a memory access across an atomic operation, a
  fence or a call, except accesses to promotable slots (M3), which no
  other thread can reach. Each such pass's entry in
  `docs/OPTIMISATIONS.md` names its milestone-10 obligation, so the
  concurrency PRs know which passes to re-prove under the C11-fragment
  model.
* **Volatile.** A volatile access is its own instruction, with its event
  (COMPILER-ARCH.md, section 6). No pass removes, duplicates or reorders
  one.
* **Debug information (milestone 11).** Optimised code makes variables
  unavailable at some points, and PLAN.md's *Testing* item 5 measures
  availability. Passes keep no debug mapping now. The DWARF-location
  validator of milestone 11 will need, from each pass, which temporary
  holds a C variable at each point. M3 and M9 are the passes that change
  that, and their PRs record the mapping they would provide.
* **Interposition.** Only definitions known to bind locally are inlined
  or assumed (M9). No pass assumes anything about a foreign function
  beyond its contract.
* **Zero fallbacks** (PLAN.md, *Testing* item 7). The rejection counts of
  section 2.3 are checked to be zero by `tests/run.sh`'s areas and by
  the difftest harness.
* **Reproducibility** (F8).
* **Cross-repository.** B1 needs the asm library to print and encode a
  label branch in its near form whatever the distance. The encoder has
  the form (`BranchSize.near`). B1's first step checks that the printed
  assembly makes GNU `as` emit it too, for example with the `{disp32}`
  pseudo-prefix. If the printer cannot, that is a `cross-repo` issue to
  `lean-verified-asm` before B1 proceeds. No other item needs a change
  in another repository.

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
1. **The framework and copy propagation (M1).** `OptLevel` and
   `Opts.optLevel` (VerifiedCCSpec, no statement text), with the driver
   setting it from `Codegen.optLevel`. `Compile.middle o`, `Opt.Pass`,
   `Opt.run` and its four composition lemmas, `Opt.TEq`, `Opt.FactSim`.
   The new link in `Main/Compose.lean` and the generalised `middle`
   lemmas. The tiler's optional rules off at `O0`. Per-pass time records
   and the rejection counts. The micro suite and its script. Then M1 with
   its validator, its tests and its measured row. The PR may split into
   1a (framework, with an empty pass list and no code change) and 1b (M1)
   if the first grows past review size.
2. **Direct branches (B1).** Independent of 1. First the cross-repository
   check (section 6).
3. **Slot discipline (M2, first half).** `SlotDisc`, its checker and
   `SlotDisc → FreshAllocs'`.
4. **SSA of the non-floating temporaries and the value lemma (M2,
   second half).**
5. **Slot promotion (M3)**, after 3 and 4, with the load-after-store
   lemma and `Opt.MEq`.
6. **Forward substitution and dead code (M4)**, after 3.
7. **SCCP (M5)**, after 3 and 4.
8. **Strength reduction (B2)**, after SSA.md's PR 6c.
9. **Operands in place (B3)**, after 2, split by instruction class.
10. **Value numbering (M6)** and **LICM (M7)**, after 4.
11. **Allocation improvements (B4)**: caller-saved registers,
    rematerialisation, live-range splitting.
12. **Dead stores and aggregates (M8)**, **inlining (M9)**, **tail calls
    (B5)**, then section 3's later items, each measured before it is
    committed to.

Each PR records its expected benefit in `docs/OPTIMISATIONS.md` when it
opens and its measured benefit before it merges, with the corpus row in
docs/BENCHMARKS.md. A PR whose measured benefit is negative does not add
its pass to the pass list.

## 9. Questions for the coordinator

1. **Milestone 8's exit criterion.** The targets cannot be evaluated
   until milestone 9's VLA and atomics slices (section 4.2). Options:
   (a) milestone 8 stays open, its PRs landing alongside milestones 4 and
   9, and closes on the first protocol verdict that passes, with no
   change to PLAN.md; (b) a dated PLAN.md note giving milestone 8 an
   interim exit on the workloads that compile, the final verdict moving
   to milestone 9's end; (c) reorder milestones 8 and 9 in PLAN.md.
   **Recommended: (a).** Milestones already overlap (4 is open while 7 is
   done), and the passes' value is measurable on the micro suite now.

## 10. Left out, deliberately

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
