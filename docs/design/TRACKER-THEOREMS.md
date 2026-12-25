# Sample theorems for every compiling tracker program

Status: design note, for the coordinator's approval before any trusted
definition changes. It covers the infrastructure the tracker's sample
theorems (docs/TRACKER.md, *Theorems*; issue #698) need beyond what fib
and hanoi use. Kim approved, in principle, a one-line theorem for every
compiling tracker program (ledger 167). The candidate statements are the
inputs of this note (section 11 lists them by need). Those of the rows
that run were checked against each program's expected output. The
library-call rows (group D) are compile-only, with no caller in the
tracker, so their expected results come from published test vectors
instead: RFC 1321's test suite (appendix A.5) for MD5 of `abc`, NIST's
published examples for FIPS 180-4 (the CSRC *Examples with Intermediate
Values*) for SHA-256 and SHA-512 of `abc`, FIPS 180-4 being the
algorithm's source, the RC4 vector for key `Key` and plaintext `Plaintext`, and, for
the UTF-8 decoder, U+20AC's encoding `E2 82 AC` (RFC 3629). Each
implementing PR checks its row's expectation against its vector.

Nothing here changes `VerifiedCCSpec/Correctness.lean`. The trusted
additions are contracts and top-level callers in `VerifiedCCSpec/C/Libc.lean`
(section 12 lists each one), plus, with Q5 answered (section 13), an
extension of the bridge in `VerifiedCCSpec/C/CallSpec.lean` (section
8.4).

## 1. Prerequisites

### 1.1 The pointer, array and member layer

That layer is built in three PRs, all landed. P1 landed with rgb (#910):

- **landed (P1):** `pureVal`, mutual with `ptrVal`, covers the decay of
  a named fixed-size array, `ptrAdd` within its object (one past the
  end included) and an integer read through `*p`
  (`VerifiedCCLogic/Pure.lean`, `Cells.lean`, `Arrays.lean`;
  `pureVal_globalElem` for `a[k]`); integer compound assignment
  (`Compound.lean`); initialised statics (`Logic/InitStatic.lean`);
  integer-parameter frames (`Logic/Frame.lean`); calls as operands
  (`Logic/CallArg.lean`, `CallCond.lean`). A function designator's
  decay was already covered (`Logic/FnDecay.lean`);
- **P2,** pointer equality and inequality (`==`, `!=` within a live
  block; `Cond.lean`'s `condVal` gives `none` for the ordered
  comparisons) and subtraction and reads of pointer variables, with
  ptrdiff (#924, landed at 81f487c83). It also supplies short-circuit `&&` and `||`
  (`VerifiedCCLogic/Cond.lean`), `CallN.ArgVals` over `List Val`, and an
  internal call with pointer arguments and a pointer result
  (`Ptrdiff/FindCall.lean`, `find(p, end, v)`; `Logic/CallArg.lean`'s
  `CalleeSpecP.exec`, consumed by `Logic/CallDiff.lean`), and registers
  ptrdiff's theorem row;
- **P3,** members, `&` of an lvalue (`ptrVal_addrOf`, so listsort's
  `tail = &head`), stores through a pointer, local arrays and aggregate
  initialisers, with cells, words and records (#971,
  `VerifiedCCLogic/Lvalue.lean`, `AssignLv.lean`, `InitAgg.lean`).

Not covered by P1–P3: pointer-valued truth tests
(`fast && fast->next`, whose right operand reads a member and is skipped
when `fast` is null, 6.5.13p4), heap predicates relating a returned
pointer to the heap a call changes, and eventful internal calls
(section 7). PR 7 (section 12) takes these, starting from P2's and P3's
interfaces.

### 1.2 The call-in bridge

The open call-in bridge (#884, landed at fa4144144,
`TrackerTheorems/Logic/CallIn.lean`)
proves `C.CImplements` from an `Exec` proof of a body
(`cImplements_of_exec`). It covers a body that returns an integer
(`RetFacts`) and reaches the return silently (`Exec`).

### 1.3 How this note uses them

This note does not redesign either one. It builds on them:

- every contract below is used through memory predicates of P1–P3 (a
  string in a block, a byte range's contents);
- the library-call form (section 8) is proved through #884, extended as
  section 8.4 says.

Section 12's order and sizes count P2 (#924), P3 (#971) and #884 as
done.

## 2. What exists today

- **Statements.** `Common.CSpecOf program P` and `Common.MachineSpecOf
  program P` (`TrackerTheorems/Statements.lean`). Both take one unit,
  linked as `[(o, program)]`, in the environment `Common.env A`.
- **The environment** (`TrackerTheorems/Common.lean`). `putchar` has
  `Libc.putchar`'s contract, every other function has `Contract.any`, and
  the top-level caller is `Libc.hostedTop`. Its only responses are one
  call in with no arguments and, after the return, `.exit s`; a
  behaviour may also stop at either wait, before the call in or after
  the return (see its docstring).
- **The fact.** `Common.Says P` is a property of `text`: the characters
  the trace's `putchar` calls pass, read from the events' own arguments.
  So a fact is about attempts, which a call may fail with `EOF`. The
  proofs show the full description `Common.Outcome out` and derive the
  fact (`says_of_outcome`).
- **Proof tools.**
  - `Run.Reach` is total correctness through an invariant, except at the
    environment's waits, composed per function.
  - `c_exec` (`VerifiedCCLogic`) handles internal silent steps, with loops
    cut by `exec_loop` (an invariant and a variant).
  - `TrackerTheorems/Logic` has the call rules for internal calls with
    arguments (`CallN.ArgVals`, over `List Val` since P2) and for `putchar` (`Putchar.lean`,
    `PutcharCall.lean`). The older rules assume `EnvSpec.PreTrue`:
    every contract's precondition holds of every call. `exec_call1` and
    `exec_callN` evaluate a call up to readiness and need no
    precondition; the external call itself is a separate step, which
    needs `PreOK` (PR 4a's `reach_readyV`, `reach_readyN`).
- **Function specifications.** `C.CallSpec` and `C.CImplements`
  (`VerifiedCCSpec/C/CallSpec.lean`, #239) are total correctness of one
  call in, against a precondition and postcondition over the shared view.
  `VerifiedCCLogic/FunSpec.lean` gives internal functions specifications,
  which end in a silent `Exec` and hold in every environment.
  `CImplements.toImage` (docs/design/IMAGE-CHECK.md, PRs 1–4) has not
  landed.
- **Program modules and the page.** `scripts/tracker/theorem-ast.py`
  accepts two kinds of program: the build of one `bench/run.py`
  workload, with one source of this repository and defines only (fib
  and hanoi), and a programs.toml classic that is one source of this
  repository compiled with no other argument (`repo_source`; rgb and ptrdiff).
  - `collect.py` records `unit_sha256` as an ordered list over the row's
    sources. A generation step's added units are not digested, a
    pre-existing gap noted in section 3.6.
  - generate.py's `theorem_of` attaches a bench row by its workload, and
    a plain repository row (rgb or ptrdiff, `bench == []`) by its matching plain
    recipe; both require one unit. A row of several units attaches by
    its module's Unit blocks and Input lines (#1534; nauty-canon16, the
    first such row, is registered by #1555): the result's sources,
    digests, include directories, defines and inputs (`input_sha256`)
    must be the module's, which must itself be the row's (and, for a
    fetched record's row, of the record's current pin); its driver and run are compared with the
    programs.toml row; it has no `FLAGS_STR`, libraries, generation step
    or standard input; and a fetched row's collection verified its record
    against the same manifest (docs/TRACKER.md, *Theorems*). Nothing
    attaches a generated row.
- **The shared top level** (`TrackerTheorems/Top/`, #910). `Top.Facts`,
  `Top.c_run`, `Top.machine_run`, `outcome_of_reach` and the startup
  lemmas are program-independent; fib, hanoi, rgb and ptrdiff supply only their
  `Facts`. `Top.Facts.main` fixes `Common.env A`, and
  `Top.Facts.funDefIn_main` requires every zero-parameter definition to
  be `main`.

Fib already has the two-half shape that section 10 asks for:

- `c_run` proves that the unit attempts the characters of `output`, a
  Lean function of `fib`, in order, for the whole loop (a `putchar` may
  return `EOF` and write nothing, section 5);
- `output_line38` then computes line 38 cheaply (`fibPair`).

Hanoi, rgb and ptrdiff (#924) have the same shape. In all four, the C-side derivation
(`Top`'s `reach_init`) is proved from any startup memory with the
image's placement facts recorded. So it serves both `openInit`'s states and `Main.ImageStart`'s.

## 3. The generalised statement

All four groups (stdout facts, argv, several units, library calls) use one
statement shape. The groups differ only in the world and the fact.

### 3.1 The world

```lean
/-- What the environment of a sample theorem is fixed to. -/
structure World where
  /-- The library functions given contracts (section 4); every other
  external function has `Contract.any`. -/
  libc : List LibFn := [.putchar]
  /-- The bytes `stdin` holds, if the row has a `stdin` file (wc);
  `some []` is an empty file, `none` no file. -/
  stdin : Option (List (BitVec 8)) := none
  /-- How the program is started. -/
  start : Start := .main

inductive Start where
  /-- `int main(void)`, called with no arguments (`Libc.hostedTopAt`,
  or `hostedTopS` with `fputs`; section 3.1). -/
  | main
  /-- `int main(int argc, char **argv)`, with these strings after
  `argv[0]` (section 6). -/
  | argv (rest : List (List (BitVec 8)))
  /-- One call of the exported function `sym` (section 8). -/
  | call (sym : String) (c : CallIn)

/-- The symbol names the world's contracts need addresses of:
`"main"` for the hosted starts, `"stdout"` if `fputs ∈ W.libc`, and
`sym` for `.call sym c`. -/
def World.names (W : World) : List String

/-- The environment of `W`, for the linked program `S`, with `syms`
the addresses of `W.names`. -/
def envOf (W : World) (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) : EnvSpec
```

`envOf` gives each function of `W.libc` its contract, and gives the
top-level caller by `W.start`.

**The hosted caller enters `main`.** `Libc.hostedTop` admits a `callIn`
at any address whose parameter shape fits. A shape check on `main` does
not make `main` the only target: a function pointer to a static `int
helper(void)` in an exported object shares `helper` at startup
(`ExportReach.word`), and a `void helper(void)` has the same parameter
shape. So the hosted starts use `Libc.hostedTopAt fm`, with `fm = syms
"main"`: `hostedTop` with the `callIn`'s address fixed to `fm` (C17
5.1.2.2.1p1), and `hostedTopArgv` takes the same address. `SymsAt` ties
`fm` to `main`'s block. Fib, hanoi, rgb and ptrdiff are restated with it. The
restriction lives in the shared interface: `Top.Facts` is generalised
to the world's environment, and its `funDefIn_main` (every
zero-parameter definition is `main`) is replaced by the target derived
from `SymsAt` and the entry address, so a unit with a `static int
helper(void)` can supply `Top.Facts`. The entry's activation is built in
the unit that defines `main` (from `CallInTarget`), not unit 0, so a
driver in position 1 (bcon-md5's `md5-driver.c`) works. All four
published rows (fib, hanoi, rgb, ptrdiff) use that interface. Under section 3.5's headroom alternative, a `.main` world with an
exposure gets a stricter hosted caller, selected by the program's
exposures rather than by the world record (arena's, fib's and rgb's
records are alike, and only arena exposes); section 3.5 lists that
alternative's costs. As implemented (`Libc.noEntryAlloc`, section 3.5),
that caller is a **trusted assumption about the world that both sample
statements make** for a program that may expose a block (`Exposes`):
the startup announces no storage to the units before `main`. The
machine-code corollary takes it too, though `MachineSpecOf`'s text is
unchanged: it reaches the caller through `envOf` (its environment and
its `CallsOK` witness), so for those programs its meaning is narrower
than before, and a real startup that allocates and publishes storage
before `main` is outside both statements.

**The hosted start-up profile** (`World.startup`, ledger 219 B). A world
selects the hosted start-up it assumes: `Startup.general`, the default,
which adds no restriction on stores to the world's caller (whose call in
of `main` may then store to any byte that caller admits: under
`Libc.hostedTop`, any byte the environment may write; under
`Libc.hostedTopS`, none of `stdout`'s), or `Startup.plain`, the plain hosted start-up, whose
call in stores nothing (`Libc.noEntryWrite`), so every object of the
program holds its initial value when `main` starts. `.plain` is a premise
on the supported start-up, not a fact of C17: C17 gives the initialisation
before program startup (5.1.2p1) but says nothing of code run between it
and the call of `main` (a foreign constructor, an `.init_array` entry, a
preloaded library), which this profile assumes writes nothing; its
docstring in `TrackerTheorems/Common.lean` is the one statement of it.
Any world may select it; the nauty worlds do (nauty's results depend on
the initial values of its external objects, such as the dispatch vector
`dispatch_graph`). The default stays `.general`, so no other world's
statement assumes it.

**Only the listed contracts are installed.** So a world that lists only
`putchar` keeps `EnvSpec.PreTrue`. Fib, hanoi, rgb and ptrdiff are restated as
`envOf {} …`. That is not `Common.env A` unfolded: `Common.env` installs
`Libc.hostedTop`, which admits an entry at another address, and `envOf`
installs `hostedTopAt (syms "main")`, which refuses it. Their `putchar`
call rules and the `PreTrue` argument carry over unchanged; the
top-level wait is reproved under the address restriction.

A world with a non-trivial precondition loses `PreTrue`. For those
worlds, the stdio proof tools PR (PR 4) generalises the call rules from the global
`PreTrue` to an obligation at each call: the precondition of the
contract of the function called, at that call.

**The `fputs`-dependent stdio contracts and caller.**

- When both `putchar` and `fputs` are in `W.libc`, `putchar` gets
  `Libc.putcharS`: `putchar`'s contract with reads of `stdout` admitted
  (section 4.2). A function not in `W.libc` gets `Contract.any` in every
  world, so there is one rule for each function.
- When `fputs ∈ W.libc`, `printf` and `puts`, if listed, likewise admit
  reads of `stdout`. `getchar` does not (its responses have one input
  operation, or none at end of file, section 4.6), and no row lists `getchar` with `fputs`, so
  `WorldFits` refuses that combination. The top-level caller admits no
  write to `stdout`: `Libc.hostedTopS fm so`, over `hostedTopAt fm`, for
  `.main` (with section 3.5's no-allocation restriction too when the
  world exposes, as fizzbuzz's does), and `hostedTopArgv`'s
  operations (section 6) with the same restriction for `.argv`. A
  `.call` world with `fputs` is refused by `WorldFits`; no row needs one.
  `memcpy` and `memset` also depend on it: in such a world they refuse a
  destination that overlaps `stdout` (section 4.8).

**Types.** `envOf` takes the linked program `S` for the contracts' types
(`Contract.type`, section 4.1, rule 3). A function's home unit,
`homeOf S f`, follows the existing rule for a scalar contract: a type
that refers to no unit-local composite or enumeration has home unit 0,
as `Libc.putchar` fixes it (`ExtDefOK` consults the home unit's
enumeration table too, C17 6.7.2.2p4),
and `ExtDefOK` compares that index exactly. A type that refers to a
composite (`fputs`'s `FILE *`) has as home (proposed tie-breaker,
section 14) the first unit whose own
tables give the function a prototyped type compatible with glibc's. The
reference is not taken from a unit: the contract's type comes from
`<stdio.h>` elaborated on its own, in the library's own type table
(PLAN.md, *Contract libraries*), where `FILE` is `struct _IO_FILE`. A
unit with `typedef struct stream FILE;` and matching declarations of
`fputs` and `stdout` agrees with itself, but its `FILE` is a different
tag, incompatible with glibc's (C17 6.2.7p1, 6.7.6.1p2), so it is no
home and `WorldFits` refuses it; an incomplete `struct _IO_FILE` is the
positive fixture. That compatibility is a fact the AST keeps; which header the
declaration came through is not (`DeclProvenance` records the file, not
the include chain), so it is not part of the rule. A unit with only a
compatible non-prototype declaration does not count (C17 6.2.7,
6.7.6.3p15). `WorldFits` checks that such a unit exists, and also that
every unit's declaration of the function, and of `stdout`, is
compatible with glibc's type in that unit's own table: a home with an
incomplete `struct _IO_FILE` is compatible with a unit that completes
the same tag with other members, which glibc's is not (C17 6.2.7p1–2,
6.5.2.2p9), and `ExtDefOK` compares that unit against the home's type
only. The two-unit fixture is refused in both link orders. The glibc
type is the reference for these checks only: `ExtDefOK` reads the
installed `FunType` in the home unit's table (`L.comps h`), so the
contract installs the home unit's own spelling of the checked type
(the library type rebased into that table, as PLAN.md's contract
libraries rebase), not the library's indices. A positive fixture puts
`_IO_FILE` at different indices in the library and in the home unit.
Section 8.4's `extCalls` record uses the same home.

### 3.2 Symbol addresses

The contracts see memory only through the shared view, by address, with
no names (`C.SharedView`). So a contract that has to recognise a symbol
takes its address as a parameter, `syms`. Three roles need one: the hosted
callers' entry (`main`), fputs's `stdout` argument, and the library
call's entry. The statements
tie `syms` to the program for exactly `W.names`:

```lean
/-- The world fits the program: each name `W.names` lists is a symbol
of `S` of the right kind. The entry has exactly one definition, an
exported function that is not variadic, inside the ABI relation's domain
(`DefCovered`); `stdout` is an object that the units declare, do not
define and use, with type `FILE *` (compatible with glibc's `extern FILE
*stdout`, checked against the library's own elaboration of
`<stdio.h>` as in section 3.1; C17 6.2.7p2), so its extent is `sizeof (FILE *)`, 8 bytes.
The hosted start matches `main`'s definition: `.main` for `int
main(void)`, `.argv rest` for `int main(int, char **)` (C17
5.1.2.2.1p1). A world
with `getchar` has a stdin (`stdin ≠ none`). For `.call sym c`, `c` fits the
entry's incoming parameter list (section 8.1). For `.argv rest`, no string of
`rest` has a null byte and `rest.length + 1 < 2^31`. Decidable on the
units' ASTs. -/
def WorldFits (S : C.Linked) (W : World) : Prop

/-- Each name the world needs has its block at `syms s` in the startup
memory of `c₀`, whenever `c₀` has one. -/
def SymsAt (S : C.Linked) (W : World) (c₀ : C.State × List C.Event) (syms : String → Nat) : Prop :=
  ∀ m, c₀.1 = .wait [] m → ∀ s ∈ W.names, ∃ b blk, S.syms[b]? = some ⟨none, s⟩ ∧
    m.blocks b = some blk ∧ blk.addr = some (syms s)
```

- **A world that does not fit fails the theorem.** So does a link that is
  not well formed: `(S os).WF` is the template's first conjunct. Units
  with declarations of a symbol in the link's `syms` (one used or
  defined) that are incompatible under `Linked.CompatTy` make `C.openInit` unsatisfiable (C17 6.2.7p2, 6.9p5),
  so the universal conjunct alone would be vacuous; `Realizable`, which
  needs an `openInit` witness, would also fail, but the explicit
  conjunct states the requirement directly. Declarations of a symbol
  nothing uses or defines are not in `syms`, and `Linked.WF`'s
  `sameObjType` and `sameFunType` do not see them: `extern int x;` and
  `extern float x;` with `x` unused is accepted, more defined than C17
  (docs/C-SEMANTICS.md, c17-71). So the rejection fixture uses `x`, and
  asserts that `WF` fails, directly.
  `Main.compile_safe` needs `WF` too, as fib's `machine_run` shows.
- **A missing or misspelt name fails the theorem.** `WorldFits` is a
  conjunct of the C theorem, not a premise (section 3.3), and is proved
  by `decide`. A world naming an entry the units do not export makes the
  statement false, not vacuous.
- **Every needed name is bound.** At a `.wait [] m` startup, a map that
  binds none of them does not satisfy `SymsAt` (at a `.wrong` start every
  map does, below).
- **A `.wrong` start is kept.** For an initial state that is undefined
  from startup (`c₀.1 = .wrong`, `C.StartupOK` failing), `SymsAt` holds
  vacuously. The C theorem must then show that this case does not arise,
  as fib does today (`startupOK`).
- **The blocks are revealed.** Under `WorldFits`, the blocks these names
  designate are shared: an exported function, and an object the
  environment defines that the units use. `C.InitMem.revealed` gives
  every shared block its address at startup, so a `syms` satisfying
  `SymsAt` exists.
- **The corollary** takes `syms s := (Open.addrNat L s).getD 0`, and
  proves `SymsAt` for `W.names` only (`symsAt_of_imageStart`).
  `C.Linked.statics` begins with all of the link's symbols, functions
  included, and `ImageMem` places each revealed block of a static object
  at its label's address. That is the direction this needs: from the
  source block to the link.

### 3.3 The statements

```lean
def CSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts), UnitOpts os units →
    (S os).WF ∧ WorldFits (S os) W ∧ Realizable (S os) W ∧
    ∀ (A : Nat → Prop) (c₀ : C.State × List C.Event) (syms : String → Nat),
      C.openInit (S os) c₀ → SymsAt (S os) W c₀ syms →
      (Exposes (S os) = true → StartHeadroom c₀) →   -- section 3.5
        Safe (C.openLTS (S os) (envOf W (S os) syms A)) c₀ ∧
        CallsOK (S os) W syms A c₀ ∧
        ∀ b, Behaves (C.openLTS (S os) (envOf W (S os) syms A)) c₀ b → P b
  -- where S os := srcOf Target.x86_64_linux (os.zip units)

def MachineSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  -- today's MachineSpecOf with `[(o, program)]` replaced by `os.zip units`,
  -- under `UnitOpts os units`, and `Common.env A` by
  -- `envOf W (S os) syms A`, `syms := fun s => (Open.addrNat L s).getD 0`;
  -- and its witness `c₀` also satisfies `CallsOK (S os) W syms A c₀`:
  -- `∃ c₀, ImageStart … c₀ ∧ CallsOK (S os) W syms A c₀ ∧ ∀ bt, …`
```

`UnitOpts os units` holds when:

- there is one option record per unit;
- each has the C17 profile;
- their `unitTag`s are pairwise distinct (local labels are qualified per
  unit tag, docs/design/LINKING.md).

The statements quantify over every such list, so over every optimisation
level and every tag choice, as today's quantify over every `o`. A
one-unit program is the list `[program]`.

`Realizable S W` is the non-vacuity conjunct. For some image area `A`,
startup `c₀` and `syms` with `C.openInit S c₀` and `SymsAt`, some
execution in `envOf W S syms A` makes an entry of the world's top-level
caller and reaches its return: F's `retOut` for `.call`, `main`'s return
for the hosted starts. For a world with output functions, that execution
has no failed output call (`¬ OutFailed`, section 5), so, for a hosted
start's `Says` fact, the universal conjunct gives its written text the
fact; for `.call`, the witness's return is what `Leaves` is about. Without that, a contract that
admitted only failing outputs would still have a returning execution,
with `written = []` for a contract whose failures write nothing, a
prefix of any text (PLAN.md asks for a successful
output witness for this reason; its milestone also asks for the process
to terminate after the output, which this witness, ending at `main`'s
return, does not by itself show). Since `Says` and `Leaves` admit a run in which the
environment never calls, without it a caller whose entry the program
cannot take (a descriptor of the wrong shape, an `argv` caller for `int
main(void)`), or one no memory can place (a buffer of `Mem.addrBound`
bytes), would make the fact hold vacuously.

It is existential on purpose. A conjunct requiring a returning execution
from every startup would be false: with `A` covering all memory,
listsort's first `malloc` has no compliant response, since the contract
excludes a null result (section 4.9), so no execution returns. The
universal conjuncts keep their meaning: every behaviour from every
startup they admit (for a program that may expose a block, every
`.wrong` startup and every waiting one with `StartHeadroom`, section
3.5) has the fact, and a run that stops for want of memory is one the
fact allows.

With Q5's answer, the headroom premise (section 3.5), the universal
conjuncts quantify only over startups that satisfy it, and `Realizable`'s
witness startup must satisfy the same premise, proved for the witness,
the group-D witness included. Otherwise the witness's successful run
could lie outside the universal guarantee, and a premise no startup
satisfies would escape the check.

`CallsOK` is section 4.10's conjunct: the C17 conditions on library calls
and steps that the contracts cannot see. It is part of the template for
every row, so the checker's statement shape does not vary. It can hold
vacuously (an RC4 call with no external calls), but it always carries an
obligation where there are calls: even in a `putchar`-only world it requires every external
call to be to `putchar` (a call to `puts` there reaches `Contract.any`).
Fib, hanoi, rgb and ptrdiff prove it from the call inventory of their derivations.

**The corollary's proof keeps today's route.** `Main.compile_safe` holds
for every environment `E` whose image area covers the footprint, so it
takes the world's environment unchanged. Its premise, inside `SafeAt`,
is `∀ c₀, ImageStart … c₀ → Safe … c₀`: the source safe from every
`ImageStart` state; it returns a source witness
and a matching behaviour, and the tracker proof then applies the fact
to that behaviour (`image_outcome`, `TrackerTheorems/Top/Full.lean`). A state
reached by `ImageStart` is not an `openInit` state in general: its memory
has the image's placements recorded (`Main.pin`).

So each program's C-side derivation is proved from any startup memory
with placement facts of that form, as `Top`'s `reach_init` is. It gives
both the C theorem and the corollary's premise (`Top`'s
`image_outcome`).
No main theorem changes.

`CallsOK` is carried to the machine side as well. The conditions it
holds are what make some contracts sound for their use: `Libc.memcpyT`
(section 4.8) relies on its no-pointer-fragment clause, and `printf`'s
contract on its promoted-type clause (C17 7.21.6.1p9), and neither
`Safe` nor the fact supplies them. A pinned `ImageStart` state need not
be an `openInit` state, so the C theorem's `CallsOK` does not reach the
corollary's witness. So the machine template states `CallsOK` for its
witness `c₀` (above), proved by the same derivation from every
`ImageStart` state. That is in `TrackerTheorems`, with no change to
`Correctness.lean`.

### 3.4 How the corollary sees a contract

The machine semantics checks no contract. The corollary matches each
machine behaviour, through `Main.abiRel`, with a source behaviour in the
world's environment that has the fact. The match is one of three kinds
(`MachineSpecOf`):

- the same behaviour;
- the source behaviour breaks a contract after a prefix that the machine
  behaviour extends;
- the machine behaviour is a stack-exhaustion fault after a prefix of
  the source behaviour.

On the matched part, a call out to `printf` is the source's `extCall
"printf" vs sp`, and its response's operations are equal on both sides
(`Abi.AbiMatch`'s `.extRet` case: `ops = ops'`). So the bytes the machine
run's library calls wrote (`EnvOp.output 1 v`) are those of a source
behaviour, up to the last response before any breach. The fact
constrains less than all of them: `Says` is about the bytes written up to
the first failed output call (section 5). A later call's bytes before the
breach are matched, but the fact says nothing about them.

**The breaching response itself is not covered.** This part is a
labelled sketch: the exact conditions are settled by PRs 3 and 4 under
their own review. A response that breaks its contract can still be
matched exactly, its operations included. The facts (`Says.envBad`,
section 5) are about what was written before it, so the guarantee ends
before the violating response. Whether a response has a source step at
all, and which step, is decided by `C.Step` (`VerifiedCCSpec/C/Step.lean`),
whose breach steps use `C.EnvViolation` and `C.AsmViolation`; nothing in
this note restates or narrows them (section 4.1, rule 1). Two consequences the proofs keep:

- An unsolicited assembly response at a pending library call (an
  `.asmStep` or `.asmRet` with no pending block) steps to `.envWrong`
  when `AsmViolation` (`VerifiedCCSpec/C/Step.lean`) decides so, as for
  `.asmStep []`, which `TrackerTheorems/Logic/Putchar.lean` already
  handles; not every such response steps. Sketch: the implementing PR
  fixes the exact fixtures against that definition. No `AbiMatch`
  constructor
  matches such a response, so it never
  witnesses the corollary's `envBad` arm or `SameBy`; a machine run that
  faults earlier, after a shared prefix, can still be matched through
  the fault arm.
- A response with no source step (as `Step` in
  `VerifiedCCSpec/C/Step.lean` decides) is impossible rather than `envBad`, so the source cannot pick a
  response that says nothing about the machine's values. It ends no
  guarantee: the matching relation still has to cover the machine run
  there.

After a stack fault, the corollary says nothing more. A fault before the
first `printf` leaves no printed line, and the corollary allows that
behaviour.

Where the real C library answers outside its contract with a response
that has a source step, the source behaviour is `Beh.envBad` at that
response, and the guarantee ends there, as for `putchar` today. So each contract is a trusted premise about glibc,
read by whoever trusts a sample theorem (docs/TRUST.md, the environment's
operations). So is the top-level caller, and for a program that may
expose a block its no-allocation entry (`Libc.noEntryAlloc`, sections
3.1 and 3.5), which the corollary inherits through `envOf` with no
change to `MachineSpecOf`'s text.

### 3.5 Exposure at a call, and the address space

A program that passes the address of its own object to the library (times
passes its local `row` to `printf`) shares that object's block at the
call. The block needs an address below `Mem.addrBound`.

The statements quantify over every initial state:

- `openInit` admits any number of the environment's static blocks;
- `hostedTop`'s call in may allocate before `main` runs;
- `malloc`'s responses allocate.

So some executions can leave no address for the exposure. The semantics
already says what happens then: with no placement for `row`, no
`CallStep.external` exists, and for an isolated call such as times'
`printf` of `row`, with the operands evaluated, `Step.callUB` steps to
`.wrong` (its other premises matter when another call in the same
expression can still step; `VerifiedCC/C/SemTestsRestriction1.lean` lists the
case; docs/design/RESOURCE-FAULT.md, `Mem.Placement`, #313). It is
undefined behaviour, so `Safe` is false for those executions, whatever the
fact. Two repairs are implementable:

- **A premise that excludes them (the headroom alternative).** This
  bullet is a labelled sketch: the exact premise and its invariant are
  settled by the PR that implements this answer to Q5, under its own
  review. Its known costs, as first sketched (the delivered guarantee
  is *As implemented* below, which uses a startup witness and the
  hosted caller only; the call-in bridge extension is separate work,
  for the library rows):
  - **an exposure-only reservation, conditional on the allocations that
    succeed.** The premise reserves aligned intervals for the program's
    exposures (times' `row`), not for every allocation it may ask for:
    with `A` covering all memory, listsort's first `malloc` has no
    compliant response (section 3.3), so a reservation for its 20000
    nodes could not be discharged. Each admitted placement (the
    startup's blocks, the top-level caller's allocations, a contracted
    allocator's responses, the program's own) must leave the intervals
    the later exposures need; free bytes in aggregate are not enough;
  - **a stricter hosted caller for rows that expose.** `hostedTopAt` and
    `hostedTopS` admit read-free entry allocations, which could take the
    last interval; a `.main` world with an exposure gets a TRUSTED
    caller variant in `Libc.lean` that admits none. The two
    restrictions compose: a world with `fputs` that exposes (fizzbuzz,
    whose `fputs(words[1], stdout)` can expose a string literal of the
    internal-linkage `words` table) gets the variant with `hostedTopS`'s
    `stdout` restriction as well. The no-allocation restriction applies
    to the entry only; other read-free entry operations and the exit
    stay as `hostedTopS` admits them. Sketch: the implementing PR fixes
    the exact fixtures; the rules they test are each restriction alone
    and their composition. An `.argv`
    caller keeps its argument allocations, which must leave the
    reservation, and every other `.main` world (fib's, hanoi's, rgb's, ptrdiff's)
    keeps `hostedTopAt`, or `hostedTopS` where section 3.1 restricts
    writes to `stdout`, so their admitted executions do not change
    (section 3.1; the variant lands with this premise's PR, section
    12). A `.call` world keeps its descriptor caller,
    `callTop` (section 8.1), whose admitted buffer placements are
    subject to the reservation like the startup's. The hosted proof interface (`Top.Facts.start` and
    `Facts.main`) then takes the qualified startup and the caller's
    entry permission;
  - **a trusted extension of the call-in bridge** for the library rows:
    an entry predicate for `CImplementsFrom` apart from its handoff
    invariant, in `VerifiedCCSpec/C/CallSpec.lean` (section 8.4), its
    own TRUSTED PR, separate from the headroom PR, which implements
    the hosted case only;
  - **possibly a machine-statement premise** (resolved by the headroom
    PR: not needed, see *As implemented* below). Whether the machine
    statement's existing premise (an image area `A` covering the
    footprint) implies the reservation is not settled: an announcement
    inside `A` already fails `EnvOps.alloc`, but whether the addresses
    permitted outside `A` leave suitable intervals for the later
    exposures is open. If it
    does not, the machine form for rows under this alternative gains a
    premise relating `A` and the image's layout to the reserved
    intervals, a change to section 3.3's statement shape.
- **A semantics change.** Treat a placement failure at an exposure as a
  resource outcome, in the source transition and the behaviour
  classification (a `Beh.fault`), as the corollary's stack fault is on
  the machine side. `Safe` excludes only `Beh.ub`, so its definition
  would not change; what needs a decision is whether that source fault
  releases a continuing machine run. This is a trusted
  change to `VerifiedCCSpec`, and it reaches the main statement too:
  `SafeAt` releases a machine continuation only for a source `envBad`,
  and its fault arm is for a target fault. A source resource stop that
  releases any machine continuation needs a new disjunct in
  `Correctness.lean`'s statement text, which goes to Kim's review, and the
  composition work docs/design/RESOURCE-FAULT.md describes (its
  transitivity counterexample for the general improvement relation).
  The sample machine template then needs the same fourth case: a source
  resource stop after a prefix the machine behaviour extends, with the
  same release condition, in `MachineSpecOf` (section 3.3), in section
  3.4's list of cases and in section 8.4's corollary. A case in `Says`
  or `Leaves` gives `P` of that source behaviour, not the match. A
  resource stop that is only matched, not releasing, needs no such
  change. The sample facts then need a case for the
  new behaviour, which today's `Says`, `Leaves` and `Exits` map to
  `False`: its prefix guarantee, as for `.envBad` (what was written
  before it is a prefix of a text with the fact; for `Leaves`, as for
  its `envBad` clause in section 8.2, a stop before the call returns is
  admitted, and a stop after the return keeps `Q` at that return;
  `Exits` holds), and the same case in `Outcome`.

Kim chose the headroom premise (section 13, Q5 a); the semantics change
is recorded here as the alternative not taken.

**As implemented** (the headroom PR). The premise is `Common.Headroom m`
(`TrackerTheorems/Statements.lean`): some placement of all the startup
blocks that is consistent and bounded (`Mem.Consistent`, `Mem.Bounded`)
leaves a window `[a, a + startStride)` with `0 < a`, `a` a multiple of
`startStride` and `a + startStride ≤ Mem.addrBound`, that meets none of
them. It is a startup witness only: what later steps need of the space
(an allocation may take the window, or be larger than it) is the row
proof's obligation. `CSpecOf`'s universal conjuncts and `Realizable`'s
witness take it, as `StartHeadroom c₀`, when the program may expose a
block (`Common.Exposes`, `TrackerTheorems/Exposes.lean`: a
pointer-to-integer conversion, or a pointer argument to a call whose
callee is not a function the calling unit's linkage resolves to a
definition in the units; a direct callee is recognised only as a
global function-typed `var` under `functionDecay`). The test is syntactic and errs toward
selecting: a false hit adds the premise and the caller restriction below
where they are not needed, a narrower statement but never a false one,
and a miss leaves them out, which can make a row's safety unprovable
when a placement it needs is unavailable (a completeness limit). For the
selected programs `envOf` installs `Libc.noEntryAlloc` over the world's
caller (`hostedTopAt`, or `hostedTopS` with `fputs`), which refuses an
`EnvOp.alloc` in the call in. Fib, hanoi, rgb and ptrdiff are not
selected (`tests/lean/ExposesTests.lean`). The machine statement gains no
premise: under the corollary's compile and load premises and
`StartupClass` (in `WorldFits`), every `Main.ImageStart` state satisfies
`StartHeadroom` (`Top.imageStart_headroom`,
`TrackerTheorems/Top/Headroom.lean`), a `.wrong` start vacuously and a
waiting one by counting: its memory has the blocks of the symbols (named
environment objects such as `stdout` included) and of the string
literals and no further block of the environment's unnamed static
storage (`ImageMem`), the image's placement of them is bounded
(`Main.pin_placed`), and `StartupClass` gives fewer than `2 ^ 26` of
them, of at most `startStride` bytes each, which meet at most
`2 ^ 27 - 2` of the `2 ^ 27 - 1` aligned windows above 0. So the last
cost bullet's machine-statement premise is not needed. The corollary is
still narrower for these programs: `MachineSpecOf` reaches `envOf`, so
it also assumes the no-allocation entry, though its text is unchanged. The two
assumptions differ in kind. The placement premise holds of the modeled
image start by the counting theorem. The caller restriction is an
assumption about the modelled hosted startup: that the storage the
units can reach at startup is the startup memory's (`InitBlock.objEnv`,
`EnvStatic`) and that foreign code before `main` (glibc's startup, any
hook) announces none to the units; it is not proved of glibc, and a
constructor that allocates and publishes a buffer before `main` is
outside it.
Exposure also happens inside a unit, at a pointer-to-integer conversion
(`Mem.PtrToInt.blk`, C17 6.3.2.3p6, 7.20.1.4): arena converts its
private static `arena_words` to `uintptr_t`, so arena depends on the
answer too, though `putchar` is its only library call. Fib, hanoi, rgb
and ptrdiff expose nothing and are not affected.

### 3.6 The theorems.toml row and the checks

This section is a sketch of the checker and of the replay: the exact
conditions are settled by the implementing PRs (section 12, PR 2), under
their own review. What it states must still be true and non-vacuous.

```toml
[[theorem]]
program = "bcon-md5"
namespace = "TrackerTheorems.BconMd5"
ast = ["TrackerTheorems/Generated/BconMd5/Md5.lean", "TrackerTheorems/Generated/BconMd5/Driver.lean"]
world = "TrackerTheorems/BconMd5/World.lean"   # optional
libc = ["putchar", "memset"]                   # md5's finalisation calls memset
file = "TrackerTheorems/BconMd5/Spec.lean"
statements = ["CSpec", "MachineSpec"]
summary = "MD5(\"abc\") = 900150983cd24fb0d6963f7d28e17f72"   # Kim approves each
proofs = ["c_spec", "machine_spec"]
math = "TrackerTheorems/BconMd5/Math.lean"
fact = "fact"                                  # the theorem in `math` (section 10.1)
```

**The row's fields.** The fields of today's rows keep their meaning,
`summary` included: required, one line, and approved by Kim (ledger 167).
The negative fixtures carry one too. The new fields are:

- `ast` is a string (one unit) or a list in link order: the units of
  collect.py's resolved `Program.srcs` after generation, in the order it
  compiles and links them. For a `bench` row (fib, hanoi) these are the
  workload's `srcs` from `bench/run.py`'s `WORKLOADS`; for any other row,
  its programs.toml `srcs`, then its `repo_srcs`, then its `gen_srcs`
  (the generated units). Each
  module defines `program`. The page checks each unit's position as well
  as its digest.

  Settled for rows of several units without a generation step (the
  checker PR, 2026-12-23; docs/TRACKER.md, *Theorems*): `ast` stays one
  module, which defines one constant per unit, named after its source
  without `.c` (`nauty`, …, `canon16`), in collect.py's link order, `srcs`
  then `repo_srcs`; the statements' list is those constants in that
  order (`theoremrows.units_recipe`, the rule both scripts apply). The
  units are compiled through fixed names (`repo/…`, `cache/…`) from a
  scratch directory.
- `world` defines `world : World`.
  - For a hosted row with an input, or whose start differs from the
    default `.main` (a two-parameter `main`), it is generated by
    `theorem-ast.py`. Each
    input is optional and handled on its own: the row's `stdin` file
    (absent, or present with its SHA-256 recorded) and its `args`
    (absent, present and empty, or a list). The start is chosen by
    `main`'s definition (section 3.2), not by whether `args` is present:
    `int main(int, char **)` gets `.argv rest`, with `rest` the row's
    `args` or `[]` when absent; `int main(void)` gets `.main` whatever the
    row's `args`. The manifest records the `args` presence bit and list
    apart from the world, and the page compares both (below). `--check`
    compares each present input's digest or literal, and requires an
    absent stdin to be `none` in the world. An empty `stdin` file is
    present, with the SHA-256 of the empty byte string as its digest,
    and is `some []`. Its tests cover args
    only (strrev), stdin only (wc), both, neither (with `int main(int,
    char **)`, so the world is still generated), and absent against
    present-empty `args` in both directions.
  - For a library-call row, it is written by hand. It holds the call
    descriptor (section 8.1), and is part of what a reader of the
    statement trusts, as the fact is.
  - `world.libc` comes from the row's `libc` field in theorems.toml (for
    wc, `["getchar", "printf"]`; for hello, `["printf"]`), default
    `["putchar"]`. `CallsOK` proves that every external call is to a
    listed function, so a list missing a called function fails the
    theorem. For every row, generated, handwritten or default world
    alike, theorem-proofs.py compares the elaborated `W.libc` with the
    row's resolved `libc`, so a handwritten group-D world cannot install
    `memcpy` while the row advertises `putchar` only. A row with a
    non-default `libc` and no input (hello) still gets a generated world
    module, which carries the list.
  - Without `world`, the world is `{}`, and the row's `libc` must be
    absent or `["putchar"]`.

**What `theorem-proofs.py` checks.** For every row, drafts without
`proofs` included, it checks the statement shape below and evaluates the
decidable `WorldFits` and descriptor checks (by `decide` on the
elaborated world and units). A draft whose world names a missing entry,
or whose descriptor has a wrong-width scalar, is refused even though its
statement is a well-formed, false proposition with no proof to fail.
The negative fixtures for these are otherwise valid drafts.

- Each statement is, as written, `Common.CSpecOf [M₁.program, …] W FACT`
  and then `Common.MachineSpecOf [M₁.program, …] W FACT`, with the same
  `FACT` in both.
- The list is the `ast` modules' programs in order, and `W` is the
  `world` module's `world` (or `{}` with no `world`).
- `FACT` is one of three forms, chosen by `W.start`, and the start
  kind agrees with the row in programs.toml independently of `W` (a
  `run = true` row needs a hosted start, since its measured run starts
  at `main`, C17 5.1.2.2.1p1; a compile-only library row needs `.call`):
  - `Common.Says W (Common.Piece sep k s)`, with literal arguments, a
    non-empty `s` and the statement's `W`, for a hosted start;
  - `fun b => Common.Says W … b ∧ Common.Exits W n b`, for a hosted start
    only (a library function's return is not the process's exit, C17
    5.1.2.2.3p1);
  - `Common.Leaves W c Q`, where `W.start = .call sym c`, with `Q` a
    conjunction of `Common.BufIs` and `Common.RetIs` over literals
    (section 8.2). The rules: each `BufIs` has a non-empty byte list;
    `Q`'s `BufIs` and the descriptor's output extents (`CallIn.outs`,
    section 8.1) correspond one to one, each covering exactly the
    other; each extent lies in bytes the descriptor leaves
    uninitialised (`none`), so an input cannot be declared an output;
    `c.outs` may be empty only if `Q` has a `RetIs (some v)` (the
    return-only exception; a `void` function's `RetIs none` does not
    count); and a `RetIs` agrees with the entry's return type, its ABI
    shape and, for a buffer-relative result, the descriptor's buffers
    (C17 6.8.6.4p1). The descriptor is otherwise hand-written, and which
    buffer is the featured result is part of what the reader of the row
    reviews.

  So no fact is trivial, and a library row's fact names its own world's
  call. Sketch: PR 2 fixes the exact checks and their positive and
  negative rows; the rules are those above.
- The proofs compose the math theorem (section 10.1).

**Negative cases.** The existing negative-row generator in tests/run.sh
collects the rows' `ast` values into a set, which fails on a list. It
also reuses seven shared modules to make wrong-AST rows. The row-schema
PR rewrites it to generate independent negative rows, one per rule of
the checker above and per existing case (today's `otherstmt` and
`swapped` included), and a row without `summary`. Sketch: PR 2 fixes
the exact negative rows.

**Generation, replay and attachment: requirements only.** This part is a
labelled sketch. It states what PR 2 must establish, not how: the
manifest's fields, path normalisation, the gate's order and trigger
paths, dependency sampling, host eligibility and their fixtures are
PR 2's design, under its own review. `theorem-ast.py` is generalised
beyond its two current paths (a bench workload, and `repo_source`'s
one-source classic, which stay) to multi-unit, fetched and generated
programs.toml rows, compiling each unit as
collect.py does, by reusing `Program.compile_cmd`'s ordered arguments
(the row's include directories before its `defs`, the compiler-specific
flags, `FLAGS_STR` where it is defined, and `-x c`) rather than a
spelling of its own, at `-O1`, reading a fetched
record's sources from `$BENCH_CACHE` after bench/fetch.sh's digest
check. The requirements:

1. **The proved AST is the recording compilation's, and that
   compilation produced the measured object** (requirement 2; the
   timed attempts' own ASTs are not compared). One elaboration
   yields both the AST document and the list of files its preprocessing
   read. The AST record names only the presumed names of the system
   files a unit's tokens come from (a `#line` can change them, C17
   6.10.4p4), not a physical dependency list, so a quoted header of macros only would leave no trace; the
   read list comes from the frontend's own reads (`Intake.reads`), not
   a host `gcc -MD`, which predefines other macros and reads other
   headers. That is a driver prerequisite: today the driver refuses an
   AST record together with dependency output
   (`Driver.astRecordRefusal?`). The record's producer and its verifier
   (`--check-ast-record`) change together. Since a file only asked about
   (`__has_include`) is not read, and an absent one has a name but no
   resolved path (the record lists the lookups, `__has_embed`'s too,
   `source.lookups`, #1482, found or not, but the module comparison uses
   the post-intake document regenerated on the checking host), no
   file inventory fixes the AST, so
   the page compares an identity of the AST document itself, one that
   is the same on two hosts with the same inputs: host paths (the
   frontend's own header cache under `$XDG_CACHE_HOME` or `$HOME`
   included) must not enter it, either by producing the document with
   stable path spellings or by recording a normalised identity whose
   relation to the raw document is checked. A program's own `__FILE__`
   keeps the path the preprocessor saw (C17 6.10.8.1), so sources are
   preprocessed through fixed paths; no group C or D source uses it.
2. **The theorem attaches to the object that was measured.** The
   recording compile is untimed, with the timed compile's flags, and
   its object equals every timed attempt's object at the module's
   level, `-O1` (lean-cc records the level in the object); the theorem
   attaches to that column only. The guarantee is about the object: a
   `__has_include` answer that changes only an unused declaration can
   change the AST and not the object.
3. **The measured row is the approved row.** For a row attached by the
   new evidence (requirement 6's committed rows keep today's
   predicates, which do not inspect the build mode, so a compile-only
   collection of rgb with matching source, digest, defines and recipe
   still attaches, as today), the result's build mode
   (`build.link`, `build.run`) is the row's in programs.toml, and for a
   runnable row its lean-cc run was reached; a compile-only collection
   of hello from another table attaches nothing. Its ordered units, their
   source digests, its non-system inputs, defines, stdin, arguments and
   resolved ordered link arguments (`libs` and any generated
   `link-args`) equal the recorded ones. Arguments and defines are compared as their
   bytes before the collector's path redaction (strrev with `/var/hello`
   displays as `hello`), and absent `args` is kept apart from `[]`.
4. **Inputs are stable at the sampling points.** collect.py samples the
   stdin file and every dependency around each use. Each compiler's
   inventory comes from its own preprocessing (gcc's and clang's may read
   headers lean-cc's does not), and lean-cc's list is the authority for
   the AST. A disagreement at a sampling point attaches no theorem. A
   change made and undone wholly between two samples is not seen, as for
   the sources today (docs/TRACKER.md).
5. **Third-party ASTs are replayed, not committed** (below). A committed
   manifest, `TrackerTheorems/Generated.toml`, holds enough to
   regenerate every generated module and every field the page consumes,
   and a replay compares all of them before anything is built. A merge
   gate on one designated replay host (the tracker collection job's
   environment) runs replay, then the build of the proof closure, then
   theorem-proofs.py on every row, then the semantic audit, for any PR
   that changes an affected row, its generation or proof inputs, or the
   manifest. Elsewhere a row whose prerequisites are missing (a fetched
   record, the replay host's headers) is SKIP; rows built only from
   repository sources need no fetched record. On the gate, a missing
   prerequisite is fatal and reported apart from a mismatch.
6. **Committed rows keep today's predicates.** Fib and hanoi (a `bench`
   workload, a committed AST) and rgb (a plain repository row, a
   committed AST) attach as they do now, by their own two predicates,
   with none of the generated-row evidence, as does every other
   committed row registered at PR 2's base (ptrdiff, the P3 rows). Real
   collections of each are positive migration fixtures, and rgb with a
   changed plain recipe is a negative one. A statement link at a revision keeps today's
   checks, with the manifest committed there in place of a committed AST
   for a generated row.
7. **Section 2's gap is fixed.** collect.py extends the ordered digest
   list after a generation step adds units, before the first build.

**Third-party code is not committed.** A module generated from a
third-party source reproduces that source as an AST, and PLAN.md's
ground rules say that third-party material is fetched and never
committed. So these modules are written into a git-ignored directory
(`TrackerTheorems/Generated/`), and the modules that import them, those
rows' `Spec.lean` and proofs, are a separate Lake library,
`TrackerTheoremsGen`, outside the default target, built and audited
where their prerequisites are present (requirement 5).

The program's own modules (statements, models, proofs) are original work,
and are committed. Kim kept this rule for third-party sources we do not
modify (section 13, Q4). A freely licensed third-party source that a row
wants or needs to modify is vendored instead (ledger 170, Q4; PLAN.md's
dated note on vendoring, #930): committed to the repository
with its licence's notice, so its AST is committed like rgb's, provided
the unit includes no fetched, unmodified third-party header; a unit that
does keeps replay, since its AST reproduces that header too (C17
5.1.1.1p1, 6.10.2). No row planned here modifies one.

A vendored source's licence is checked against the committed copy and
its generated artifact; for the records named here:

- Conte's crypto-algorithms, WjCryptLib and branchless-utf8 are
  public-domain dedications;
- zlib's licence permits redistribution with its notice;
- amosnier's sha-2 is `Unlicense OR 0BSD` except for material reproduced
  from Wikipedia in `sha-256.c` (tests/MANIFEST), so that exception
  decides what notice the artifact needs.

## 4. Libc contracts

### 4.1 Where they live and what they may say

Each contract is a definition in `VerifiedCCSpec/C/Libc.lean`, beside
`putchar` and `hostedTop`. That file is trusted, but it is not
`Correctness.lean` text, so it needs no review hold. It may split into
`Libc/Stdio.lean`, `Libc/Mem.lean` and `Libc/String.lean` under a
`Libc.lean` that imports them. As implemented, `malloc` and `free` are
in `Libc/Alloc.lean`, imported by `Libc/Glibc.lean` (the umbrella that
also imports `Libc/Stdio.lean`). Its module documentation and
docs/TRACKER.md *Theorems* list every premise, as `putchar`'s does.

The rules every contract follows:

1. **`pre` may be stricter than C17, but `allowed` must cover the real
   library.**
   - A `pre` that rules out more calls than the standard does makes the
     theorem prove more, namely that the program makes no such call. That
     is sound.
   - An `allowed` that rules out a response glibc can give turns that
     real run into `envBad` where it is a breach (or leaves it with no
     source step, below); at a breach the guarantee ends before the
     response, with `Says` still holding of the output before it and
     `Leaves` of a completed return (sections 3.4, 8.2). The verdict,
     event by event ("rule 1's verdict"), is decided by `C.Step` in
     `VerifiedCCSpec/C/Step.lean`: its constructors and the predicates
     they use (`EnvViolation`, `AsmViolation`, `EnvRespOK`); this note
     does not restate their arms or guards. This is a labelled sketch,
     and the exact conditions are settled by PRs 3 and 4 under their
     own review. Sketch: the implementing PRs fix the exact fixtures against
     those definitions.

     So each
     excluded response is either impossible for glibc under the stated
     premises, or a named premise (section 4.9).
2. **Reads are permitted, and writes are listed.**
   - Every change the environment makes to modelled memory is a listed
     operation (docs/TRUST.md, the environment's operations). A function
     that changes modelled memory lists its writes (`EnvOp.write`). The
     library's private state is outside modelled memory (rule 6), and
     the machine-level bytes the environment may change unlisted (the
     free stack, `Open.Scribble`) are not the units' storage, so neither
     is listed.
   - A real `strlen` or `printf` reads the units' memory. An operation
     list may record such reads (`EnvOp.read`), and a listed read checks
     the byte and can expose a pointer fragment. So each contract allows
     reads, in any order and number, of the bytes the function may read
     (the string with its terminator, the source range), each with the
     value the view gives it. It does not require them. The listed reads
     are the abstract reads C17 describes (7.1.1p1, 7.24.6.3), not the
     instructions' loads: a vectorised `strlen` may load bytes after the
     terminator in the same readable page, and those loads are not
     reported. That is part of the reporting premise of rule 8. The tests
     include a reported read one byte past the terminator, which is
     refused.
   - Reads may be interleaved with the other operations, in any order
     that keeps the outputs, or the writes, as the contract requires.
   - The waiting lemmas (section 10.2) carry the read's placement
     obligation (`Mem.EnvPlaceFail`).
3. **Each contract gives the type** (`Contract.type`: C17 7.21.6.3p1 and
   the others) in its home unit, `homeOf S f` (section 3.1).
   `ExtDefOK` checks it against every unit's declaration (6.2.7p2). The
   home is unit 0 for a type with no unit-local composite or
   enumeration, and for `FILE`-typed
   functions the first unit (the proposed tie-breaker) whose tables give it a compatible prototyped
   type over that unit's `FILE` (section 3.1).
4. **A pointer argument designates its object by provenance.** A string
   or a byte range is read through the argument's `PtrView`. Some block
   among its `blocks` must contain the whole string, up to and including
   its terminator, or the whole non-empty range, from the address on. An
   ambiguous pointer (`.amb`, two candidates) is accepted through the
   candidate that holds it: a pointer loaded from integer bytes at the
   start of `b`, where `a` ends, reads `b`. A pointer whose only
   provenance is `a`, one past its end, designates no byte, so it does
   not designate `b`, though its address equals `b`'s start (C17
   6.5.6p8).

   ```lean
   /-- `p` designates a block that holds the string `s` and its
   terminating null byte, from `p`'s address on. -/
   def StrAt (V : SharedView) (p : PtrView) (s : List (BitVec 8)) : Prop
   ```

   `StrAt` checks the block and then reads the bytes by address. The
   tests include a pointer into `b`, an ambiguous pointer at `b`'s start
   (accepted), and the one-past pointer derived from `a` (refused).

   `StrAt` needs the argument's provenance, which only `pre` has
   (`ArgView.ptr`). `allowed` gets the ABI values and the current view,
   so it reads by address: `BytesAt V a s`, the bytes of `s` and its
   terminator at address `a` in the view, every byte of `s` non-zero, so
   the terminator is the first null (C17 7.1.1p1). `s` is unique where
   the view's `byte` is single-valued on the range read: in `A, 0, B, 0`
   only `A` qualifies. `SharedView.byte` is a relation with no such
   field: a hand-built view relating `a` to both 0 and 65, and `a + 1`
   to 0, admits both `[]` and `[65]` (a fixture asserting both). The
   view `allowed` reads is `m.sharedView`, so the lemma is stated over
   `m.sharedView.byte` under `MInv m`: two witnesses at one address have
   the same block, contents and base (`sharedAt_unique`), and `intByte`
   gives one value, so `s` is unique. The implication `StrAt → BytesAt`
   needs no such premise. `StrAt` itself requires only that the bytes
   of `s` are nonzero and that the next byte is the first terminator,
   not single-valuedness. The tests
   include an object with two terminators and data between them. Each contract states the
   provenance check in `pre` and its response in terms of `BytesAt` at the
   argument's address, and a lemma shows that on a call `pre` admits,
   `StrAt V p s` gives `BytesAt V p.addr s`, so the two agree. This holds
   for the format, `%s`, `puts`, `fputs` and `strlen`.

   A block is a complete object, so a string or range may run from one
   member into the next (`struct { char a[1], b[1]; }`: `strlen(x.a)`
   finds the terminator in `b`). C17 bounds it by the designated member
   (6.5.6p8, 7.1.1p1). The semantics' pointer arithmetic and builtins are
   bounded by the block too, a documented *more defined than C17* choice
   (docs/C-SEMANTICS.md, *Pointer arithmetic within a structure*, `c17-14`)
   that decision 52's subobject provenance will tighten. The contracts
   follow the semantics: bounded by the block now, and by the designated
   subobject when decision 52 records it. A program pointer does not
   carry its designation in the current semantics, so in general no
   contract or `CallsOK` clause can check it before then (a direct
   argument expression such as `x.a` can sometimes be recovered, as
   section 4.10 does for volatility). No tracker row's call
   crosses a member boundary.
5. **The I/O operations denote the stream's bytes.** `EnvOp.output 1 v`
   in a stdio response is the byte the call delivered to the stream
   `stdout`, and `EnvOp.input 0 v` is the byte the stream `stdin`
   delivered to the call. Neither is a host `read` or `write`, which the
   buffering may do at other times (C17 7.21.3p3). `putchar`'s contract
   already reads output this way.
6. **Foreign code, and the library's own state.** Every contract
   inherits `putchar`'s premises in `VerifiedCCSpec/C/Libc.lean`: foreign
   code (a constructor, an `atexit` handler, a signal handler) runs
   inside the startup, `exit` or a call only as those premises allow,
   the stricter ones inside a call; a signal that ends the process
   during a call is outside the contract; and the library's private
   state, its streams' buffers included, is outside modelled memory.
7. **Diverging is `False`** for every function here. Each one returns.
   `Step.envIdle` is not checked, so an idle call is still a behaviour,
   which the facts allow (sections 5, 8.2 and 9).
8. **A pending call makes progress.** Every `envStep` a contract admits
   has at least one `.output` operation, and after it the call's outputs
   so far are a prefix of the text the call writes (the rendering,
   section 4.3). So the contract refuses a response at the step that
   writes a wrong byte, even if the call never returns; whether that
   response is a breach or has no source step is rule 1's verdict. A
   call has finitely many
   `envStep`s, since no contract admits an infinite sequence of them
   (`Beh.react` inside a library call). Only the stdio contracts admit
   `envStep`s at all.

   The other contracts report their whole effect on modelled memory in
   the `extRet`: a
   `memcpy`'s or `memset`'s writes, an allocation, a release. That is a
   second named premise, by rule 1: a real call does its work before it
   returns, and the reads and writes are listed with the return. A run
   whose environment reports part of the effect in an earlier `envStep`
   is `envBad` there when `C.EnvViolation` makes it a breach (rule 1). The tests include a correct partial write in an
   `envStep` (refused, by this premise) and a wrong byte at the return
   (refused, by the contract).

   A response with reads and no output, before blocking, is not
   admitted. That is a named premise about the library, by rule 1: the
   reads a call makes are reported with its next output or with its
   return. C17 7.21.3p3 does not fix how a call's work is grouped into
   responses, and the reads are optional, so a real run that blocks after
   reading is described by the behaviour that omits them. A run whose
   environment reports a read-only response anyway is `envBad` there
   when `C.EnvViolation` makes it a breach, and the guarantee ends
   before it; otherwise it has no source step (rule 1). The tests
   include both.

### 4.2 `putchar`, and `stdout` as an object

Fizzbuzz calls `fputs(…, stdout)`, which reads the object `stdout`
(glibc's `extern FILE *stdout`). The unit then uses library state, which
`putchar`'s text puts outside the contract. And glibc's `putchar` reads
`stdout` too, which, once the object is modelled memory, a response
could list. `Libc.putchar.allowed` admits only output operations, so it
refuses every response containing a read; whether that response is a
breach or has no source step is rule 1's verdict (section 4.1).

So a world with both `putchar` and `fputs` gets a variant contract,
`Libc.putcharS so`,
where `so` is `syms "stdout"`. It is `putchar`'s contract with reads of
the 8 bytes at `so` admitted, before or after the output. Worlds without
`fputs` keep `Libc.putchar` unchanged, so fib's, hanoi's, rgb's and ptrdiff's `putchar`
call lemmas and internal derivations carry over (their top-level wait
and new obligations are reproved, section 3.1). Sketch: PR 3 fixes the
exact contract and its fixtures; the rule is section 3.1's selector: an
unlisted `putchar` gets `Contract.any`, a listed one gets `putcharS`
exactly when `fputs` is listed too, and `Libc.putchar` otherwise.

The premise of the variant reads as follows:

- the units may read `stdout`, which then becomes modelled memory;
- whenever the units read `stdout`, it holds the library's own `stdout`
  stream, open and of byte or no orientation;
- the units do not use the stream's control object (`_IO_2_1_stdout_`);
- the stream's buffer is not modelled memory, `Libc.putchar`'s buffer
  premise carried over: a `setvbuf`-supplied array in modelled memory
  is outside the contract (the programs call no `setvbuf` or `setbuf`).

Nobody writes `stdout`, and that is enforced:

- the environment's side is checked. The world's top-level caller is
  `Libc.hostedTopS fm so`, which is `hostedTopAt fm` with no `EnvOp.write` to
  `[so, so + 8)` in its operations (and so is the `argv` caller's, section
  6); fizzbuzz exposes, so its caller also admits no entry allocation
  (section 3.5). No stdio contract admits a write there, and `memcpy` and `memset`
  refuse a destination range that meets it (section 4.8). So no
  installed contract can write `stdout`;
- the units' side is proved, as `CallsOK`'s clause over every step of
  every execution, silent steps included (section 4.10).

The stream's validity is a premise on the environment, as "`stdout`
open" is today. The C theorem's universal conjunct covers every startup
memory in its domain (for fizzbuzz, which exposes, the startups that
satisfy section 3.5's exposure reservation), whatever `stdout` holds
there, and its contracts treat that value as the
stream. So the formal executions include ones where `stdout` holds 0, in
which `fputs(s, 0)` is treated as a write to `stdout`. A real process
satisfies the premise, so the corollary is about real runs. Per Q2's
answer (section 13), each such row states the premise on its page,
together with the headroom qualification when the row exposes (Q5).

### 4.3 `printf`, with a fixed-format subset

`Libc.printf` lives in `Libc/Stdio.lean`, with a format model
`Libc.Fmt`:

```lean
inductive Fmt.Conv | d | ld | u | lu | s | c            -- %d %ld %u %lu %s %c
inductive Fmt.Piece
  | lit (b : BitVec 8)                                   -- a byte other than `%`, below 0x80
  | pct                                                  -- `%%`, alone
  | conv (width : Option Nat) (c : Fmt.Conv)            -- width: decimal, no leading 0
inductive Fmt.Arg | int (bits : AbiVal) | str (bytes : List (BitVec 8))
def Fmt.parse : List (BitVec 8) → Option (List Fmt.Piece)     -- none outside the subset
def Fmt.render : List Fmt.Piece → List Fmt.Arg → Option (List (BitVec 8))
```

**The subset.**

- The conversions are `%d %ld %u %lu %s %c`, each with an optional field
  width. The width is a decimal number starting with a digit 1–9, since
  a leading `0` is a flag (C17 7.21.6.1p6). It right-justifies with
  spaces (p4).
- `%%` stands alone, and takes no width and no argument (p8).
- Literal bytes are ASCII and are not `%`. That keeps the format in the
  initial shift state (p3), and includes `'\n'`.
- Arguments beyond those the format uses are evaluated and ignored (p2).

That covers hello, sieve (`%d`), times (`%2d`, `%3d`), wc (`%ld`) and
collatz (`%6lu`, `%4d`, `%lu`). The task also listed fizzbuzz, which calls
`fputs` and `putchar` but not `printf` (section 4.5).

**The contract.** Sketch: PR 3 fixes the exact contract and its
fixtures; the rules are:

- `pre`: the first argument is a string (`StrAt`) that `Fmt.parse`
  accepts, and each conversion has an argument, an integer value for
  `%d %ld %u %lu %c` and a string for `%s`. A format outside the subset
  fails `pre`, stricter than C17 and sound by rule 1; argument types are
  `CallsOK`'s (section 4.10).
- `allowed`: each conversion's value is read at its width (32 bits for
  `%d %u %c`, 64 for `%ld %lu %s`); a call whose widths do not fit
  (`printf("%ld", (int)7)`, C17 7.21.6.1p9) admits no response, and a
  response's step verdict is rule 1's (decided by `C.Step` in
  Step.lean). The responses are `envStep`s while pending, each with at
  least one output (rule 8; a `printf` may write part of its output and
  block, 7.21.3p3), and an `extRet`, all with any reads rules 2 and 4 permit (and of
  `stdout` in a world with `fputs`, section 3.1). Over all of
  them the outputs in order are exactly `Fmt.render`'s bytes with the
  result their count as an `int`, or a prefix of them with a negative
  result (an output error, 7.21.6.3p3). The rendering is at most
  `INT_MAX` bytes by `CallsOK`, stricter than C17 (J.2 makes undefined
  only a call that transmits more), and sound by rule 1.
- `type`: `int printf(const char *restrict, ...)`, variadic; the
  variadic arguments arrive after the default argument promotions, and
  a `%s` string is read through the view, the call sharing the blocks
  its arguments reach (`ExposeClosure`).

**The renderer.** `Fmt.render` is computable, over extracted byte lists
(`Fmt.Arg.str`). The contract relates the view to them through
`BytesAt`, after `pre`'s `StrAt` (section 4.1, rule 4).
`BytesAt` is the relation (since `SharedView.byte` is one); on fixed
pieces and arguments `Fmt.render` returns one result. `Fmt.render` is
trusted as part of the contract. Its specification is:

- decimal rendering (`Nat.toDigits 10`), with a leading `-` for a
  negative `%d` or `%ld`;
- `%c`'s argument converted to `unsigned char` (p8), byte 0 included;
- `%s`'s bytes up to the terminator;
- padding to the width.

`tests/lean` checks it byte for byte against a compiled C reference
(gcc and glibc) on accepted, defined cases, and checks the rejections on
`Fmt.parse` and `pre` directly. Sketch: PR 3 fixes the exact cases.

### 4.4 `puts`

`puts(s)` (C17 7.21.7.9). Sketch: PR 3 fixes the exact contract and its
fixtures; the rules are `StrAt` of `s` in `pre`, and responses as for
`printf` whose outputs are the string's bytes and then `'\n'` with a
non-negative result, or a prefix of them with `EOF` (7.21.7.9p3).

### 4.5 `fputs` to `stdout`

`fputs(s, f)` (7.21.7.4). Sketch: PR 3 fixes the exact contract and its
fixtures; the rules are:

- `pre`: `StrAt` of `s`, and `f` equal to the value of the object
  `stdout` (the 8 little-endian bytes of the view at `syms "stdout"`); a
  call with any other stream fails `pre`, sound by rule 1. The stream's
  validity is section 4.2's premise;
- responses as for `printf`, with reads of the string and of `stdout`:
  the string's bytes with a non-negative result, or a prefix of them
  with `EOF` (7.21.7.4p3). No newline is added (p2).

### 4.6 `getchar` with a fixed stdin

`getchar` (7.21.7.6) takes the world's stdin as a parameter (present
whenever `getchar ∈ W.libc`, by `WorldFits`; `some []` is an empty file),
`Libc.getcharFrom (inp : List (BitVec 8))`.

`ContractOK` passes `allowed` the trace before the response, and that
trace already ends with the pending call's `extCall "getchar"`. So let
`k` be the number of earlier **completed** `getchar` calls in `log`,
those with a matching `extRet`.

- For `k < inp.length`, the call returns `inp[k]` zero-extended to `int`,
  with ops `[.input 0 inp[k]]`. The byte is the one the stream delivered
  (rule 5): glibc may fill its buffer with one host read and serve later
  calls from it.
- Otherwise it returns `EOF`, with no ops, as many times as it is called.

The byte is returned as `unsigned char` converted to `int` (C17
7.21.7.1p2), so `0xff` returns 255. Its premises include `stdin` open
for byte input, of byte or no orientation (C17 7.21.2p4-5), as section
4.2's are for `stdout`.

As implemented (PR 6, `VerifiedCCSpec/C/Libc.lean`), `allowed` asks
for no argument and the one `extRet` above, and nothing else (no
`envStep`, no read; so `WorldFits` refuses a world with `getchar` over
a link in which a unit uses or defines the object `stdin`, or
`_IO_2_1_stdin_`, which would make the library's state modeled
memory); `diverge` is `False`; the
type is `int getchar(void)` in unit 0. `k` is `Libc.doneCalls
"getchar" log`: a scan that pairs each `extRet` with the innermost
pending `extCall`, so a call completed inside a callback counts and the
pending call does not. The world installs it as `getcharFrom (W.stdin.getD
[])`, and `WorldFits`'s `StdinFits` asks for a `stdin` exactly when
`getchar` is listed, not `getchar` with `fputs`, and with `getchar` no
symbol of the link named `stdin` or `_IO_2_1_stdin_`. Until PR 2's
generated world lands, `theorem-proofs.py` checks the world's `stdin`
against the row's programs.toml `stdin` file, a file git tracks, byte
for byte (reporting its SHA-256), with a world written as a list of
byte literals.

The statement is "on this input". A response that differs from this
contract is outside it, and is a breach or impossible by rule 1's verdict
(section 4.1; the shape is an `int` result, C17 7.21.7.6): another
byte, or `EOF` before the end. After the last byte, a read error returns the same `EOF` as the
end of the file, and the trace cannot tell them apart. The contract
accepts both. That is right for wc, whose output depends only on the
bytes read.

`world`'s stdin is generated from the row's `stdin` file and
digest-checked (section 3.6), so wc's fact is about
`scripts/tracker/classics/wc.input` as committed.

### 4.7 `malloc` and `free`

As implemented (`Libc.malloc` and `Libc.free`,
`VerifiedCCSpec/C/Libc/Alloc.lean`, ahead of the rest of PR 8; fixtures
in `tests/lean/AllocTests.lean`), the rules are:

- **`malloc(n)`** (7.22.3.4): `pre` is `True`. For `n > 0` the result is
  a pointer `p` with `p % 16 = 0` (glibc's `MALLOC_ALIGNMENT` on x86-64,
  covering every fundamental alignment, 7.22.3p1) announced by
  `[.alloc p n]`, which `EnvOps.alloc` gives fresh, indeterminate, shared
  and exposed storage outside the image area; a null result for
  `n > 0` is excluded by the memory-enough premise (section 4.9). For
  `n = 0` the result is null with no ops: `EnvOps.alloc` refuses size 0,
  and the non-null response C17 7.22.3p1 permits is excluded, a named
  premise (section 4.9). The semantics checks an access's alignment
  against the address (`Mem.Aligned`), not the block's recorded
  alignment, so the address fact is what listsort's `struct node`
  accesses need.
- **`free(p)`** (7.22.3.3): `p` is null (no ops), or some block among its
  `PtrView.blocks` is at offset 0 and is a live `malloc` block, and the
  response is `[.free base]` with a `void` result. A block is a live
  `malloc` block when the last `.alloc base n` in `log`, over every
  response, is a `malloc` response's, and no `.free base` follows it;
  provenance decides, so a pointer whose only candidate is a neighbour
  one past its end is refused, and owner `.envHeap` is not enough (every
  announced block has it). Accepting only `malloc`'s results, not
  `calloc`'s, `realloc`'s or `aligned_alloc`'s, is sound by rule 1.

The implementation fixes what the rules leave open:

- **Which response is `malloc`'s** (`Libc.heapOps`): the `extRet`
  directly after an `.extCall "malloc"` in `log`. The event after a
  call's `extCall` is always a response to that call, and
  `Libc.malloc` admits no `envStep` or call in, so it is the call's
  `extRet`; an allocation in any other event (another function's
  response, the startup's call in) is not a `malloc` block's.
  `Libc.mallocLive log a` holds when, of the allocations at `a` and the
  releases of `a` in `log`, the last is a `malloc` response's
  allocation, which is the rule above.
- **The checks are split as for the stdio contracts**: `free.pre` makes
  the provenance and liveness check (only `pre` sees `PtrView`), and
  also asks the candidate's kind to be `.object true .envHeap`; the null
  case is `p.addr = some 0`. `free.allowed` reads the argument's
  address only: no operation for 0, exactly `[.free a]` otherwise, and
  a `void` return (`extRet none`).
- **`malloc`'s ABI values**: the argument and the result are 64-bit
  (`size_t` and `void *` on x86-64), and the result for `n > 0` is
  stated non-null explicitly (0 is a multiple of 16), though
  `EnvOps.alloc` would refuse address 0 too.
- **Types**: `void *malloc(size_t)` and `void free(void *)`, in unit 0
  (no composite), and both are entries of `Glibc.lib`, checked against
  the header unit; their contracts need no `CallsOK` condition
  (`LibFn.callClause` is `True` for them).
- **The world**: `LibFn.contract?` gives them their contracts whenever
  listed (they read neither `stdout` nor the units' bytes), and
  `Common.LibOK` admits them, refusing a world that lists `free`
  without `malloc` (so does `scripts/tracker/theorem-proofs.py`).

### 4.8 `memcpy`, `memset` and `strlen`

These are in `Libc/String.lean`.

**Pointer validity.** For a length `n > 0`, each pointer argument
designates, by rule 4, a block holding all `n` bytes from its address
(a candidate of an ambiguous pointer, such as a call descriptor's buffer
next to another, included).
For `n = 0`, each must still be a valid pointer (7.24.1p2): not null, and
into or one past an object it designates. Accepting the one-past pointer
(6.5.6p8 permits forming it) and judging a destination by the preceding
object's writability is the repository's reading of those clauses
(docs/C-SEMANTICS.md), not C17's text. A destination must designate a
writable object even then, as the repository's builtin `memcpy`
requires. So `memcpy((void *)const_array, src, 0)` fails `pre`.

Sketch: PR 8 fixes the exact contracts and their fixtures; the rules
are:

- **`memcpy(d, s, n)`** (7.24.2.1): validity as above, `d`'s object
  writable, and in a world with `fputs` the destination range disjoint
  from `stdout`'s 8 bytes; the two ranges disjoint as ranges, not blocks
  (overlap is undefined, p2); every source byte has an integer value in
  the view, stricter than C17 and sound by rule 1. The responses read
  within the source and write within the destination, in any order and
  number, each write of destination byte `i` writing source byte `i` and
  every destination byte written at least once; the result is `d`'s
  address (`AbiVal.mk 64` equality), which the caller decodes again
  (`OfAbi.ptr`), so it can be ambiguous where the builtin returns `d`
  itself (p2–3).
- The contract is tracker-only, `Libc.memcpyT`. A fragment of a revealed
  pointer has an integer value in the view, so the contract alone would
  accept copying it, and a later load of the copy could gain a
  provenance candidate the source never had. PLAN.md requires the shared
  `memcpy` contract's own `pre` to reject every pointer fragment, through
  a per-byte fragment tag this note does not implement; so `memcpyT`'s
  docstring says it is sound only with `CallsOK`'s clause, it is
  installed only by tracker worlds, whose statements all carry `CallsOK`
  (which requires integer bytes in the units' memory, section 4.10), and
  PLAN.md's shared contract stays outstanding.
- **`memset(d, c, n)`** (7.24.6.1): validity as above, `d`'s object
  writable, and in a world with `fputs` the range disjoint from
  `stdout`'s 8 bytes; writes within the range of `c` converted to
  `unsigned char`, every byte at least once, and the result `d`'s
  address, decoded again by the caller (p2–3).
- **`strlen(s)`** (7.24.6.3): `StrAt` of `s`; reads of the string, and
  the result its length as `size_t` (`AbiVal.mk 64`).

A copied pointer becomes integer bytes. A later load of them through an
object-pointer type (a function-pointer load goes through
`Mem.Decode.fnInts` and `IntToFunPtr` instead, C17 6.3.2.3) recovers the provenance of an exposed pointee (`Mem.Decode.ptrInts`,
`Mem.IntToPtr`). When another exposed block ends where the pointee
starts, the load gives an ambiguous pointer (`.amb`). An access,
arithmetic or comparison then resolves it under the semantics' rules,
committing a choice where they say so; `Mem.norm` alone does not, while
both blocks live. No tracker program copies pointers.

**Volatile and const objects.** The builtin `memcpy` is undefined when a
non-zero-length copy's bytes include a volatile object (`volCopy`); a
zero-length copy accesses no byte, and is defined even at a volatile
object. C17 does not say how the library accesses the bytes: the
repository's model takes them as non-volatile `unsigned char` accesses,
which C17 6.7.3p7 (N1570's p6) makes undefined (docs/C-SEMANTICS.md,
*Builtins*). `SharedView` does not record volatility, so the
contracts cannot check this. `CallsOK` does, with `volCopy`'s condition,
by length and by the range accessed (section 4.10). The same clause
covers the bytes `strlen`, `puts`, `fputs` and `printf` read.

A `const` member of a writable structure is not checked by the builtin
(`Red.memcpy` checks the block's writability; docs/C-SEMANTICS.md,
`c17-6`), and the intake refuses such members (`Slice.memberOk`). So no
program reaching the contracts has one, and the contracts check the
block's writability, as the builtin does.

The external calls agree with the builtins in these checks only. They
differ in one other respect: a non-empty builtin copy commits an
ambiguous operand to its holding candidate (`memcpy_commits_amb`), and
a zero-length one may record a pick, while an external call's reads and
writes by address commit nothing for the caller's pointer. A later `p -
1` could tell the two apart; no tracker row does that.

The units may instead reach `memcpy` as `__builtin_memcpy`, which the
frontend elaborates to its own node (`Builtin.memcpy`); then the
semantics' own builtin applies, and no contract does. `__builtin_strlen`
and `__builtin_memset` are elaborated as ordinary calls of the external
`strlen` and `memset` (the frontend's `Ast/LibcBuiltins.lean`), so they
need those contracts and `CallsOK`'s clauses like the plain spellings.
Each program's proof uses whichever form its AST has.

### 4.9 Library failures

The contracts treat failures in two ways:

- **Output errors stay inside the contracts.** `putchar`, `printf`, `puts`
  and `fputs` may fail, and the programs ignore the result, so what they
  compute does not change.
- **Input and allocation failures are premises.** A `getchar` response
  other than the fixed input's, and `malloc` returning null for `n > 0`,
  change what the program computes. A fact covering them would need
  per-program disjuncts. The contracts exclude them, so such a run is
  `envBad` where rule 1's verdict makes the response a breach, and the statement reads
  "on this input, with memory enough". A separate premise, not about
  memory: `malloc(0)` returns null (C17 7.22.3p1 lets the
  implementation choose); its non-null result is excluded the same way.

Section 13's Q1 answer chose this split, with the written-bytes rule of
section 5.

### 4.10 What the contracts cannot see: `CallsOK`

Some C17 conditions on a library call depend on information the contract
does not get:

- **printf's argument types.** Each conversion's argument must have the
  conversion's promoted type (C17 7.21.6.1p9). The contract sees no C
  types (`ArgView`, `AbiVal`). So a `long long` passed to `%ld` has the
  same view and bits as a `long`, and an `int` and a `long` of value 7
  have the same view.
- **Volatile objects** in the bytes a call accesses, and **pointer
  fragments** in a copy's source (section 4.8).
- **The length of `printf`'s output**, at most `INT_MAX` (section 4.3).
  The contract could compute it from the rendering it already checks;
  it is in `CallsOK` because the theorem bounds the whole rendering on
  the call side, including an execution that fails early or idles before
  any response.
- **Writes to `stdout`** by the units (section 4.2).
- **Calls to unlisted functions.** A function outside `W.libc` has
  `Contract.any`, whose response may write anything shared, `stdout`
  included.

These are of three kinds. The argument types and volatile accesses are
mostly C17 undefined behaviour (7.21.6.1p9; for the volatile accesses,
6.7.3p7, N1570's p6, under the model's reading of the library's
accesses, section 4.8), which a contract that accepted them would make
defined. Stricter than C17, and
obligations the sample theorems take on by rule 1, are the rendering
bound (section 4.3), the refusal of a `memcpy` copying a pointer's
representation (`memcpy(&q, &p, sizeof p)`, defined by C17 6.2.6.1p4
and 7.24.2.1p2; section 4.8), and the refusal of a `volatile char *`
`%s` argument that points at a nonvolatile array.
The `stdout` and unlisted-call clauses are premises of the world: they
keep the library's state and the program's library use inside what the
contracts model. All are proved per program, so the C theorem has a
conjunct for them:

```lean
/-- In every execution from `c₀`: every external call meets the
conditions of its contract that need the call's C types or the units'
own memory, and no step of the units writes `stdout`. -/
def CallsOK (S : C.Linked) (W : World) (syms : String → Nat) (A : Nat → Prop) (c₀ : …) : Prop
```

Its call clauses are stated over the states at each call
(`CallStep.external`), where the semantics has the argument expressions'
types and the units' memory. They hold when:

- each library call's type agrees with the library's own elaborated
  definition (`<stdio.h>` and the others in the library's type table,
  section 3.1), not only with the installed home type: for a call
  through an unprototyped declaration, its promoted argument types are
  compatible with the definition's parameters (C17 6.5.2.2p6, 6.2.7p1).
  So a unit that completes `struct _IO_FILE` differently and calls
  `extern int fputs();` with its own `struct _IO_FILE *` fails, though
  its declaration is compatible with glibc's prototype and the
  incomplete home type accepts the argument; the fixture pair changes
  only that argument's type, keeping the stream address;
- each `printf` argument's promoted type is exactly the conversion's:
  `int` for `%d` and `%c`, `unsigned int` for `%u`, `long` for `%ld`,
  `unsigned long` for `%lu`, and for `%s` a pointer to a character type
  (`char`, `signed char` or `unsigned char`, any qualification but
  `volatile`; a `volatile char *` to a non-volatile array is refused too,
  a condition of the sample theorems, not C17 undefined behaviour,
  6.7.3p7, N1570's p6), pointing into a live block that holds the string and its
  terminator from that address (the semantics' block bound), the string
  read from there. C17 7.21.6.1p8 asks for an array of character type;
  the model keeps no effective type (`Mem.Block` has no such field,
  docs/C-SEMANTICS.md, *Effective types*: not enforced, more defined than
  C17), so a terminated byte sequence in storage last stored as `int` is
  accepted, a documented more-defined point inherited from the
  semantics, not a check `CallsOK` claims. `printf("%s", a + 1)` of
  `"abc"` prints `bc` (7.21.6.1p8–9, 7.1.4p1, 6.2.5p15). The latitude of 7.16.1.1p2 is for `va_arg`, not for
  `printf`'s conversions, so `printf("%u", (int)7)` fails;
- the rendering at those types is at most `INT_MAX` bytes;
- for a non-zero length, the call accesses no volatile object that the
  source semantics represents (an `EnvOp.alloc` block, and an
  `EnvStatic` object with no linked symbol, record no volatile ranges,
  docs/C-SEMANTICS.md, c17-60; a foreign object with a linked symbol,
  such as another component's `extern volatile char v`, records its
  ranges through `InitBlock.objEnv` and is checked, with a fixture
  pairing a one-byte read of each), judged as
  the builtin judges it (`volCopy`): by the object the argument
  designates where the semantics records it, so that copying an ordinary
  union member is accepted though a volatile sibling occupies the same
  bytes (`memcpy_member_not_volCopy`), and by the bytes of the range
  otherwise;
- every external call is to a function of `W.libc`, so `Contract.any` is
  never reached;
- a `memcpy`'s source range holds integer bytes in the units' memory, no
  pointer fragment (section 4.8);
- a string's read extent, for the volatile clause, is its length plus
  its terminator: an empty string's call still reads the null byte.

Its `stdout` clause is over every step, silent ones included: in a
world with `fputs`, no step changes a byte of `stdout` (`StepClause`,
`StdoutKept`: each of the block's first eight bytes, compared between
the memories before and after the step, is the same abstract byte,
provenance and pointer fragments included, or reads as the same defined
byte value in both, `Mem.intByte`). A store followed by a later
restoring store is excluded, since the state between them differs.
*Deviation (PR 3, coordinator's ruling):* this note first asked the
clause to inspect the step's stores, so that a single store of the value
already there would be excluded too; the semantics records no per-step
stores, and such a step (`stdout = stdout;`) leaves `stdout`'s value as
it was, which the library cannot observe, so it is accepted. From
integer startup bytes it stores the same address as fragments, which the
byte-value comparison admits (a pinned test of that representation
change; the reflexive case is pinned too, with no assignment step). `CallsOK` takes the program, the world and `syms` for
these clauses.

It is proved by each program's call rules, alongside the precondition
obligation, and by a no-write invariant carried through `Reach` and
`c_exec`. The tests include a wrong-width argument (an `int` for `%ld`),
a same-width one (a `long long` for `%ld`), a same-width signedness
mismatch in each direction (`int` for `%u`, `unsigned` for `%d`), and
`%s` of an `unsigned char` array and of a `const char` array (accepted),
the overlapping-union `memcpy` (accepted), a pair of stores that change
and restore `stdout` (refused), a `putchar`-only world that reaches a
well-typed call to `puts` (refused, whatever `puts` then does), a copy of
a pointer's bytes (refused), `strlen` of an empty string whose
terminator is volatile (refused), and `memcpy(d, s, 0)` with valid
operands and a pointer fragment or a volatile byte at `s` (accepted),
beside the same copy of one byte (refused).
`CallsOK` is in `TrackerTheorems`, and is read with the statement. Kim
chose it over a contract-format change (section 13, Q5 a).

## 5. The text a fact is about

Today `text` reads each `putchar` call's argument from its event, so a
fact is about attempts. A `printf` event carries only the format's
address (`extCall "printf" [ptr, …]`), and the rendered text depends on
memory the trace does not record. So the attempt of a `printf`, `puts` or
`fputs` call cannot be read from the trace.

The proposal is to read the text from the bytes the output functions'
responses wrote:

```lean
/-- The output functions: those whose responses write to `stdout`. -/
def IsOut (f : String) : Prop := f ∈ ["putchar", "printf", "puts", "fputs"]

/-- The bytes written to `stdout`: the `EnvOp.output 1` ops of the
responses (`envStep`s and the `extRet`) to output-function calls, each
response paired with its own pending call, in order, up to and including
the first `extRet` that reports an error (a negative result, or `EOF`). -/
def written (tr : List Event) : List Char
/-- Whether the trace has an output-function response that reports an
error. -/
def OutFailed (tr : List Event) : Prop
/-- `tr` ends inside a pending call of a function of `W.libc`: its last
unanswered event is that call's `extCall`, followed only by that call's
`envStep`s. -/
def Pending (W : World) (tr : List Event) : Prop

def Says (W : World) (P : List Char → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ (¬ OutFailed tr ∧ P (written tr)) ∨
      (OutFailed tr ∧ ∃ T, P T ∧ Bytes T ∧ written tr <+: T)
  | .envBad tr => ∃ p e T, tr = p ++ [e] ∧ P T ∧ Bytes T ∧ written p <+: T
  | .diverge tr => Pending W tr ∧ ∃ T, P T ∧ Bytes T ∧ written tr <+: T
  | _ => False
```

- For a terminating run with no output error, the fact is about exactly
  what was written; a diverging one gives only a prefix of a text with
  the fact. The empty startup trace's arm is unconditional and supplies
  no such text: a satisfying text, where a row needs one, comes from the
  successful execution `Realizable` provides.
- With an error, what was written up to the first error is a prefix of a
  text with the fact.
- A breach's own response is not counted (`written p`, with `p` before the
  breaching event `e`), whatever its operations (section 3.4).
- `getchar`'s `EOF` is no output error: wc's loop ends with one before it
  prints, and the fact is about its whole line. The implementing PR tests
  a trace with `EOF` and then a correct line, which satisfies the fact,
  and one with `EOF` and a wrong line, which does not. Separate direct
  traces test the output cutoff: a failed `putchar` followed by a
  successful one, whose second byte `written` must not count. `written`
  sees only the trace, which cannot tell a breaching `envStep` from a
  compliant one, so the breach case is a test of `Says (.envBad …)`, which
  takes `written` of the prefix before the breach: a partial `printf`
  `envStep`, then a breaching one whose byte is incompatible with the
  featured text, which must still satisfy the fact. The test asserts
  the exact `written` (the good `h` kept), and, on the same behaviour, a
  negative `¬ Says W (Piece '\n' 0 "yellow") b`, which holds only if
  `h` is kept: so a `Says.envBad` that drops the whole pending call is
  caught.
- The environment may idle in any contracted call (`strlen`, `malloc`,
  `memcpy`, …), not only in an output call. So `Says` admits a trace that
  ends with any call of `W.libc`, and takes the world as a parameter.
  The trace may also end inside a pending output call after `envStep`s
  with partial output, which `written` counts: `Pending` allows the
  call's `envStep`s after its `extCall`. The tests include `printf`
  writing `h` in one `envStep` and then idling.
- No behaviour is an infinite sequence of `envStep`s inside a call
  (`Beh.react`): rule 8 of section 4.1 bounds them. Nor is there an
  infinite sequence of calls that each return: each row's `Reach`
  derivation proves the program terminates. So `Says` needs no `.react`
  case.
- A `putchar` success writes its argument, so fib's, hanoi's, rgb's and ptrdiff's
  `Outcome` implies the new `Says`. Their facts are reproved through a new
  `says_of_outcome`, reusing their internal derivations and `putchar`
  call lemmas; the top-level wait under `hostedTopAt` and the new
  obligations are new proofs (section 3.1, PR 2).

This changes the meaning of the four published statements (fib's,
hanoi's, rgb's and ptrdiff's). Today, after a
failed `putchar`, the later attempts still count; the new form cuts at
the first failure. Kim chose one written-bytes `Says` for every row
(section 13, Q1 a); the alternative not taken kept the attempt-based
`Says` for putchar-only programs beside a second predicate.

**The full description and its pieces.** Two predicates replace `Writes`
and `Run`:

- `Seg W h outs tr` is an open segment of a run, after the history `h`
  (the trace before it). `tr` is the events of a sequence of library
  calls. Each output call writes its piece of `outs`, whole or as a prefix
  with an error. `Seg` is a summary of the trace only: what the output
  calls wrote, and that the other calls (`getchar`, `strlen`, `malloc`,
  …) were made and answered. It does not say that a response complied
  with its contract. That depends on the memory at the wait (`strlen`'s
  result on the string there), which the trace does not record, and it
  is proved at each concrete wait by the call rule (section 10.2), from
  the memory predicates of that state. `h` is the history the call rules
  read `getchar`'s count and `free`'s live blocks from. A segment has no
  `.callIn`, `.retOut` or `.exit` (a library call's `.extRet` is part of
  it), so it describes the trace through
  iteration `i` of a loop.
- `Outcome W out` is the full description. Its run is the call in, a
  `Seg` whose pieces concatenate to `out`, the return of 0 and the
  `.exit 0` response. Its other cases are the environment stopping, a
  breach after a prefix of the run, or an idle call after one.

`says_of_outcome` derives `Says` from `Outcome`. Segments compose by
appending, with the second's history the first's extended: from `Seg W h
o₁ t₁` and `Seg W (h ++ t₁) o₂ t₂` follows `Seg W h (o₁ ++ o₂) (t₁ ++
t₂)` (section 10.2).

## 6. argv: `main(argc, argv)` with fixed arguments

`Start.argv rest` gives `Libc.hostedTopArgv fm rest` as the top-level caller,
in `Libc.lean`. Its first response is a `callIn` with
`args = [.mk 32 argc, .mk 64 p]` and these operations:

- exactly `argc + 1` allocations, in order: one per string, `.alloc q_j
  (len_j + 1)`, then `.alloc p (8 * (argc + 1))`;
- writes inside those blocks only: each string's bytes and its null byte,
  then the array's elements;
- no read, and, in a world with `fputs`, no write to `stdout`.

The caller is `Libc.hostedTopArgv fm rest` (with `so` as well in a world
with `fputs`), and the `callIn`'s target is exactly `fm`, `syms "main"`
(section 3.1; C17 5.1.2.2.1p1): an exported `int helper(int, char **)`
with a correct `argv` is refused (tested, beside the no-argument entry
fixture).

In the view after them, the following hold:

- `p % 8 = 0`;
- element `j` of the array at `p` (8 little-endian bytes) is `q_j`, the
  address of string `j`'s own allocation, so equal strings are separate
  objects, as `C.ArgStrs` makes them;
- the last element is 0;
- the strings are `argv0 :: rest`, for any `argv0`, and satisfy
  `C.ProgArgs.OK`: no string has a null byte, and `argc < 2^31`. The
  program name is not fixed (C17 5.1.2.2.1p2).

The return and the `.exit` are as in `hostedTop`, except that in a world
with `fputs` the `.exit`'s operations, like `hostedTopS`'s, include no
write to `stdout` (tested with an exit that writes `so` and reads
nothing). The entry is subject to #645 C2a's check: a string or the array
meeting the chosen `[lo, top)` is a breach, `envBad` at the entry, which
the facts allow. This gives the C
startup properties of the closed semantics' `C.ArgsMem`
(`VerifiedCCSpec/C/Args.lean`), made by the environment's operations in
the open semantics: the `argv` array is 8-aligned, each string has its
own block, and they hold the same bytes. It is not the same memory. The
closed construction's blocks are `.env` and its array stores pointer
fragments, so a load gives the string's provenance directly. Here the
blocks are `.envHeap` and the array holds integer bytes, so a load goes
through `Mem.IntToPtr` and can be ambiguous. The strrev PR proves its own
startup lemmas, and does not reuse the closed semantics'. The strings are
modifiable, as 5.1.2.2.1p2 asks, and strrev reverses them in place. The
tests include duplicate arguments, one modified and the other read.

A load of `argv[i]` reads integer bytes as a pointer. That gives the
exposed string block's provenance (`Mem.Decode.ptrInts`,
`Mem.IntToPtr`). If another announced block ends where a string starts,
the pointer is ambiguous (`.amb`) until a use resolves it. Strrev passes
`argv[1]` straight to `reverse` and on to `strlen`, so the first use can
be the library call. `StrAt` accepts it through the candidate that holds
the string (section 4.1, rule 4). The strrev PR proves that the
program's accesses are defined in both cases.

Strrev's row passes programs.toml's `args` (`["hello", "lean-cc"]`) as
`rest`. The fact is line 0 = `olleh`.

**The argument area and the corollary.** For an executable link (strrev
is one), the corollary's image area covers `[stackLo - 16, top)`
(`Open.footprint`'s stack part for a non-`.lib` profile; a `.lib` link's
is only `[stackLo - 16, stackLo)`). Linux places the
argument strings and the `argv` array on the initial stack, above
`main`'s frame. If they fell inside the footprint, the startup's
announcements there would be `EnvBadOps.allocBad`, the real run's source
behaviour would be `envBad` at the first event, and the corollary would
say nothing about it. A live argument block in the entry's
`[lo, inWitness)` or a nested return's `[lo, outWitness)` would likewise
be a breach. (The real run's application instantiates
`A := Open.footprint …`, since `EnvBadOps.allocBad` tests membership in
`A` itself.)

**Resolution (section 13, Q3).** This is not a real gap. The statements
quantify over the loader's stack `st`, and `X64.Loaded` already allows
`st.top` to be the stack pointer at process entry (`stackAlign`'s
documentation, `VerifiedCCSpec/Target/X64/Machine.lean`; docs/TARGET-SEMANTICS.md).
A real run of an executable instantiates `st.top` as `%rsp` at `_start`,
the address of `argc`, and `stackLo` as the lowest page of the stack
mapping. The psABI puts the `argv` array at `%rsp + 8`, with envp, auxv
and the strings above it, so the whole argument area is at or above
`st.top`:

- it is outside `Open.footprint`, whose stack part for an executable
  is `[stackLo - 16, top)`, so the startup's announcements of the strings
  and the array are not `allocBad`;
- the entry's witness is at most `top` (the machine's call-in requires
  `rsp + 8 ≤ top`), so no argument block meets `[lo, inWitness)`;
- every nested return's witness is at most `top`, so none meets
  `[lo, outWitness)` either (`RetBreach`).

No `Correctness.lean` text and no `VerifiedCCSpec` definition changes.
Strrev's theorem is published without a dependency flag (ledger 171,
answered a). The strrev PR (PR 11) does three things first:

- states the instantiation in docs/TRUST.md §3, as this section does:
  a real run uses `st.top` = `%rsp` at `_start`;
- adds a Lean test that a call-in announcing blocks at or above `top` is
  accepted (not `allocBad` against `Open.footprint`) and meets neither
  witness interval, including a block beginning exactly at `top` with a
  witness ending there, and, for an executable link profile, a refused
  control overlapping the last byte below `top`;
- records one gdb check on the compiled strrev that `argv` equals `%rsp`
  at `_start` plus 8.

Its proof may add an untrusted lemma stating the same instantiation. If
either check fails, the PR stops and reports before publishing.

## 7. Several units (group C)

Section 3.3's `CSpecOf` over `units` covers group C: the bcon-* drivers
(a Conte library unit and our driver), wjcrypt-aes (WjCryptLib's AES and
our driver) and zlib-adler32. The programs.toml row's `srcs` and
`repo_srcs` give the units in link order. Every driver prints with
`putchar`. Beyond it, the units call `memset`, `memcpy` or `strlen`
(section 4.8), or no library function (arcfour, base64, wjcrypt-aes,
zlib-adler32).

The calls between units are internal calls in the linked program
(`C.Linked.funDefs` over all units). Two extensions of the call tools
are needed, beyond naming each callee's unit and bindings
(`VerifiedCCLogic/FunSpec.lean`'s `bindingsOf`). They are a PR of their
own (section 12, PR 7), before listsort and group C:

- **Pointer arguments and results.** P2 brings both: `CallN.ArgVals`
  over `List Val`, a call with pointer arguments and a pointer result
  (`find(p, end, v)`, `CalleeSpecP.exec`), and P3 brings `&` of a local
  (`ptrVal_addrOf`), as in `md5_update(&c, abc, 3)`. What remains:
  listsort's `merge(a, b)` changes the heap it is passed, so the rules
  gain specifications that describe the heap a call changes and relate
  the returned pointer to it, with the memory predicates of P1–P3, and
  pointer-valued truth tests (section 1.1). (The call-in bridge's pointer returns, section 8.4, are a
  separate extension.)
- **Eventful function specifications.** `FunSpec.Holds` ends in a silent
  `Exec` in every environment. A library function that calls `memset`,
  or listsort's `free_list`, emits events, and its result depends on the
  contract. So the call tools gain a specification for a world's
  environment, proved with `Reach`, whose postcondition includes the
  events the body emits, as a `Seg`.

The proof splits along the units. Each library function gets a
specification whose postcondition is a Lean function, such as MD5's
compression and padding (section 10). The driver's proof composes them.

What is shared between rows is the algorithm models and their lemmas
(`TrackerTheorems/Math/Hash`). Conte's MD5 and SHA-256 (group C) and
WjCryptLib's and amosnier's (group D) are different implementations, with
different bodies, state and bindings. So each needs its own
implementation proof against the shared model. SHA-512 appears only in
group D.

## 8. Library calls (group D)

The statement for group D is: "calling F on this input leaves this
output in memory".

### 8.1 The caller

`Start.call sym c` gives `Libc.callTop (syms sym) c` as the top-level
caller, in `Libc.lean`. Here `c : CallIn` lists:

- the buffers, each with:
  - its size and alignment;
  - its initial bytes, as `Option (BitVec 8)` per byte, with `none` for a
    byte left uninitialised, such as the output's;
- the arguments in order, each a buffer index with an offset, or a scalar
  of a given width;
- the output extents, `outs`: each a buffer index, an offset and a
  length, the bytes the featured fact is about (section 3.6).

`WorldFits` checks `c` against the entry's definition, through the same
incoming parameter list `CallInShape` uses (`body.params`, each
parameter's `incoming.ty`), not the declared function type or the
parameters' local types: `int f(x) char x; { return x; }` receives a
promoted `int` (C17 6.5.2.2p6), so a 32-bit scalar fits it (a positive
fixture). The rules: the arguments match the parameters in number; an
object or `void` pointer parameter takes a buffer reference and an
integer parameter a scalar (C17 6.5.2.2p2, p7), checked before the ABI
shape `CallInShape` demands, since a 64-bit scalar and a buffer address
have the same shape; each scalar decodes at its
parameter's type (`OfAbiList`), each buffer index, offset and output
extent is inside its buffer, the sizes are positive, each alignment is
a power of two (C17 6.2.8p4), and a function-pointer parameter is
refused in this format (C17 6.3.2.3). Sketch: PR 2 fixes the exact
checks and their fixtures. `Realizable` (section 3.3) then shows that the call is in fact
made and returns.

`callTop fa c`'s first response is a `callIn` at exactly `fa`. Its
operations are:

- exactly one allocation per buffer, in order (`.alloc a_i n_i`), each
  `a_i` a multiple of its buffer's alignment;
- writes of each buffer's initial bytes, inside its block;
- no read.

The arguments are `c`'s, with the addresses `a_i + off` (`AbiVal.mk 64`).
After the `retOut` no further response is allowed. A behaviour may end
there, with the environment stopped, or it may be `envBad` at a later
forbidden response (section 8.2).

The contract recognises F by address, `syms sym`, which section 3.2 ties
to F's block in the C theorem, and to `Open.addrNat L sym` in the
corollary. `WorldFits` proves that `sym` is an exported, non-variadic
function with one definition. So the call goes to F, though the unit
exports several functions (`Md5Initialise`, `Md5Update`, `Md5Finalise`,
`Md5Calculate`).

The buffers are the environment's heap objects, outside the image area,
so the call needs no caller-owned stack (#645). Each tracker row's fact
needs one call (section 11): wjcrypt-rc4's uses `Rc4XorWithKey`, which
combines `Rc4Initialise` and `Rc4Xor`.

### 8.2 The final-memory predicate

```lean
/-- After the call of `c`, its result and the snapshot at its return
have `Q` (`Q` sees the buffers' addresses, in buffer order). -/
def Leaves (W : World) (c : CallIn) (Q : List Nat → Option AbiVal → Snapshot → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ ReturnedWith c Q tr
  | .envBad tr => (∃ t, ReturnedWith c Q t ∧ t <+: tr) ∨ ¬ ∃ t, Returned c t ∧ t <+: tr
  | .diverge tr => Pending W tr
  | _ => False

/-- `tr` is the call of `c` (its `callIn` allocates `c`'s buffers in
order, at `bases`) up to its return `retOut r sn`. -/
def Returned (c : CallIn) (tr : List Event) : Prop
/-- `Returned c tr`, and `Q bases r sn` at that return. -/
def ReturnedWith (c : CallIn) (Q : …) (tr : List Event) : Prop
```

`Q` may be built only from two forms:

- `BufIs i off bytes`: bytes `off`, … of buffer `i` are `bytes`, under
  section 3.6's rules (inside buffer `i`, non-empty, and in one-to-one
  correspondence with `c.outs`);
- `RetIs v`: the result is `v`, where `v` may be a buffer's address plus
  an offset.

For example, `Md5Calculate(Buffer, BufferSize, Digest)` has two buffers,
the input `abc` and the 16-byte digest. Its `outs` is `[(1, 0, 16)]`, so
its fact is `BufIs 1 0 digest`. Sketch: PR 2 fixes the exact checks.

**A later breach keeps the return's guarantee.** An `envBad` behaviour
whose trace passes the return has `Q` of that return. A second call in by
the caller does not discard it. A breach before the return says nothing.
The negative-row and predicate tests include a correct return followed
by a forbidden second call in, which keeps `Q`, and the same with one
wrong digest byte at the completed `retOut`, which must fail though the
next event breaches.

**From the source's memory to the snapshot.** In the source, a return's
snapshot satisfies `Mem.SnapOK`, three cases: a byte of a live shared
object with an integer value is `some` of that value; a byte of a live
shared object with no integer value (indeterminate, or a fragment of a
pointer whose address is not revealed) is `some v` for an
unconstrained `v`, never `none`; an address outside live shared storage
is unconstrained. So with a missing digest store, `SnapOK` admits both
`some 0x90` (the expected byte) and `some 0x91`, and excludes `none`;
the fixture admits both `some` choices, rejects `none`, and uses the
wrong choice as the counterexample to `BufIs` (C17 7.22.3.4p2 distinguishes indeterminate allocated storage from
absent storage). A `BufIs` fact names bytes of a live shared buffer, and the
proof shows each has an integer value. So the fact about the memory at
the return carries to the snapshot.

### 8.3 What the corollary says about memory

`Abi.AbiMatch` equates a `retOut`'s snapshot with the machine's data
memory at the return (`mem = X64.byte d.dmem`), and the `callIn`'s
operations with the machine event's. So for a machine behaviour matched
through the return, the source behaviour gives `Q` of the machine's own
memory, at the buffers its caller allocated, at the moment F returns.
Nothing is claimed about bytes outside the buffers, nor after the
return. A machine behaviour that faults or breaks the contract before the
return is matched by a prefix, and says nothing about the output.

### 8.4 The proof, through `CImplements`

This section is a sketch of the proof's conditions: the exact premises
of the generic lemma and of its invariant are settled by the
library-call PR (section 12, PR 10), under its own review. What it states
must still be true and non-vacuous.

The proof of a group-D statement goes through #884, extended.

**Extending the bridge.** `cImplements_of_exec` covers an integer return
reached silently. Group D needs more:

- a `void` return (`Md5Calculate`, `calc_sha_256`);
- a pointer return (branchless-utf8's wrapper);
- a body with events: a call of `memcpy` or `memset` before the return.

The extension proves `CImplementsFrom` from a `Reach` derivation of the
body. It is in the library-call PR.

**The specification.** It is `CImplementsFrom` with an invariant `Inv`.
The baseline `CImplements` over arbitrary `EnvClosed` memories does not
fix a library's private static data. The decoder's tables `lengths`,
`masks`, `mins`, `shiftc` and `shifte` are examples. Nor does it fix
the link's other functions: an arbitrary waiting memory may lack the
function block of the static `utf8_decode` that the exported wrapper
calls. So `Inv` is:

- `EnvClosed`, which the bridge needs;
- no stored pointer, in any block that is or can become shared, names a
  block number at or above `m.next`: otherwise a whole pointer to a
  future block `k` in shared storage passes `MInv`, `ConsBelow` and
  `EnvClosed` (block `k` is not alive), and once the body allocates `k`
  as a local, `Mem.Reachable` follows it and the next `memcpy`'s
  `ExposeClosure` must share that local too, beyond the reserved
  context. Preservation across allocation is proved (a fresh block
  takes `m.next`, which no stored pointer names), and an
  arbitrary-entry fixture puts such a pointer in shared storage. It
  does not give the frame proof's premises: a shared block holding a
  whole pointer to a dead, unshared block below `m.next` passes it and
  `EnvClosed` (`Mem.Reachable` needs a live target), but fails
  `WordsShared`, and a dead exposed unshared block fails
  `ExposedShared`;
- `MemOK`'s `ExposedShared` and `WordsShared` themselves
  (`TrackerTheorems/Logic/MemOK.lean`), preserved through the body and
  its yields, so that `CallSlot.of_memOK` applies;
- the link's function blocks and bindings that the body's calls reach,
  present as `C.InitMem` makes them;
- every private static object the body reads, an inventory per body
  (for the decoder `lengths`, `masks`, `mins`, `shiftc` and `shifte`;
  the private round-constant arrays of the WjCryptLib SHA-256/512 and
  amosnier SHA-256 bodies), as live blocks at their static symbols, with their declared extent and
  alignment (`InitBlock.objUnit`), and their initial values; an
  arbitrary waiting memory could otherwise give `masks` the right
  contents and too small a block for `masks[3]`, which `E2 82 AC`
  selects, or `lengths[28]` the value 1, so that the decoder returns
  `buf + 1` (C17 6.2.4p3, 6.5.6p8). These are preserved through yields;
- for each library function the body calls, its record of calls
  (`m.extCalls f`) absent or with the home of its contract and calls that
  each match the contract's type, which is what `ExtDefAgrees` checks.
  A successful call adds itself to the record, so the invariant is the
  disjunction, preserved through the body, as `Logic/PutcharCall.lean`
  does for `putchar` (`ExtInv`).

The placement capacity of section 3.5's headroom alternative is not part
of `Inv`, and is a labelled sketch here, settled by that alternative's
PR. `StartupEstablishes` has no headroom, so `Inv` cannot carry it; nor
can `spec.pre`, whose `SharedView` does not see private blocks or
placement constraints; nor can a conjunct of `Inv`, since
`CImplementsFrom` and `KeepsInv` take one `Mem → Prop` with no invocation
or phase, and a capacity that holds at entry fails at the `memcpy` yield
once the `Md5Context` has taken the last interval. So under that
alternative the bridge needs an entry predicate apart from its handoff
invariant, which the body's proof uses from its entry. `CImplementsFrom`
is in `VerifiedCCSpec/C/CallSpec.lean`, so that is a TRUSTED extension of
the bridge, part of the alternative's cost (Q5).

`Inv` must hold of every outcome of the entry's operations, so:

- its private-table part mentions no part of memory that the caller's
  allocations and writes change, except through bounds preserved as
  `next` grows; its global parts (positive-size exposed blocks below)
  are preserved separately, a fresh `.alloc` keeping them because
  `EnvOps.alloc` refuses size 0;
- every recorded placement constraint mentions only block numbers below
  `m.next` (`ConsBelow m m.next`, as `Logic/Stack.lean` has it; the
  blocks need not exist, only the numeric bound matters). An arbitrary
  `MInv` memory may constrain a future block number, say the body's
  first local, to base 0; the entry would succeed and `AllocLocals` then
  fail, `Step.blockUB` reaching `.wrong` inside the invocation. The
  bound is preserved over entries, body steps and yields;
- every live exposed object block has positive size. `MInv` permits
  zero-size ones, and two of them at the base of a new buffer would be
  candidates (`Cand`) that `IntToPtr.two` could pick, leaving out the
  buffer itself. Startup and the admitted operations create none
  (`EnvOps.alloc` refuses size 0); the body preserves it;
- it includes the ambiguity bookkeeping a fresh decoding needs: `ambNext`
  fresh: for every index `i ≥ ambNext`, `ambChoice i = none` and `ambRep
  i = i` (`ambRep` is total, the identity at startup), with existing
  representatives below `ambNext`. `MInv` does not
  constrain these, and with a stale choice at `ambNext` a decoding of a
  descriptor buffer's address next to another could resolve to the lower,
  one-past block at once. Startup establishes freshness; the body
  preserves it;
- it is preserved by `callTop`'s operations, proved once (`inv_callTop`);
- it is established at startup: by `StartupEstablishes` for `openInit`'s
  states, and by a separate pinned-start lemma for `ImageStart`'s, whose
  constraint lists `Main.pin` makes non-empty (`InitMem.constraints` is
  `[]`, so `StartupEstablishes` does not apply to them directly);
- it carries `Clocked` (every dead block's `died` strictly below the
  memory clock, `d < m.clock`), from startup through the entry and yields, since the existing
  frame proof needs it (`MemOK`, `CallSlot.of_memOK`) and `MInv` with
  `ConsBelow` does not give it;
- it is re-established at the return, since the functions do not write
  those (`const`) objects;
- it holds at every yield inside the invocation, as `CImplementsFrom`'s
  `KeepsInv` requires: the call out to `memcpy` in `Md5Calculate` is one,
  though its contract admits no callback. The body's derivation proves it
  at each yield, the `extCalls` component included.

`CallSpec.pre` sees the waiting memory before the entry's operations,
together with those operations (`CallEntry.ops`). So the precondition
states the input through the operations: the allocations at `bases`, and
the writes of each buffer's initial bytes. It also binds the arguments:
`CallEntry.args` equals the descriptor instantiated at those bases, each
buffer argument `bases[i] + off` and each scalar its value at its width.
`CImplementsFrom` quantifies over every caller, a callback through
`Contract.any` included, and one with the right operations could
otherwise pass the output buffer in the input's place. `.alloc a n`
carries no alignment, so `spec.pre` reuses the descriptor part of
`callTop`'s entry check, a named predicate over the allocations, writes,
alignments and arguments (`CallEntry` has no target address, and a
callback may have a non-empty history; the first-entry history and the
target stay in `callTop`, and `SymAddr` supplies the target in the
bridge), each base a multiple of its buffer's alignment included (C17 6.3.2.3p7,
6.5.3.2p4). The tests include correct operations with swapped pointer
arguments, with an altered scalar, and with an odd base for an aligned
buffer. The proof gets the memory
predicate after them by replaying `EnvOps`, for every outcome of the
operations.

**The generic lemma** (`TrackerTheorems/Logic/CallTop.lean`,
`cspec_of_cImplements`). Its premises are:

- `CImplementsFrom` for `sym` and `spec`, with `Inv` as above;
- `CallsOK` of every execution of the invocation, from every admitted
  entry, nested calls included: the open semantics does not check it, so
  `CImplementsFrom` does not give it;
- **every wait inside the invocation is a pending call of `W.libc`.**
  `CallInTotal.total` excludes divergence only when the environment
  makes progress (`Progress`). A wait it does not cover, such as a pending
  `asm` operation, could idle without a trace `Leaves` admits. The
  premise comes from the body's `Reach` derivation, whose waits are its
  library calls;
- **the specification fits the world:**
  - every entry `callTop` admits satisfies `spec.pre`;
  - `spec.post` at the matching return implies `Q` on the buffers, the
    result and the snapshot, at the bases the entry allocated;
  - `spec.ends` and `spec.trap` are `False`;

  so a specification with `post := True`, or `pre := False`, cannot give
  the conclusion;
- `SymAddr` at the call, from a lemma combining `WorldFits`, the
  startup's function-block facts, `SymsAt`, and their preservation
  through the descriptor's allocations and writes over every
  `EnvOps E.imageArea` outcome (`SymsAt` alone does not imply it);
- `CallAdmits` at every admitted entry. It does not show that decoding
  succeeds, only that a successful decoding binds the parameters, which
  excludes `Step.callInUB`. That the descriptor's arguments decode is
  shown separately. `WorldFits`' check covers the scalars. The pointer
  arguments decode by `OfAbi.ptr`, through `IntToPtr` in the memory after
  the entry's operations, and each decoding advances `ambNext` before the
  next, so the same descriptor decodes to an ordinary pointer under one
  placement and to an ambiguous one under another (adjacent buffers). So
  the full `OfAbiList` decoding is derived in sequence from each admitted
  `EnvOps` outcome, adjacent buffers included;
- **no placement failure anywhere in the call.** `CallInTotal.safe`
  excuses `EnvPlaceStep` at every step inside the invocation, and
  `CSpecOf` needs `Safe` without that excuse. So the lemma needs a proof
  that no admitted response inside the call takes the fallback. For the
  entry, `callTop` reads nothing. For a nested `memcpy` or `memset`
  response, the waiting lemma shows that its reads' bytes are integers
  of live shared blocks, so their exposure needs no placement;
- `StartupOK` of every startup memory, so no initial state is `.wrong`;
- **entries enter or breach:** every entry `callTop` admits is either a
  `callIn` step of the source (its arguments have the entry's
  `CallInShape`, from `WorldFits`), or `envBad`, as `EnvViolation`'s
  `.callIn` case in `VerifiedCCSpec/C/Step.lean` decides (a buffer
  allocated in `E.imageArea` is one such entry; the contract cannot see
  the image area). `Leaves` allows both (a
  breach before the return). The `argv` caller's entries are classified
  the same way;
- **a witness entry:** one valid startup, with an empty image area, and
  one entry `callTop` admits there whose buffers are placed jointly and
  disjoint from its `[lo, top)`. A descriptor no memory can place (a
  buffer of `Mem.addrBound` bytes) has none, so the lemma cannot apply;
- **a returning execution:** from the witness entry, one execution of
  the invocation that returns. `CallInTotal` does not give one: its
  `total` excludes only progressing divergence, and its `ret` constrains
  a return only if one occurs. A nested wait with no compliant response
  (a `malloc` with no room outside `A`) could leave no return. The
  premise is built from the body's `Reach` derivation, answering each
  nested wait with a response its contract admits for every call
  satisfying `pre` (`memcpy`'s in-order copy, `memset`'s writes). Those
  contracts allocate nothing, and the group D bodies call no allocator.
  A nested library return can still breach by #645 C2a's `RetBreach`,
  when a live announcement meets `[lo, sp)`, and `CallStep.external`
  leaves `sp` unconstrained, so `sp` may lie above `top`, over a buffer.
  So the witness execution chooses, at each nested call, an `sp` with no
  live announcement in `[lo, sp)`, and proves the return check for it.
  The universal part keeps the possible breach. The witness execution
  also has no failed output call, as `Realizable` requires: the group D
  bodies call no output function, which the call rules prove;

From them it gives `Safe`, `CallsOK`, `Realizable` (the witness entry,
then the returning execution), and, for every behaviour from the startup
under `callTop (syms sym) c`, the fact `Leaves W c Q`. The steps are the
startup wait, the one `callIn`, `CallInTotal` of the invocation, and the
final wait.

The corollary is then section 3.3's, through `compile_safe`. It does not
need `CImplements.toImage` (docs/design/IMAGE-CHECK.md), which would give
a per-call guarantee for any caller. That is more than a sample theorem
states.

### 8.5 branchless-utf8: the decoder is `static`

Note (2026-12-21): the row now compiles the library workload's driver
`bench/libs/branchless-utf8.c` (docs/BENCHMARKS.md, *Libraries*) in place
of the unit below, which was removed. Its exported `main` reaches the
decoder, so the compiled program does contain decoder code; but the
decoder is still `static`, so no external caller can call it directly,
and a statement about one call of it still needs the wrapper below,
which would now go in that driver (with the call descriptor below).

`utf8_decode` is `static`, and the tracker's unit
(`scripts/tracker/packages/branchless-utf8/unit.c`) includes `utf8.h`
and nothing else. So no function is exported, and no caller, the
corollary's included, can reach the decoder. A statement inside the unit
is possible as a function specification of the static function. It has
no machine-code corollary, because there is no entry to call.

The proposal is a wrapper in the unit: `unit.c` gains one exported
function of ours that calls the decoder and returns its result.

```c
void *vcc_utf8_decode(void *buf, uint32_t *c, int *e) { return utf8_decode(buf, c, e); }
```

The library's code is unchanged, and the tracker then compiles a reachable
decoder. An unused static function need not be emitted, so today the
row may compile no decoder code. Kim approved the wrapper (section 13,
Q4). It amends the packaging rule for that row ("nothing else"), and the
row's page records it.

The decoder reads four bytes whatever the sequence's length, as
`utf8.h` documents: its input needs three bytes of zero padding after
the last sequence. So the call descriptor is the following:

- buffer 0, `E2 82 AC 00 00 00` (six initialised bytes), alignment 1;
- buffer 1, four bytes for `*c`, uninitialised, alignment 4;
- buffer 2, four bytes for `*e`, uninitialised, alignment 4.

The arguments are buffers 0, 1 and 2 at offset 0, and `outs` is
`[(1, 0, 4), (2, 0, 4)]`. The fact is
`BufIs 1 0 (le32 0x20AC) ∧ BufIs 2 0 (le32 0) ∧ RetIs (buffer 0 + 3)`.

## 9. `Exits n`

```lean
/-- The program's status is `n`, as far as it got: the environment
stopped at the top level (before the call in, or after `main` returned
`n`), or the trace ends with `.exit n`; or the environment broke its
contract, or idles in an external call. -/
def Exits (W : World) (n : BitVec 32) : Beh Event → Prop
  | .term tr => tr = [] ∨ (∃ p sn, tr = p ++ [.retOut (some (.mk 32 n)) sn]) ∨
      ∃ p ops, tr = p ++ [.exit n ops]
  | .envBad _ => True
  | .diverge tr => Pending W tr
  | _ => False
```

It takes the world, `Exits W n`, for `Pending` (section 5). It lives in
`TrackerTheorems/Common.lean`, beside `Says`. A fact may be `fun b =>
Says W P b ∧ Exits W 0 b`; `Exits` alone is not an accepted fact form. The statements are monotone in `P`
(`CSpecOf.mono`), and the corollary pairs one source behaviour with both
conjuncts. The status is the 32 bits passed to `exit`, as `hostedTop`
records them. C17 leaves the form of the status the host gets
implementation-defined (7.22.4.4p5). On Linux the host observes the low
8 bits (`hostedTop`'s documentation). The tests refuse `Exits W 0` for
a completed `retOut` of 256 and for `.exit 256`, and accept both zero
cases, so a comparison of the low byte only is caught. Unlike `Leaves`
(section 8.2), `Exits` holds of every `.envBad` behaviour, including one
whose trace has a completed `retOut` of 256 before the breach: a later
breach discards the observed status.

## 10. Kim's principle: spec, then math

Every theorem is proved in two halves:

1. **Functional correctness.** The C program computes a Lean
   specification function. The proof is by invariants over general loop
   indices, never by running the program step by step in the semantics.
2. **The featured fact,** about the specification only, by the cheapest
   math.

Fib is the template (section 2).

### 10.1 What a program's files hold

- `Spec.lean`: the statements, as today.
- `Model.lean`: the specification function, such as `sieveOut N : String`
  or `collatzOut L : String`. It imports no C semantics.
- `Math.lean`: the featured fact about the model. An example is
  `fact : Text.Piece '\n' 0 "9592 primes up to 100000" (sieveOut 100000).toList`.
  It imports only `Model.lean`, `TrackerTheorems/Text.lean` and
  `TrackerTheorems/Math/*`.
- The proof modules:
  - `c_run : CSpecOf … (Outcome W (sieveOut 100000))` by invariants, from
    a derivation that also starts from `ImageStart`'s pinned memories
    (section 3.3);
  - `machine_run`, from the same derivation and `compile_safe`;
  - `c_spec` and `machine_spec`, from these and `fact`.

`Common.Piece` and `Common.Bytes` move to `TrackerTheorems/Text.lean`,
which imports nothing of the semantics. `Common` re-exports them, so
`Math.lean` can state its fact. The same holds for a world's input bytes:
`Model.lean` for wc takes the bytes as a list, not the `World`.

The row's `math` and `fact` fields name the module and the theorem.
`theorem-proofs.py` checks the following:

- **The math module's import closure** has no module of `VerifiedCCSpec`,
  `VerifiedCC`, `Main`, `VerifiedCCLogic`, `TrackerTheorems/Logic` or
  the frontend's C interpreter, `LeanCFrontend.Interp`. A fixture whose
  `Model.lean` imports `LeanCFrontend.Interp.Run` directly is refused.
- **The fact is declared in the math module.** The elaborated `fact`
  constant's declaring module is the row's `math` module, as the checker
  already checks the declaring module of `program`. A fixture moves the
  correctly named `fact` into the proof module, refused.
- **The proofs use the fact.** `c_spec` and `machine_spec` are defined,
  as written, as `c_run.mono (says_of_outcome _ fact)` and
  `machine_run.mono (says_of_outcome _ fact)`, or the conjunction's or
  `Leaves`' counterpart. So the fact the page shows comes from the math
  module.

The checks verify the displayed theorem's declaring module, its
permitted import closure, and its use in both proofs; they keep the
math half from running the semantics. They do not stop `fact` from
restating a lemma already proved in `Model.lean`, which the pure
closure permits. That the C half proves the model
by invariants, not by unrolling, is reviewed, not checked. Evaluating the
model (the Lean function) by `decide` is allowed, and is the intended
cheap route where the instance is small. `native_decide` is excluded by
the standard-axioms check.

**Sources.** A model defined from a standard (MD5 from RFC 1321, SHA-1
and SHA-2 from FIPS 180-4, MD2 from RFC 1319, AES from FIPS 197, Base64
from RFC 4648, Adler-32 from RFC 1950) is a design use of that work.
PLAN.md asks for each such work to be recorded in docs/SOURCES.md, with
its edition, the sections used and the purpose, reviewed like code. So
the model PR records them before defining the Lean functions. RC4 has no
standard. Its model follows the algorithm as the test vectors' sources
describe it, and that PR records the source it uses.

### 10.2 The reusable pieces

**Per libc function**, beside the contract, each in the PR that adds its
proof tools (PR 4 for stdio, its contracts being PR 3's; PR 6 for `getchar`;
PR 8 for the memory functions). Sketch: those PRs fix the exact lemma statements; the
pieces and the obligations they carry are:

- **The model.** `Fmt.render` (section 4.3), with lemmas tying it to
  Lean's `toString` (decimal conversions, width padding, `%s` from
  `StrAt`).
- **A waiting lemma** (`Logic/<F>.lean`, as `Logic/Putchar.lean` is): the
  environment's steps at a pending call under the contract. Its
  obligations are a read-specific placement premise proved at the row
  (`EnvClosed` at the yield is not enough: a byte a contract lets the
  environment read can be an integer-valued fragment of a revealed
  pointer, whose exposure can make a later `ExposeClosure` fail; the
  bytes covered include `stdout`'s 8 bytes at `so` in a world with
  `fputs`, which even `putcharS` may read; for `memcpy`, `CallsOK`
  requires integer source bytes, so that branch alone discharges it), and
  the absence of a linked `_Noreturn` declaration of F as a per-symbol
  premise, as `Logic/Putchar.lean`'s `hnr` is, discharged for each
  linked row (`Step.extRetNoreturnUB` in Step.lean, C17 6.7.4p8).
- **A call rule** (`Logic/<F>Call.lean`, as `PutcharCall.lean` is): from
  a state about to call F with the precondition stated in P1–P3's memory
  predicates, a `Reach` step to the continuation, carrying the
  contract's precondition at this call (the obligation replacing
  `PreTrue`, section 3.1), the call's part of `CallsOK` (section 4.10),
  the effect on memory, the result, and the call's events as a one-call
  `Seg` (section 5): for an output call, its piece written whole, or a
  prefix with an error.
- **Output composition.** `Seg`s compose by appending, and
  `says_of_outcome` derives `Says` from `Outcome` (section 5).

**Loops.** `exec_loop` cuts a silent loop with an invariant and a
variant. Sample programs loop over calls with events: times, collatz and
fizzbuzz print inside their loops, and roman and rgb (group A) do too.
The infrastructure adds the following:

- **`Reach.loop`.** A loop rule at the `Reach` level whose invariant is
  over the iteration index `i`, the memory and the trace so far. The
  usual invariant is that the trace since loop entry is a segment of the
  model's output for the first `i` iterations: `Seg W h (outs i) t`,
  with `h` the trace up to loop entry and `h ++ t` the whole history. A
  program that prints before its loop (zlib-adler32's first checksum) has
  that output in `h`, composed once with the loop's segment by section
  5's rule. The
  call in comes before it, and the return and `.exit` are added only when
  the proof reaches `Outcome`. So the C half proves that the output is the
  model's for every `i`, and never unrolls. Group-A programs may use it
  or their own `Reach` induction, as fib and hanoi do.
- **Locals in a loop body.** collatz's `for` body declares `int k`, which
  `exec_loop` does not cover yet ("a loop whose body declares locals").
  The rule binds and frees the body's locals per iteration.
- **Array invariants.** Statements of the form "bytes `[0, i)` of block
  `b` are `f 0, …, f (i-1)`", with read and write rules, come from P3 and
  are used as loop invariants (sieve's `composite`, the hash state
  arrays).

### 10.3 Examples

- **sieve.** The invariant is stated at the entry to the outer loop's
  iteration `i` (with `2 ≤ i ≤ N + 1`):
  - for every `k` with `2 ≤ k ≤ N`, the byte `composite[k]` is exactly
    1 if `k` has a prime factor `p < i` with `p < k`, and exactly 0
    otherwise. So the test `if (composite[i])` reads the predicate;
  - `count = π(i - 1)`;
  - `composite[0]` and `composite[1]` are never written.

  At the end, the program prints `sieveOut N = s!"{π N} primes up to
  {N}\n"`.
  - Math: `π 100000 = 9592`. π is defined in
    `TrackerTheorems/Math/Prime.lean`; there is no Mathlib in this
    project.
  - The value comes from a sieve over a `Nat` bitmask, proved equal to π
    and evaluated by `decide`. The kernel's GMP acceleration of `Nat`
    arithmetic and bitwise operations keeps it cheap. Its run time is
    measured in the sieve PR, and the trial-division definition is the
    fallback.
- **collatz.** The tracker's `scripts/tracker/classics/collatz.c` is not
  shared with bench/micro. `bench/micro/collatz.c` is a separate file: the
  micro suite's, `putchar` only, with a limit of 1000000, printing only
  the longest start and its steps. The tracker's program is not a
  `bench/run.py` workload either, and its `LIMIT` is an unconditional
  `#define`. Per Kim's answer (section 13, Q4), the collatz PR changes
  that `#define` in place to 100, keeping neither the old limit, an
  `#ifndef`, nor a second row. The `collatz` row's output changes, and
  its run is compared with gcc's like every row's. The same PR updates
  `tests/tracker_test.py`'s independent `collatz_ref` (its range and the
  footer, `longest below 100: 97 (118 steps)`) and the comment above
  `steps`, whose largest value (from 77671) is outside the new range. If
  100 proves too small or too costly for the proof, the PR picks another
  limit (1000, say) and restates the facts below for it.

  No benchmark changes.

  The model is `steps n` (with fuel) and the records list. For every
  start `n` with `1 ≤ n < 100`, the model gives three facts:
  - termination;
  - a trajectory below 2^64 (its largest value is 9232, from 27);
  - a step count of at most 118, so `int k++` cannot overflow (C17
    6.5p5).

  The C half's invariant is over general `n`, using those bounds and the
  fuel bound for the loop's variant.

  Math: line 7 is `    27  111`, and the last line is `longest below
  100: 97 (118 steps)`. Both are by `decide` on the 99 starts.
- **wc.** The model is a fold over the input bytes, and the math
  evaluates it on the 90 bytes.
- **group C and D hashes.** The model is the algorithm's Lean definition,
  from the recorded sources (section 10.1). The C half proves each
  compression function equal to the model's, per block.
  - Where the C code loops over rounds, the proof is by invariants over
    the round index.
  - Where it is unrolled (WjCryptLib's MD5 `STEP` sequence), the proof
    composes the straight-line rounds against the model's rounds.
  - Math: the test vector, by `decide` on the model.
  - The Conte hashes shift a promoted byte left by 24 (`0x80 << 24` in
    MD5's and SHA's padding), which C17 leaves undefined for a signed
    `int` (6.5.7p4). The repository's C17 profile defines it with GCC's
    two's-complement result (docs/C-SEMANTICS.md), and the proofs use
    that rule: they are derivations under the repository's semantics, not
    under ISO C17 alone.

  Zlib-adler32's 136k calls over a 100000-byte buffer are a general
  invariant. Only the printed checksums are evaluated, by the model.

## 11. Per-program needs

The group A programs are roman, cells, arena, lcg, ptrdiff, rgb, words and
records. They need the prerequisite layer (section 1), and, for their
output loops, `Reach.loop` or their own `Reach` induction. Arena also
needs section 3.5's answer: it converts its static `arena_words` to
`uintptr_t`, an exposure inside the unit. Several make internal pointer
calls: roman's `roman(n, buf)`, arena's `alloc` returning a pointer,
ptrdiff's `find`, cells' `sum_chain`, words' and records' `bytes_of` and
`checksum`. Where P1–P3 do not supply those call rules, they come from
section 7's (PR 7). They are otherwise not this note's subject.

"No extra libc" below means no contract beyond the driver's `putchar`.
Each `Says` fact in this table is one `Piece` of the whole text with
`'\n'` as separator, a whole line. The checker accepts any literal
separator (hanoi's published fact uses a space).

Every row that passes private storage to the library (hello's and
fizzbuzz's string literals, collatz's local format arrays, times' `row`)
exposes, so its caller is selected by section 3.5's rule; fizzbuzz's
composes with the `stdout` restriction.

| Program | Fact | Needs (sections) |
|---|---|---|
| hello | line 0 = `hello, world` | printf (4.3), written text (5) |
| sieve | line 0 = `9592 primes up to 100000` | printf `%d`, array invariants (10.2), π (10.3) |
| times | line 6 = ` 7:   7  14  21  28  35  42  49` | printf with widths, exposure (3.5), `Reach.loop` |
| fizzbuzz | line 14 = `FizzBuzz` | fputs with `stdout` (4.2, 4.5), `Reach.loop` |
| wc | line 0 = `4 17 90` (17 words) | getchar with the world's stdin (4.6), printf `%ld` |
| collatz | line 7 = `    27  111` | printf, locals in a loop body, `LIMIT` set to 100 (10.3) |
| strrev | line 0 = `olleh` | argv (6), strlen, puts, ordered pointer comparison `s < e` (12, PR 11); `st.top` at the entry `%rsp`, with its test and gdb check (6) |
| listsort | line 10 = `20000 81771241 y`, and `Exits 0` | malloc and free (4.7), pointer arguments (7), `Exits` (9) |
| bcon-md5 | line 1 = `900150983cd24fb0d6963f7d28e17f72` | several units (7), memset (padding path, not taken on these inputs) |
| bcon-sha1 | line 1 = `a9993e364706816aba3e25717850c26c9cd0d89d` | several units, memset (padding path, not taken on these inputs) |
| bcon-sha256 | line 1 = `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad` | several units, memset (padding path, not taken on these inputs) |
| bcon-md2 | line 1 = `da853b0d3f88d99b30283a69e6ded6bb` | several units, memcpy |
| bcon-arcfour | line 0 = `bbf316e8d940af0ad3` | several units, no extra libc |
| bcon-base64 | line 5 = `Zm9vYmFy` | several units, no extra libc |
| bcon-rot13 | line 0 = `nopqrstuvwxyzabcdefghijklmNOPQRSTUVWXYZABCDEFGHIJKLM 0!~` | several units, strlen |
| wjcrypt-aes | line 0 = `69c4e0d86a7b0430d8cdb78070b4c55a` | several units, no extra libc |
| zlib-adler32 | line 0 = `11e60398` | several units, no extra libc |
| wjcrypt-rc4 | `Rc4XorWithKey("Key", 3, 0, "Plaintext", out, 9)`: `out` = `bbf316e8d940af0ad3` | library call (8), no libc |
| wjcrypt-md5 | `Md5Calculate("abc", 3, d)`: `d` = `900150983cd24fb0d6963f7d28e17f72` | library call (8), memcpy, memset |
| wjcrypt-sha256 | `Sha256Calculate("abc", 3, d)`: `d` = SHA-256("abc") | library call, memcpy |
| wjcrypt-sha512 | `Sha512Calculate("abc", 3, d)`: `d` = SHA-512("abc") | library call, memcpy |
| amosnier-sha256 | `calc_sha_256(d, "abc", 3)`: `d` = SHA-256("abc") | library call, memcpy, memset |
| branchless-utf8 | section 8.5's descriptor: `*c = 0x20AC`, `*e = 0`, result `buf + 3` | library call (8), the wrapper (8.5) |

The library calls' libc needs are from the candidate list, and each PR
confirms them against the unit's AST.

The candidate list is as of 20 December 2026. Rows that compile later
are follow-ups, assigned when they do. Two already are. **heapsort**
(`scripts/tracker/classics/heapsort.c`, in `tests/tracker_test.py`'s
`LEAN_OK` since #771) is a runnable `putchar` row whose `sift` copies
whole structures (`t = heap[i]`, `heap[i] = heap[c]`), so it needs proof
rules for structure assignment (C17 6.5.16.1) beyond member reads and
writes; its committed second line, `12497500 3818171412`, is a
candidate fact, and its summary waits for Kim's approval (ledger 167).
The other is **mandel**
(`scripts/tracker/classics/mandel.c`, compiling since #878, #692's
S3b), a runnable `putchar` program whose `escape(double, double)` needs
binary64 arithmetic and comparisons in the proof layer (docs/PROFILE.md's
floating-point dialect: C17 5.2.4.2.2p9, 6.4.4.2p3, 6.5p8), which none
of the integer and pointer prerequisites supply. Its PR brings those
rules, picks a one-line fact checked against `tests/tracker_test.py`'s
`mandel_ref`, and takes Kim's approval of the summary (ledger 167), as
every row does.


**nauty's random-number file** (nauty-canon16 and nauty-canonio; ledger
219 C). nauty's `schreier.c` refers to one function of `naurng.c`,
`ran_nextran` (naurng.h's `KRAN`, in its random Schreier-Sims, which
`densenauty` runs only with `options.schreier`), so the link needs a
definition of `ran_nextran` (C17 6.9p5): without `naurng.c` or a stand-in
for it, the reference is unresolved. `naurng.c`'s licence is unverified (tests/MANIFEST), so
the repository commits neither it nor its parse tree. The plan:
- **Now:** the rows link `scripts/tracker/packages/nauty/rngstub.c`, whose
  `ran_nextran` aborts. Both drivers keep `schreier` off, so no run calls
  it, and the theorems cover nauty with the random-number generator
  unreachable: `abort` is not among the worlds' library functions, so an
  execution that called it would break `Common.CallsOK` (every external
  call an execution makes is to a function of `W.libc`), which both
  statements require, whatever response the environment then gave.
  tests/tracker_test.py builds both drivers with the stub and
  with the release's `naurng.c` (from the verified record, compiled at
  test time, never committed) and requires the same output, and requires
  the stub's `ran_nextran` to abort when called.
- **Once `naurng.c` is released under a free licence** like the rest of
  nauty (Kim is asking Brendan McKay): the rows link `naurng.c`, its
  parse tree is committed as the other units' are (ledger 217 c), and
  `rngstub.c` is dropped, so the theorems' program is stock nauty.

## 12. Order and sizes

The sizes are in lines of Lean, excluding generated program modules, with
fib's and hanoi's directories (about 3.6k and 3.1k lines, most of them
program-specific) as the reference. P1–P3 come first (section 1); P1 and #884 have landed.

1. **This note.** Docs only.

PR 1a. **TRUSTED: `Libc.hostedTopAt` and `Libc.CallIn`** (sections 3.1 and
   8.1): `hostedTop` with the entry's address fixed, with tests that an
   entry at another exported function of the same shape is refused; and
   the call descriptor type, which `Start.call`, `WorldFits` and `Leaves`
   (PR 2) and `callTop` (PR 10) share. `VerifiedCCSpec` cannot import
   `TrackerTheorems`, so the descriptor lives upstream, in `Libc.lean`.
   About 150 lines.

2. **The statement generalisation** (`TrackerTheorems` and `scripts/tracker`;
   not trusted spec). About 800 lines of Lean and 1200 of Python and
   tests:
   - `World` with `libc`, `WorldFits`, `envOf` with `putchar` only (so
     PR 2 publishes only `.main` rows over `putchar`; drafts with other
     start kinds or library entries stay ineligible until their
     environment constructors land, PRs 3, 6, 8, 10 and 11),
     `syms`, `SymsAt`, units lists, `UnitOpts`, `Realizable`, the
     `CallsOK` slot, `Exits`, `Pending` and `Leaves` (all in
     `TrackerTheorems/Common.lean` or `Statements.lean`);
   - the `putchar` instance of the written-text predicates of section 5:
     `Says W`, `written`, `OutFailed`, `Pending`, `Seg` and `Outcome`,
     with `says_of_outcome`, so the checker's `Common.Says W …` form and
     `Realizable`'s `¬ OutFailed` exist here. PR 3 extends them to the
     other output functions. This changes fib's, hanoi's, rgb's and ptrdiff's
     published `Says` (Q1 a: one written-bytes `Says` for every row,
     with fib, hanoi, rgb and ptrdiff re-proved under it). For the parts the
     headroom answer to Q5 changes (the stricter hosted caller variant,
     the startup domain and `Top.Facts.start`), PR 2 lands on the
     current callers and the PR that implements the headroom premise
     revises them;
   - rgb's math module stops importing `TrackerTheorems.Common`;
     fib's `output_line38` and hanoi's `output_first`, with their model
     dependencies, move out of the proof modules that import
     `Top.Program` into math modules; and ptrdiff's `output_line9`
     (`Ptrdiff.Output`, which imports `TrackerTheorems.Decimal` and
     through it `Common` and `VerifiedCCSpec`) moves to a math module,
     with the pure decimal definitions and lemmas it needs behind a
     semantics-free import. All four then pass the import check of
     section 10.1. ptrdiff's two published proof bodies, which apply
     helpers to `main_spec` and `findSpecOK`, are rewritten to the
     as-written `c_run.mono (says_of_outcome _ fact)` form, and the
     checker, both proofs and its positive attachment fixture are
     rechecked;
   - every theorem row registered at PR 2's base migrated, with a
     positive fixture each: fib, hanoi, rgb and ptrdiff today, and the
     P3 rows (cells, words, records) once those land first, as
     section 1.3 orders. Their published attempt-based facts change
     meaning in the same way under Q1;
   - `Text.lean`, and those rows restated, with their new
     obligations proved: `WF`, `WorldFits`, `CallsOK`, and a returning
     execution for `Realizable`, which their `c_run` does not give (it is
     universal) and is built from the same derivation with an empty
     image area;
   - the driver change it rests on: the AST record carries the
     frontend's reads (`Intake.reads`), so one compile gives both
     (section 3.6);
   - theorem-ast.py brought to programs.toml rows and record sources,
     with the dependency lists, relocatable paths and the generated
     directory;
   - theorem-proofs.py brought to the new row fields, the fact forms and
     the math checks;
   - generate.py's `theorem_of`, collect.py's input digests, arguments
     and dependency lists, and the generated-unit digest fix;
   - the negative-row harness.
3. **TRUSTED: stdio contracts.** About 700 lines of Lean, mostly
   documentation, plus the render tests:
   - `printf` with `Fmt`, `StrAt` and `BytesAt` (with their implication
     and uniqueness checks; PR 8 reuses them), `puts` and `fputs`;
   - `putcharS` and `hostedTopS`;
   - in `TrackerTheorems`, `CallsOK`'s call-type, printf, `stdout` and
     volatile-read clauses (the strings the stdio functions read), and
     the written-text predicates extended to `printf`, `puts` and `fputs`
     (section 5).

   Section 13's Q1, Q2 and Q5 are answered (a, a, a).
4. **Stdio proof tools.** About 2500 lines:
   - the waiting lemmas and call rules for `printf`, `puts` and `fputs`,
     and for `putcharS` (fizzbuzz's newlines), generalising
     `Logic/Putchar.lean`'s, which assumes `Libc.putchar`;
   - the per-call precondition obligation that replaces `PreTrue`,
     quantified over every ready call redex and every exposure outcome
     before it, so a precondition is never discharged only on the
     observed path (fixture: `putchar(0) + strlen(NULL)`, asserting the
     precondition-UB step is available while both redexes are ready,
     before any `extCall`; until PR 8, with a test contract whose `pre`
     is false in place of `strlen`);
   - `Seg` composition, `Reach.loop`, and locals in a loop body;
   - the exposure question of section 3.5.

   *Split and narrowings (2026-12-22, coordinator's ruling):* PR 4 lands
   as three PRs. PR 4a has the tools, as separate pieces rather than the
   bundled call rules of section 10.2: the ready-call lemmas
   (`reach_readyV`, `reach_readyN`), the waiting lemmas of the output
   calls (`reach_printfWait`, `reach_putsWait`, `reach_fputsWait`), the
   per-call precondition obligation (`PreOK`), the `Fmt.render` lemmas,
   the segment conversion (`seg_of_outResp`), and `Outcome` in any world.
   The call-site proof composes them. PR 4a also changes one trusted
   sample statement, with the coordinator's approval: `Seg.out` in
   `TrackerTheorems/Common.lean` takes the call's partial responses
   (`envStep`s) as well as its return. The compiler's main specification
   is unchanged. PR 4b is the exposure
   question of section 3.5. PR 4c is hello. #1260's test gaps are a
   separate PR. Moved to the first program that needs them: `Reach.loop`,
   locals in a loop body, the `putcharS` call rule, the
   `putchar(0) + strlen(NULL)` fixture, and a `printf` call rule for
   formats with conversions, with the evaluation of several arguments
   under `PreOK`. PR 4a's `printf` rule covers a format of literal bytes
   with no other argument, which is what hello needs.
5. **The stdio programs.** **hello** first, as the pilot of PRs 3–4, at
   about 600 lines. Then **times**, **fizzbuzz**, **collatz** (with
   its `LIMIT` changed to 100, its oracle and comment updated) and **sieve**, at about 1000–2500 each.
   Sieve is the largest.
6. **TRUSTED: getchar with a fixed stdin**, with its tools (about 600),
   then **wc** (about 1000), which also needs PR 4's `printf` rules.
7. **Internal calls with pointers, and eventful function specifications**
   (section 7): what P2 and P3 leave, namely `&` of a local, heap
   specifications relating a returned pointer to the heap a call
   changes, pointer-valued truth tests, and eventful calls (section
   1.1). About 1500 lines.
8. **TRUSTED: memfns, malloc and free** (lands after PR 3, whose `StrAt`
   and `BytesAt` `strlen` uses; its `malloc` and `free` half lands
   first, on its own, section 4.7). Its `memcpy` is the tracker-only
   `Libc.memcpyT` (section 4.8), not PLAN.md's shared contract, with
   `CallsOK`'s integer-source-byte clause and its split-verdict fixture
   (refused by `CallsOK`, accepted by `memcpyT.pre`). About 500 lines of contracts,
   with `CallsOK`'s volatile clause for the memory functions' ranges, and
   1500 of tools. Then **listsort**,
   which also needs PR 7 (about 3000; it is recursive, with 20000 heap
   nodes).
9. **Group C.** After PR 7, the rows, at about 1500–4000 each:
   - first those with no extra libc: **bcon-arcfour**, **bcon-base64**,
     **wjcrypt-aes** and **zlib-adler32**;
   - then **bcon-rot13** (strlen) and the Conte hashes, which need PR 8:
     MD2 calls `memcpy` on its fixed input. MD5's, SHA-1's and
     SHA-256's `memset` is on the two-block padding path, which the
     drivers' inputs (lengths 0, 3 and 1000) do not take; a proof of the
     general finalisation still needs the contract.

   The hashes' models are `TrackerTheorems/Math/Hash`, with their sources
   recorded (section 10.1).
10. **TRUSTED: `callTop`** (in `Libc.lean`; `Leaves` is PR 2's, in
    `TrackerTheorems`). About 400 lines of contract and
    1500 of tools: the bridge's extension to `void` and pointer returns
    and to eventful bodies, and `cspec_of_cImplements`. Under section
    3.5's headroom alternative, it also needs the entry predicate of
    section 8.4, a TRUSTED extension of `CImplementsFrom` in
    `VerifiedCCSpec/C/CallSpec.lean`, reviewed as its own PR. Then the rows:
    - all of them need PR 7 for the effects of their internal calls
      (the wrapper's call of `utf8_decode`, which writes through `c` and
      `e`; the hashes' helpers, which update a context passed by
      address);
    - **wjcrypt-rc4** (no libc);
    - the WjCryptLib hashes and amosnier, each its own implementation
      proof against the shared models, after PR 8;
    - **branchless-utf8**, with its wrapper (Q4).
11. **TRUSTED: `hostedTopArgv`**, then **strrev**, which also needs
    `strlen` and `puts` (PRs 3, 4 and 8) and PR 7's eventful calls with
    write-through arguments (`reverse(argv[i])` writes through its
    argument and calls `strlen`), and the ordered comparison of two
    pointers into the same array (`while (s < e)`, C17 6.5.8p5), which
    P2's condition evaluator leaves undecided: the strrev PR adds that
    rule, tested with offsets below, equal to and above the other
    operand (an odd-length argument ends with `s > e`, an even-length one
    with `s == e`). The
    strrev PR first lands section 6's TRUST.md §3 sentence, the Lean test
    and the gdb check.

After PR 2 lands, PRs 3, 6, 7, 8, 10 and 11 can be reviewed in parallel.
Each program PR waits for the contracts and tools it uses.

**What touches `VerifiedCCSpec`.** Apart from the conditional changes
below, only `VerifiedCCSpec/C/Libc.lean`, or its split:

- PR 1a: `hostedTopAt` and the `CallIn` descriptor;
- the PR implementing Q5's headroom premise: the `.main` caller variant
  that admits no entry allocation, with direct contract tests (it
  refuses a read-free entry allocation that `hostedTopAt` accepts). The
  same PR first makes `envOf` select it for `.main` worlds with an
  exposure, so it carries the world-level tests (sketch: the PR fixes
  them; the rule they test is selection by exposure, not by the
  functions in `W.libc`, so they include arena, whose world record is
  like fib's, section 3.1, and fizzbuzz, section 3.5);
- PR 3: the stdio contracts, `Fmt`, `StrAt`, `BytesAt`, `putcharS` and `hostedTopS`;
- PR 6: `getcharFrom`;
- PR 8: the memfns, `malloc` and `free`;
- PR 10: `callTop`;
- PR 11: `hostedTopArgv`.

`Libc.putchar` and `Libc.hostedTop` are unchanged. Each of these is a
TRUSTED PR with Codex rounds. With Q5's answer (the headroom premise),
the bridge's entry predicate in `VerifiedCCSpec/C/CallSpec.lean` is a
further one (section 8.4), and so is the stricter hosted caller (with
the headroom PR).

The statement-dependency golden (docs/TRUST.md) follows the main
theorems' statements, which quantify over every environment and name
none of these definitions. So the PRs that add contracts do not change
it, and each runs the existing check to confirm that. The `CallSpec.lean`
extension changes no constant the main statements depend on if it adds a
definition beside `CImplementsFrom` rather than changing it. Either
way the PR runs `statement-deps.sh`, and reviews and regenerates the
golden only if a tracked statement's fingerprint actually changes.
(Q5's alternatives not taken, a contract-format change and a semantics
change, would have changed such constants.) The sample statements are not
tracked there: theorem-proofs.py checks them.

`Statements.lean`, `Common.lean`, `Exposes.lean`, `Text.lean`, `CallsOK`
and the row checks are in `TrackerTheorems` and `scripts/tracker`. They are read as
part of a sample theorem's statement, and are not trusted spec.

**`Correctness.lean` statement text: none of these PRs changes it.**
Strrev's machine-code corollary covers the real run with `st.top` at the
entry `%rsp`, which the loader premises already allow (section 6, Q3);
no footprint change is needed. Each row's `summary`, the
page's one-line statement of the fact, also needs Kim's approval
(ledger 167), as for fib and hanoi today. Nothing else in this plan waits
for Kim: section 13's questions are all answered.

## 13. Questions, as principles

Kim answered Q1, Q2 and Q5 in ledger 168, Q3 and Q4 in ledger 170, and
the strrev publication in ledger 171 (all 20 December 2026).

- **Q1: what a printed fact means when the library fails.**
  **Answered: a.** One written-bytes `Says` for every row (section 5):
  a fact is read from the bytes written to `stdout`, cut at the first
  failed output call, and output errors stay inside the contracts while
  input and allocation failures are premises (section 4.9). Fib's,
  hanoi's and rgb's published `Says` change meaning (after a failed
  `putchar`, today's attempts still count; the new form cuts there), and
  they are re-proved under it. Not taken: the attempt-based `Says` for
  putchar-only programs beside a second, written-bytes predicate.
- **Q2: may a sample theorem rest on a premise about library state the
  program reads?** **Answered: a.** Yes, and each such premise is
  stated on the row's page. Fizzbuzz reads `stdout` (section 4.2): a
  variant `putchar` contract for such worlds, with a premise that
  `stdout` holds the library's stream. Writes to `stdout` are excluded,
  checked on the environment's side and proved on the units' side. The
  formal executions still include startups where `stdout` holds a
  non-stream. Not taken: refusing the program until a stdio model covers
  `FILE` objects.
- **Q3: does Linux's argument area defeat an argv program's corollary?**
  **Answered: no gap.** A real run instantiates `st.top` as `%rsp` at
  `_start`, which the loader premises already allow, so the argument
  area is at or above `top`: outside `Open.footprint` and both witness
  intervals (section 6). The strrev PR states this in docs/TRUST.md §3
  and section 6, adds a Lean test that announcements above `top` are
  accepted, and checks with gdb that `argv` is `%rsp` at `_start` plus
  8; its proof may add an untrusted lemma. Strrev's theorem is then
  published unflagged (ledger 171, a). Not taken: a flagged corollary,
  holding strrev, or an executable footprint change.
- **Q4: what a theorem row may change in the tracker and the
  repository.** **Answered.**
  - Freely licensed third-party sources that a row wants or needs to
    modify are vendored (committed). Third-party sources we do not
    modify keep the existing rule: fetched, and their ASTs not committed
    (section 3.6).
  - collatz changes its `LIMIT` in place to 100 (or whatever limit
    works), with no `#ifndef`, no kept original and no sibling row
    (section 10.3).
  - The branchless-utf8 wrapper `vcc_utf8_decode` is approved (section
    8.5).
- **Q5: what a sample theorem does with a C17 condition that neither the
  contract nor the semantics' safety covers.** **Answered: a**, for both:
  - **printf's argument types, and volatile operands of the memory
    functions** (section 4.10): the proof-side `CallsOK` conjunct,
    proved per program. Not taken: a contract-format change giving
    `pre` the call's promoted argument types and volatility.
  - **The address space for the blocks a call exposes** (section 3.5):
    the headroom reservation, for exposures only and conditional on the
    allocations that succeed, with the stricter hosted caller for rows
    that expose, the trusted `CImplementsFrom` entry-predicate extension
    in `VerifiedCCSpec/C/CallSpec.lean` (section 8.4, separate work for
    the library rows). The hosted case is implemented (section 3.5, *As
    implemented*): the machine statement needs no premise, since under
    its compile and load premises and `StartupClass` every image start
    has the headroom by counting (`Top.imageStart_headroom`). Not taken: a semantics change making
    such a failure a resource outcome.

## 14. Left to the implementing PRs

- the exact names, and whether `World` is a structure or the environment
  takes the pieces directly;
- `homeOf`'s choice among several declaring units (section 3.1);
- a test that an access needing alignment 8 or 16 succeeds in an
  announcement recorded with alignment 1 at a suitably aligned base
  (section 4.7);
- the render tests' full format list, and the run time of sieve's
  evaluation (section 10.3);
- the zero-length cases of the memory functions, with a null and a
  one-past pointer (section 4.8);
- whether `CallsOK`'s printf clause is stated over the call's format
  bytes or its parsed pieces (section 4.10).
