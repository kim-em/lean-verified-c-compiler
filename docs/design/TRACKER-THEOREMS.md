# Sample theorems for every compiling tracker program

Status: design note, for the coordinator's approval before any trusted
definition changes. It covers the infrastructure the tracker's sample
theorems (docs/TRACKER.md, *Theorems*; issue #698) need beyond what fib
and hanoi use. Kim approved, in principle, a one-line theorem for every
compiling tracker program (ledger 167). The candidate statements, checked
against each program's expected output, are the inputs of this note
(section 11 lists them by need).

Nothing here changes `VerifiedCCSpec/Correctness.lean`. The trusted
additions are contracts and top-level callers in `VerifiedCCSpec/C/Libc.lean`
(section 12 lists each one).

## 1. Prerequisites

### 1.1 The pointer, array and member layer

`VerifiedCCLogic` and `TrackerTheorems/Logic` have no rules yet for
object pointers, arrays or members. `pureVal` and `exec_pure` cover
integer constants, variables, arithmetic, comparisons and conversions
only. A function designator's decay is covered (`Logic/FnDecay.lean`).
The following are missing:

- object-pointer addition and subtraction, dereference and `&`;
- member access, compound assignment and `&&`;
- pointer comparison and array decay;
- stores through a pointer, local arrays and aggregate initialisers;
- statics with non-zero initial data.

That layer is being built in three PRs:

- P1, pointer and array reads, with rgb;
- P2, pointer comparison and subtraction, with ptrdiff;
- P3, members, stores and local arrays, with cells, words and records.

### 1.2 The call-in bridge

The open call-in bridge (#884, `TrackerTheorems/Logic/CallIn.lean`)
proves `C.CImplements` from an `Exec` proof of a body
(`cImplements_of_exec`). It covers a body that returns an integer
(`RetFacts`) and reaches the return silently (`Exec`).

### 1.3 How this note uses them

This note does not redesign either one. It builds on them:

- every contract below is used through memory predicates of P1–P3 (a
  string in a block, a byte range's contents);
- the library-call form (section 8) is proved through #884, extended as
  section 8.4 says.

Section 12's order and sizes count P1–P3 and #884 as done first.

## 2. What exists today

- **Statements.** `Common.CSpecOf program P` and `Common.MachineSpecOf
  program P` (`TrackerTheorems/Statements.lean`). Both take one unit,
  linked as `[(o, program)]`, in the environment `Common.env A`.
- **The environment** (`TrackerTheorems/Common.lean`). `putchar` has
  `Libc.putchar`'s contract, every other function has `Contract.any`, and
  the top-level caller is `Libc.hostedTop`. `hostedTop` calls in once with
  no arguments and answers the return with `.exit s`.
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
    integer arguments (`CallN.ArgVals`) and for `putchar` (`Putchar.lean`,
    `PutcharCall.lean`). These rules assume `EnvSpec.PreTrue`: every
    contract's precondition holds of every call.
- **Function specifications.** `C.CallSpec` and `C.CImplements`
  (`VerifiedCCSpec/C/CallSpec.lean`, #239) are total correctness of one
  call in, against a precondition and postcondition over the shared view.
  `VerifiedCCLogic/FunSpec.lean` gives internal functions specifications,
  which end in a silent `Exec` and hold in every environment.
  `CImplements.toImage` (docs/design/IMAGE-CHECK.md, PRs 1–4) has not
  landed.
- **Program modules and the page.** `scripts/tracker/theorem-ast.py`
  accepts only a program that is the build of one `bench/run.py`
  workload, with one source of this repository and defines only. Today
  those are fib and hanoi. `collect.py` already records `unit_sha256` as
  an ordered list over the row's sources. It is generate.py's
  `theorem_of`, and the loader feeding it, that require one unit and a
  `bench`.

Fib already has the two-half shape that section 10 asks for:

- `c_run` proves that the unit prints `output`, a Lean function of `fib`,
  for the whole loop;
- `output_line38` then computes line 38 cheaply (`fibPair`).

Hanoi has the same shape. In both, the C-side derivation (`reach_init`)
is proved from any startup memory with the image's placement facts
recorded. So it serves both `openInit`'s states and `Main.ImageStart`'s.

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
  /-- The bytes `stdin` holds (wc). -/
  stdin : List (BitVec 8) := []
  /-- How the program is started. -/
  start : Start := .main

inductive Start where
  /-- `int main(void)`, called with no arguments (`Libc.hostedTop`). -/
  | main
  /-- `int main(int argc, char **argv)`, with these strings after
  `argv[0]` (section 6). -/
  | argv (rest : List (List (BitVec 8)))
  /-- One call of the exported function `sym` (section 8). -/
  | call (sym : String) (c : CallIn)

/-- The symbol names the world's contracts need addresses of:
`"stdout"` if `fputs ∈ W.libc`, and `sym` for `.call sym c`. -/
def World.names (W : World) : List String

/-- The environment of `W`, for the linked program `S`, with `syms`
the addresses of `W.names`. -/
def envOf (W : World) (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) : EnvSpec
```

`envOf` gives each function of `W.libc` its contract, and gives the
top-level caller by `W.start`. Only the listed contracts are installed. So
a world that lists only `putchar` keeps `EnvSpec.PreTrue`, and fib and
hanoi are restated as `envOf {} …` with their proofs unchanged in
substance: `Common.env A` is `envOf {} S _ A` up to unfolding. A world
with a non-trivial precondition loses `PreTrue`. For those worlds, the
stdio PR generalises the call rules from the global `PreTrue` to an
obligation at each call: the precondition of the contract of the
function called, at that call.

`envOf` takes the linked program `S` for the contracts' types
(`Contract.type`, section 4.1, rule 3). A function's home unit is the
first unit of `S` that declares it, `homeOf S f`, and its type is read in
that unit's tables.

### 3.2 Symbol addresses

The contracts see memory only through the shared view, by address, with
no names (`C.SharedView`). So a contract that has to recognise a symbol
takes its address as a parameter, `syms`. Two contracts need one:
fputs's `stdout` argument, and the library call's entry. The statements
tie `syms` to the program for exactly `W.names`:

```lean
/-- Each name the world needs is a symbol of `S` with a block at
`syms s` in the startup memory of `c₀`, whenever `c₀` has one. -/
def SymsAt (S : C.Linked) (W : World) (c₀ : C.State × List C.Event) (syms : String → Nat) : Prop :=
  ∀ m, c₀.1 = .wait [] m → ∀ s ∈ W.names, ∃ b blk, S.syms[b]? = some ⟨none, s⟩ ∧
    m.blocks b = some blk ∧ blk.addr = some (syms s)
```

- **Every needed name is bound.** A map that binds none of them does not
  satisfy `SymsAt`.
- **A `.wrong` start is kept.** For an initial state that is undefined
  from startup (`c₀.1 = .wrong`, `C.StartupOK` failing), `SymsAt` holds
  vacuously. The C theorem must then show that this case does not arise,
  as fib does today (`startupOK`).
- **The blocks are revealed.** The blocks these names designate are
  shared: an exported function, and an object the environment defines
  that the units use. `C.InitMem.revealed` gives every shared block its
  address at startup, so a `syms` satisfying `SymsAt` exists.
- **The corollary** takes `syms s := (Open.addrNat L s).getD 0` and
  proves `SymsAt` for `W.names` only (`symsAt_of_imageStart`). `ImageMem`
  places each revealed block of a static object at its label's address,
  which is the direction this needs: from the source block to the link.
  The PR first checks that `C.Linked.statics` includes function symbols.
  If it does not, the entry's placement comes from `Main.pins` instead,
  with no statement change.

### 3.3 The statements

```lean
def CSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts) (A : Nat → Prop) (c₀ : C.State × List C.Event) (syms : String → Nat),
    UnitOpts os units → C.openInit (S os) c₀ → SymsAt (S os) W c₀ syms →
      Safe (C.openLTS (S os) (envOf W (S os) syms A)) c₀ ∧
        ∀ b, Behaves (C.openLTS (S os) (envOf W (S os) syms A)) c₀ b → P b
  -- where S os := srcOf Target.x86_64_linux (os.zip units)

def MachineSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  -- today's MachineSpecOf with `[(o, program)]` replaced by `os.zip units`,
  -- under `UnitOpts os units`, and `Common.env A` by
  -- `envOf W (S os) (fun s => (Open.addrNat L s).getD 0) A`
```

`UnitOpts os units` holds when:

- there is one option record per unit;
- each has the C17 profile;
- their `unitTag`s are pairwise distinct (local labels are qualified per
  unit tag, docs/design/LINKING.md).

The statements quantify over every such list, so over every optimisation
level and every tag choice, as today's quantify over every `o`. A
one-unit program is the list `[program]`.

The corollary's proof keeps today's route. `Main.compile_safe` holds for
every environment `E` whose image area covers the footprint, so it takes
the world's environment unchanged. It needs the source safe, with every
behaviour having the fact, from every `ImageStart` state. A state
reached by `ImageStart` is not an `openInit` state in general: its memory
has the image's placements recorded (`Main.pin`). So each program's
C-side derivation is proved from any startup memory with placement facts
of that form, as fib's `reach_init` is, and gives both the C theorem and
the corollary's premise (fib's `image_outcome`). No main theorem changes.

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
run's `printf` wrote (`EnvOp.output 1 v`), up to the end of the matched
prefix, are those of a source behaviour with the fact. After a breach,
or after a stack fault, the corollary says nothing more. A fault before
the first `printf` leaves no printed line, and that is a behaviour the
corollary allows.

Where the real C library answers outside its contract, the source
behaviour is `Beh.envBad` at that response, and the guarantee ends there,
as for `putchar` today. So each contract is a trusted premise about glibc,
read by whoever trusts a sample theorem (docs/TRUST.md, the environment's
operations).

### 3.5 Exposure at a call, and the address space

A program that passes the address of its own object to the library (times
passes its local `row` to `printf`) shares that object's block at the
call. The block needs an address below `Mem.addrBound`. The statements
quantify over every initial state, and `openInit` admits any number of
the environment's static blocks. So some initial layouts can leave no
address for the exposure.

The stdio PR first determines what the semantics does then
(docs/design/RESOURCE-FAULT.md, `Mem.Placement`, #313). If it is
undefined behaviour, the statements need either a resource outcome in
the fact, as the corollary's stack fault, or a premise that the startup
memory leaves headroom. Section 13, Q5 asks which. Fib and hanoi expose
nothing and are not affected.

### 3.6 The theorems.toml row and the checks

```toml
[[theorem]]
program = "bcon-md5"
namespace = "TrackerTheorems.BconMd5"
ast = ["TrackerTheorems/BconMd5/Md5.lean", "TrackerTheorems/BconMd5/Driver.lean"]
world = "TrackerTheorems/BconMd5/World.lean"   # optional
file = "TrackerTheorems/BconMd5/Spec.lean"
statements = ["CSpec", "MachineSpec"]
proofs = ["c_spec", "machine_spec"]
math = "TrackerTheorems/BconMd5/Math.lean"
fact = "fact"                                  # the theorem in `math` (section 10.1)
```

- **`ast`** is a string (one unit) or a list in link order: the row's
  programs.toml `srcs`, then its `repo_srcs`, in the order collect.py
  compiles and links them. Each module defines `program`.
- **`world`** defines `world : World`.
  - For a row with `stdin` or `args` in programs.toml, it is generated by
    `theorem-ast.py`, and records the SHA-256 of the stdin file.
    `--check` compares that digest and the literals.
  - For a library-call row, it is written by hand. It holds the call
    descriptor (section 8.1), and is part of what a reader of the
    statement trusts, as the fact is.
  - Without `world`, the world is `{}`.
- **`theorem-proofs.py`** checks the statements and proofs:
  - each statement is, as written, `Common.CSpecOf [M₁.program, …] W FACT`
    and then `Common.MachineSpecOf [M₁.program, …] W FACT`, with the same
    `FACT` in both;
  - the list is the `ast` modules' programs in order, and `W` is the
    `world` module's `world` (or `{}` with no `world`);
  - `FACT` is one of the accepted forms: `Common.Says W (Common.Piece sep
    k s)` with literal arguments and the statement's `W`, `Common.Exits n`, their conjunction
    `fun b => Common.Says … b ∧ Common.Exits n b`, or `Common.Leaves
    world.call Q` with `Q` built from `Common.BufIs` and `Common.RetIs`
    over literals (section 8.2). So no fact is trivial, and a library
    row's fact names its own world's call;
  - the proofs compose the math theorem (section 10.1).
- **Negative cases.** The existing negative-row generator in
  tests/run.sh collects the rows' `ast` values into a set, which fails on
  a list, and it reuses seven shared modules to make wrong-AST rows. The
  row-schema PR rewrites it to generate independent negative rows. They
  include a trivial fact, a fact over another call, the units in the
  wrong order, the wrong world, and a math theorem that is not used.

`theorem-ast.py` is generalised from bench workloads to programs.toml
rows:

- a row with `bench` keeps today's path;
- a row with `srcs`, `repo_srcs` and `defs` is compiled per unit as
  collect.py compiles it (`lean-cc -O1 -std=gnu17 DEFS -I… -c`, with the
  row's `incs`, `repo_incs` and generation directory);
- a source of a manifest record is read from `$BENCH_CACHE`, after
  bench/fetch.sh's digest check.

**What a module records.** It records the SHA-256 of its source and of
every non-system file the unit includes, as named by the AST record (a
header-only library's `utf8.h` included by our `unit.c`), and the
record's revision. It records the system headers as today. The digests
are compared on every host where the files are present.

**Where `--check` runs.** Without the record in the cache, `--check`
still makes its host-independent checks: the document, the metadata and
the digests of repository files. It reports SKIP only for the
re-elaboration. The tracker's collection job, which has the verified
cache, runs `--check` in full for these rows.

**Redistribution.** A module generated from a third-party source
reproduces that source as an AST, which docs/TRACKER.md's packaging rule
("never vendored") and the records' `redistributed: nothing` do not
cover. The schema PR adds to each such record its licence's terms for
redistribution and the attribution the record's licence asks for, in
tests/MANIFEST and NOTICE. A record whose licence does not permit it
gets no theorem. Conte's crypto-algorithms, WjCryptLib, branchless-utf8
and amosnier's sha-2 are public-domain dedications, and zlib's licence
permits redistribution with its notice. Each is to be confirmed against
the record in that PR.

**The page.** generate.py's `theorem_of` is generalised in the same PR:

- the result's ordered `units` and `unit_sha256` must equal the
  modules' sources and digests;
- the result's defines must equal the modules' defines;
- for a world from `stdin` or `args`, the result must have recorded the
  stdin file's SHA-256 and the ordered arguments its run used, and they
  must equal the world module's.

collect.py gains the stdin digest and the arguments in each result. A
result without them shows no theorem.

## 4. Libc contracts

### 4.1 Where they live and what they may say

Each contract is a definition in `VerifiedCCSpec/C/Libc.lean`, beside
`putchar` and `hostedTop`. That file is trusted, but it is not
`Correctness.lean` text, so it needs no review hold. It may split into
`Libc/Stdio.lean`, `Libc/Mem.lean` and `Libc/String.lean` under a
`Libc.lean` that imports them. Its module documentation and
docs/TRACKER.md *Theorems* list every premise, as `putchar`'s does.

The rules every contract follows:

1. **`pre` may be stricter than C17, but `allowed` must cover the real
   library.**
   - A `pre` that rules out more calls than the standard does makes the
     theorem prove more, namely that the program makes no such call. That
     is sound.
   - An `allowed` that rules out a response glibc can give turns that
     real run into `envBad`, where the theorem says nothing. So each
     excluded response is either impossible for glibc under the stated
     premises, or a named premise (section 4.9).
2. **Reads are permitted, and writes are listed.**
   - Every change the environment makes is a listed operation
     (docs/TRUST.md, the environment's operations). A function that
     changes memory lists its writes (`EnvOp.write`).
   - A real `strlen` or `printf` reads the units' memory. An operation
     list may record such reads (`EnvOp.read`), and a listed read checks
     the byte and can expose a pointer fragment. So each contract allows
     reads, in any order and number, of the bytes the function may read
     (the string, the source range), each with the value the view gives
     it. It does not require them.
   - The waiting lemmas (section 10.2) carry the read's placement
     obligation (`Mem.EnvPlaceFail`).
   - Output to a stream is `EnvOp.output 1 v`, input is `EnvOp.input 0
     v`, and the allocator's operations are `EnvOp.alloc` and
     `EnvOp.free`.
3. **Each contract gives the type** (`Contract.type`: C17 7.21.6.3p1 and
   the others) in its home unit, `homeOf S f` (section 3.1).
   `ExtDefOK` checks it against every unit's declaration (6.2.7p2). For
   `FILE`-typed functions the home is a unit that declares the function
   through `<stdio.h>`, so `FILE` is in its tables.
4. **No foreign code, and the library's own state.** Every contract
   inherits `putchar`'s premises: no callback, no handler, no signal, and
   the library's private state outside modelled memory.
5. **Diverging is `False`** for every function here. Each one returns.
   `Step.envIdle` is not checked, so an idle call is still a behaviour,
   which the facts allow (sections 5, 8.2 and 9).

### 4.2 `putchar`, and `stdout` as an object

`putchar` keeps its contract. One premise changes, for fizzbuzz.
`fputs(…, stdout)` reads the object `stdout` (glibc's `extern FILE
*stdout`), so the unit uses library state, which `putchar`'s text puts
outside the contract.

The amended premise reads as follows:

- the units may read `stdout`, which then becomes modelled memory;
- whenever the units read `stdout`, it holds the library's own `stdout`
  stream, open and of byte or no orientation;
- the units do not write `stdout`, and neither do the environment's
  operations;
- the units do not use the stream's control object (`_IO_2_1_stdout_`);
- the library's reads of `stdout` are covered by rule 2.

The premise is on the environment, as "`stdout` open" is today. The C
theorem quantifies over every startup memory, whatever `stdout` holds
there, and its contracts treat the value as the stream. A real process
satisfies the premise, so the corollary is about real runs. This is a
trusted text change to `Libc.putchar`'s documentation, and its definition
does not change. Section 13, Q2 asks about it.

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
/-- The null-terminated string at `a` in the view. -/
def StrAt (V : SharedView) (a : Nat) (s : List (BitVec 8)) : Prop
```

**The subset.**

- The conversions are `%d %ld %u %lu %s %c`, each with an optional field
  width. The width is a decimal number starting with a digit 1–9, since
  a leading `0` is a flag (C17 7.21.6.1p6). It right-justifies with
  spaces (p4).
- `%%` stands alone, and takes no width and no argument (p8).
- Literal bytes are ASCII and are not `%`. That keeps the format in the
  initial shift state (p3), and includes `'\n'`.

That covers hello, sieve (`%d`), times (`%2d`, `%3d`), wc (`%ld`) and
collatz (`%6lu`, `%4d`, `%lu`). The task also listed fizzbuzz, which calls
`fputs` and `putchar` but not `printf` (section 4.5).

**The contract.**

- **`pre`:**
  - the first argument points to a string in the view (`StrAt`), and
    `Fmt.parse` of it succeeds;
  - each conversion has an argument of the ABI shape of its promoted
    type: `AbiVal.mk 32` for `%d`, `%u` and `%c`, and `AbiVal.mk 64` for
    `%ld`, `%lu` and `%s`;
  - a `%s` argument points to a string in the view.

  A format outside the subset is a `pre` failure, which is stricter than
  C17 and sound by rule 1.
- **`allowed`:** the call returns, after reads of the format and the `%s`
  strings (rule 2), and either:
  - the output is exactly `Fmt.render`'s bytes, as `EnvOp.output 1`, and
    the result is their count as an `int`, at most `INT_MAX`; or
  - the result is negative (an output error, 7.21.6.3p3), after writing
    a prefix of those bytes.
- **`type`:** `int printf(const char *restrict, ...)`, variadic. The
  variadic arguments reach the contract as the call's ABI values, after
  the default argument promotions. A `%s` argument's string is read from
  the view: the call shares the blocks its arguments reach
  (`ExposeClosure`), collatz's local format arrays included.

**What the contract cannot see.** C17 7.21.6.1p9 asks each argument to
have the conversion's type. Neither `pre` (which gets `ArgView`) nor
`allowed` (which gets `AbiVal`) sees C types. So a `long long` passed to
`%ld` has the same view and the same bits as a `long`, and the contract
cannot tell them apart. Section 13, Q5 asks how to cover it. The default
is that each program's proof shows, from its AST, that every `printf`
call's promoted argument types match the conversions its format string
has at that call (`PrintfTyped`). The statement includes that as a
second conjunct of the C theorem, an AST predicate that is decidable for
the program. It is shown on the page.

**The renderer.** `Fmt.render` is computable, over extracted byte lists
(`Fmt.Arg.str`). The contract relates the view to them through `StrAt`,
which is a relation, since `SharedView.byte` is one. `Fmt.render` is
trusted as part of the contract. Its specification is decimal rendering
(`Nat.toDigits 10`, a leading `-` for a negative `%d`, `%c`'s byte
including 0), and padding. `tests/lean` checks it against gcc's `printf`
byte for byte on:

- the formats the programs use;
- `%%` between conversions;
- `%c` of 0;
- negative numbers with a width;
- a width narrower than the number.

### 4.4 `puts`

`puts(s)` (C17 7.21.7.9):

- `pre`: `s` points to a string in the view;
- `allowed`, after reads of the string: either the string's bytes and
  then `'\n'` as `EnvOp.output 1`, with a non-negative result, or `EOF`
  after a prefix of them.

### 4.5 `fputs` to `stdout`

`fputs(s, f)` (7.21.7.4):

- `pre` asks for the string as for `puts`, and asks that `f` equal the
  value of the object `stdout`. That value is the 8 little-endian bytes
  of the view at `syms "stdout"`. A call with any other stream is a `pre`
  failure, which is sound by rule 1. The stream's validity is section
  4.2's premise;
- `allowed`, after reads of the string and of `stdout`: the string's
  bytes as `EnvOp.output 1` with a non-negative result, or `EOF` after a
  prefix.

### 4.6 `getchar` with a fixed stdin

`getchar` (7.21.7.6) takes `World.stdin` as a parameter,
`Libc.getcharFrom (inp : List (BitVec 8))`.

`ContractOK` passes `allowed` the trace before the response, and that
trace already ends with the pending call's `extCall "getchar"`. So let
`k` be the number of earlier **completed** `getchar` calls in `log`,
those with a matching `extRet`.

- For `k < inp.length`, the call returns `inp[k]` zero-extended to `int`,
  with ops `[.input 0 inp[k]]`.
- Otherwise it returns `EOF`, with no ops, as many times as it is called.

The implementing PR tests the empty input, a one-byte input, the last
byte, and repeated `EOF`.

The statement is "on this input". A response that differs from this
contract is outside it, and is a breach: another byte, or `EOF` before
the end. After the last byte, a read error returns the same `EOF` as the
end of the file, and the trace cannot tell them apart. The contract
accepts both. That is right for wc, whose output depends only on the
bytes read.

`world`'s stdin is generated from the row's `stdin` file and
digest-checked (section 3.6), so wc's fact is about
`scripts/tracker/classics/wc.input` as committed.

### 4.7 `malloc` and `free`

**`malloc(n)`** (7.22.3.4):

- `pre` is `True`;
- `allowed`, for `n > 0`: the result is a pointer `p` with `p % 16 = 0`
  (glibc's `MALLOC_ALIGNMENT` on x86-64, which covers every fundamental
  alignment, 7.22.3p1), and ops `[.alloc p n]`. `EnvOps.alloc` gives it
  fresh, indeterminate, shared and exposed storage outside the image
  area;
- for `n = 0`, the result is the null pointer with no ops.
  `EnvOps.alloc` refuses size 0, so a unique non-null pointer for
  `malloc(0)` cannot be modelled. This excludes a glibc response, and is
  named as a premise (section 4.9). No tracker program calls `malloc(0)`.

The semantics may check an access's alignment against the address or
against the block's recorded alignment (`m.alloc n 1`). The malloc PR
checks which. If it is the block's, listsort's `struct node` accesses
need the address fact above.

**`free(p)`** (7.22.3.3):

- `pre`: `p` is null, or the address of an allocation that `malloc`
  returned and that is still live. That is, `log` has a `malloc`
  response with `.alloc p n`, and no later `free` response with `.free
  p`. Owner `.envHeap` is not enough, because every block the
  environment announces has that owner (the argv strings, a library
  call's buffers). Any other pointer is undefined in C17 (p2);
- `allowed`: no ops for null, otherwise `[.free p]`, and the result is
  `void`.

### 4.8 `memcpy`, `memset` and `strlen`

These are in `Libc/String.lean`.

**Pointer validity.** For a length `n > 0`, the pointer arguments
designate `n` bytes of shared objects. For `n = 0`, they must still be
valid pointers (7.24.1p2): not null, and into or one past an object. The
repository makes the same distinction for the builtin `memcpy`.

**`memcpy(d, s, n)`** (7.24.2.1):

- `pre`: as above, `d`'s bytes writable, and the two ranges disjoint
  (overlap is undefined, p2). Every source byte has an integer value in
  the view (`SharedView.byte`). That is stricter than C17 for a copy of
  indeterminate bytes or of pointer fragments without a revealed
  address, and it is sound by rule 1;
- `allowed`: the operations are reads within the source range and writes
  within the destination range, in any order and number. Each write of
  destination byte `i` writes source byte `i`, and every destination byte
  is written at least once. The result is `d`. C17 fixes the copy, not
  the stores' order (p2–3).

A copied pointer becomes integer bytes. A later load of them as a pointer
recovers the provenance of an exposed pointee (`Mem.Decode.ptrInts`,
`Mem.IntToPtr`). When another exposed block ends where the pointee
starts, that is an ambiguous pointer (`.amb`), which `Mem.norm` resolves
on use. No tracker program copies pointers.

**`memset(d, c, n)`** (7.24.6.1):

- `pre`: `n` writable bytes from `d`, valid as above;
- `allowed`: writes within the range, each of `c` truncated to `unsigned
  char`, every byte at least once, and the result `d`.

**`strlen(s)`** (7.24.6.3):

- `pre`: a string at `s` in the view;
- `allowed`: reads of the string, and the result is its length as
  `size_t` (`AbiVal.mk 64`).

The units may instead reach these as builtins (`__builtin_memcpy`). Then
the semantics' own builtin applies, and no contract does. Each program's
proof uses whichever form its AST has.

### 4.9 Library failures

The contracts treat failures in two ways:

- **Output errors stay inside the contracts.** `putchar`, `printf`, `puts`
  and `fputs` may fail, and the programs ignore the result, so what they
  compute does not change.
- **Input and allocation failures are premises.** A `getchar` response
  other than the fixed input's, and `malloc` returning null for `n > 0`,
  change what the program computes. A fact covering them would need
  per-program disjuncts. The contracts exclude them, so such a run is
  `envBad`, and the statement reads "on this input, with memory enough".
  So is `malloc(0)`'s non-null result.

Section 13, Q1 asks about this split.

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
responses to output-function calls, each response paired with its own
pending call, in order, up to and including the first such response that
reports an error (a negative result, or `EOF`). -/
def written (tr : List Event) : List Char
/-- Whether the trace has an output-function response that reports an
error. -/
def OutFailed (tr : List Event) : Prop

def Says (W : World) (P : List Char → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ (¬ OutFailed tr ∧ P (written tr)) ∨
      (OutFailed tr ∧ ∃ T, P T ∧ Bytes T ∧ written tr <+: T)
  | .envBad tr => ∃ p e T, tr = p ++ [e] ∧ P T ∧ Bytes T ∧ written p <+: T
  | .diverge tr => (∃ p f vs sp, tr = p ++ [.extCall f vs sp] ∧ f ∈ W.libc) ∧
      ∃ T, P T ∧ Bytes T ∧ written tr <+: T
  | _ => False
```

- With no output error, the fact is about exactly what was written.
- With an error, what was written up to the first error is a prefix of a
  text with the fact.
- `getchar`'s `EOF` is no output error: wc's loop ends with one before it
  prints, and the fact is about its whole line. The implementing PR tests
  a trace with `EOF` and then a correct line, which satisfies the fact,
  and one with `EOF` and a wrong line, which does not.
- The environment may idle in any contracted call (`strlen`, `malloc`,
  `memcpy`, …), not only in an output call. So `Says` admits a trace that
  ends with any call of `W.libc`, so `Says` takes the world as a parameter.
- A `putchar` success writes its argument, so fib's and hanoi's
  `Outcome` implies the new `Says`. Their facts are reproved through a new
  `says_of_outcome`, with no change to their C-side proofs.

This changes the meaning of the two published statements. Today, after a
failed `putchar`, the later attempts still count; the new form cuts at
the first failure. Section 13, Q1 asks about it. The alternative keeps
`Says` for putchar-only programs and adds a second predicate,
`SaysWritten`, for the others. That gives two fact forms on the page.

The full description `Outcome` generalises with it (section 10.2):
`Run W out` is the run's events for the intended output `out`. Each
output call's response is one its contract allows: the whole of its
piece, or a prefix with an error. The other calls are answered as their
contracts allow. `says_of_outcome` derives `Says` from it.

## 6. argv: `main(argc, argv)` with fixed arguments

`Start.argv rest` gives `Libc.hostedTopArgv rest` as the top-level caller,
in `Libc.lean`. Its first response is a `callIn` with
`args = [.mk 32 argc, .mk 64 p]` whose operations allocate and write, and
read nothing. In the view after those operations, the following hold:

- `p % 8 = 0`, and there is a writable shared block at `p` of
  `8 * (argc + 1)` bytes;
- its element `j` (8 little-endian bytes) is the address `q_j` of a
  writable shared block holding string `j` and a null byte;
- its last element is 0;
- the strings are `argv0 :: rest`, for any `argv0`, and satisfy
  `C.ProgArgs.OK`: no string has a null byte, and `argc < 2^31`. The
  program name is not fixed (C17 5.1.2.2.1p2).

The return and the `.exit` are as in `hostedTop`. This is the closed
semantics' `C.ArgsMem` (`VerifiedCCSpec/C/Args.lean`), whose `argv`
array is 8-aligned, made by the environment's operations in the open
semantics. The strings are modifiable, as 5.1.2.2.1p2 asks, and strrev
reverses them in place.

A load of `argv[i]` reads integer bytes as a pointer. That gives the
exposed string block's provenance (`Mem.Decode.ptrInts`,
`Mem.IntToPtr`). If another announced block ends where a string starts,
the pointer is ambiguous (`.amb`) until a use resolves it. The strrev PR
proves that the program's accesses are defined in both cases.

Strrev's row passes programs.toml's `args` (`["hello", "lean-cc"]`) as
`rest`. The fact is line 0 = `olleh`.

**The machine-code corollary has a dependency.** The corollary's image
area covers `[stackLo - 16, top)` (`Open.footprint`). Linux places the
argument strings and the `argv` array on the initial stack, above
`main`'s frame.

- If they fall inside the footprint, the startup's allocations there are
  `EnvBadOps.allocBad`. The real run's source behaviour is then `envBad`
  at the first event, and the corollary says nothing about it.
- Whether a loaded state exists whose `st.top` lies below the argument
  area is a loader question.
- The general fix is the per-call stack ownership of
  docs/design/CODE-MODELS.md §10, *The caller's objects on the same
  stack* (#645), whose statement text goes to Kim's review.

The strrev PR checks this first. It then either states the C theorem
with the corollary marked as depending on #645, or waits for #645.
Section 13, Q3 asks which.

## 7. Several units (group C)

Section 3.3's `CSpecOf` over `units` covers group C: the bcon-* drivers
(a Conte library unit and our driver), wjcrypt-aes (WjCryptLib's AES and
our driver) and zlib-adler32. The programs.toml row's `srcs` and
`repo_srcs` give the units in link order. Every driver prints with
`putchar`. Beyond it, the units call `memset`, `memcpy` or `strlen`
(section 4.8), or no library function (arcfour, base64, wjcrypt-aes).

The calls between units are internal calls in the linked program
(`C.Linked.funDefs` over all units). Two extensions of the call tools
are needed, beyond naming each callee's unit and bindings
(`VerifiedCCLogic/FunSpec.lean`'s `bindingsOf`):

- **Pointer arguments.** `CallN.ArgVals` holds integer values. A call
  such as `md5_update(&c, abc, 3)` passes two pointers. The internal-call
  rules gain pointer arguments, with the memory predicates of P1–P3 for
  what they point to.
- **Eventful function specifications.** `FunSpec.Holds` ends in a silent
  `Exec` in every environment. A library function that calls `memset`
  emits events, and its result depends on the contract. So the call tools
  gain a specification for a world's environment, proved with `Reach`,
  whose postcondition includes the events the body emits.

The proof splits along the units. Each library function gets a
specification whose postcondition is a Lean function, such as MD5's
compression and padding (section 10). The driver's proof composes them.

What is shared between rows is the algorithm models and their lemmas
(`TrackerTheorems/Math/Hash`). Conte's MD5 and SHA-256 (group C) and
WjCryptLib's and amosnier's (group D) are different implementations, with
different bodies, state and bindings, so each needs its own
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
  of a given width.

`callTop fa c`'s first response is a `callIn` at exactly `fa`, whose
operations allocate the buffers in order (`.alloc a_i n_i`) and write
their initial bytes, and read nothing. Each `a_i` is a multiple of its
buffer's alignment. The arguments are `c`'s, with the addresses
`a_i + off` (`AbiVal.mk 64`). After the `retOut` no further response is
allowed. A behaviour may end there, with the environment stopped, or it
may be `envBad` at a later forbidden response (section 8.2).

The contract recognises F by address, `syms sym`, which section 3.2 ties
to F's block in the C theorem and to `Open.addrNat L sym` in the
corollary. So the call goes to F, though the unit exports several
functions (`Md5Initialise`, `Md5Update`, `Md5Finalise`, `Md5Calculate`).

The buffers are the environment's heap objects, outside the image area,
so the call needs no caller-owned stack (#645).

### 8.2 The final-memory predicate

```lean
/-- After the call of `c`, its result and the snapshot at its return
have `Q` (`Q` sees the buffers' addresses, in buffer order). -/
def Leaves (c : CallIn) (Q : List Nat → Option AbiVal → Snapshot → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ ReturnedWith c Q tr
  | .envBad tr => (∃ t, ReturnedWith c Q t ∧ t <+: tr) ∨ ¬ ∃ t, Returned t ∧ t <+: tr
  | .diverge tr => ∃ p f vs sp, tr = p ++ [.extCall f vs sp]
  | _ => False

/-- `tr` is the call of `c` (its `callIn` allocates `c`'s buffers in
order, at `bases`) up to its return `retOut r sn`, and `Q bases r sn`. -/
def ReturnedWith (c : CallIn) (Q : …) (tr : List Event) : Prop
```

`Q` may be built only from two forms:

- `BufIs i off bytes`: bytes `off`, … of buffer `i` (checked: `i <
  c.buffers.length`, and the bytes inside it) are `bytes`;
- `RetIs v`: the result is `v`.

For example, `Md5Calculate(Buffer, BufferSize, Digest)` has two buffers,
the input `abc` and the 16-byte digest, so its fact is `BufIs 1 0 digest`.

**A later breach keeps the return's guarantee.** An `envBad` behaviour
whose trace passes the return has `Q` of that return: a second call in
by the caller does not discard it.

**From the source's memory to the snapshot.** In the source, a return's
snapshot holds each byte of a live shared object that has an integer
value (`Mem.SnapOK`). Elsewhere, `none` in a source snapshot means
nothing. A `BufIs` fact names bytes of a live shared buffer, and the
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

The proof of a group-D statement goes through #884, extended.

**Extending the bridge.** `cImplements_of_exec` covers an integer return
reached silently. Group D needs more:

- a `void` return (`Rc4Xor`, `Md5Calculate`, `calc_sha_256`);
- a pointer return (branchless-utf8's wrapper);
- a body with events: a call of `memcpy` or `memset` before the return.

The extension proves `CImplementsFrom` from a `Reach` derivation of the
body. It is in the library-call PR.

**The specification.** It is `CImplementsFrom` with an invariant `Inv`,
since the baseline `CImplements` over arbitrary `EnvClosed` memories does
not fix a library's private static data. The decoder's tables `lengths`,
`masks`, `mins`, `shiftc` and `shifte` are examples. `Inv` says that
those objects hold their initial values. It is established at startup
(`StartupEstablishes`) and kept, as the functions do not write them.

`CallSpec.pre` sees the waiting memory before the entry's operations,
together with those operations (`CallEntry.ops`). So the precondition
states the input through the operations: the allocations at `bases`,
and the writes of each buffer's initial bytes. The proof gets the memory
predicate after them by replaying `EnvOps`, for every outcome of the
operations.

**The generic lemma** (`TrackerTheorems/Logic/CallTop.lean`,
`cspec_of_cImplements`). Its premises are:

- `CImplementsFrom` for `sym`, with `StartupEstablishes Inv`;
- `SymsAt`, which gives `SymAddr` at the call;
- `CallAdmits` at every admitted entry, so that decoding and binding
  succeed and `Step.callInUB` is excluded;
- no placement failure at the entry (`EnvPlaceStep` excluded): the
  caller's operations only allocate and write, with no read, so
  `Mem.EnvPlaceFail` does not arise;
- the specification's `ends` and `trap` are `False`, so a process end or
  a trap inside the call is excluded.

From them it gives `Safe`, and gives every behaviour from the startup
under `callTop (syms sym) c` the fact `Leaves c Q`. The steps are the
startup wait, the one `callIn`, `CallInTotal` of the invocation, and the
final wait.

The corollary is then section 3.3's, through `compile_safe`. It does not
need `CImplements.toImage` (docs/design/IMAGE-CHECK.md), which would give
a per-call guarantee for any caller. That is more than a sample theorem
states.

### 8.5 branchless-utf8: the decoder is `static`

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
row may compile no decoder code. Section 13, Q4 asks about it, because it
amends the packaging rule for that row ("nothing else").

The decoder reads four bytes whatever the sequence's length, as
`utf8.h` documents: its input needs three bytes of padding after the
last sequence. So the call descriptor is the following:

- buffer 0, `E2 82 AC 00 00 00` (six initialised bytes), alignment 1;
- buffer 1, four bytes for `*c`, uninitialised, alignment 4;
- buffer 2, four bytes for `*e`, uninitialised, alignment 4.

The arguments are buffers 0, 1 and 2 at offset 0. The fact is
`BufIs 1 0 (le32 0x20AC) ∧ BufIs 2 0 (le32 0) ∧ RetIs (buffer 0 + 3)`.
`RetIs` takes an address relative to a buffer for that.

## 9. `Exits n`

```lean
/-- The program's status is `n`, as far as it got: the environment
stopped at the top level (before the call in, or after `main` returned
`n`), or the trace ends with `.exit n`; or the environment broke its
contract, or idles in an external call. -/
def Exits (n : BitVec 32) : Beh Event → Prop
  | .term tr => tr = [] ∨ (∃ p sn, tr = p ++ [.retOut (some (.mk 32 n)) sn]) ∨
      ∃ p ops, tr = p ++ [.exit n ops]
  | .envBad _ => True
  | .diverge tr => ∃ p f vs sp, tr = p ++ [.extCall f vs sp]
  | _ => False
```

It lives in `TrackerTheorems/Common.lean`, beside `Says`. A fact may be
`fun b => Says W P b ∧ Exits 0 b`. The statements are monotone in `P`
(`CSpecOf.mono`), and the corollary pairs one source behaviour with both
conjuncts. The status is the 32 bits passed to `exit`, as `hostedTop`
records them. C17 leaves the form of the status the host gets
implementation-defined (7.22.4.4p5). On Linux the host observes the low
8 bits (`hostedTop`'s documentation).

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
  - `c_run : CSpecOf … (Outcome (sieveOut 100000))` by invariants, from a
    derivation that also starts from `ImageStart`'s pinned memories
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
  `VerifiedCC`, `Main`, `VerifiedCCLogic` or `TrackerTheorems/Logic`.
- **The proofs use the fact.** `c_spec` and `machine_spec` are defined,
  as written, as `c_run.mono (says_of_outcome _ fact)` and
  `machine_run.mono (says_of_outcome _ fact)`, or the conjunction's or
  `Leaves`' counterpart. So the fact the page shows comes from the math
  module.

The checks keep the math half from running the semantics, and keep a
proof from deriving the fact elsewhere. That the C half proves the model
by invariants, not by unrolling, is reviewed, not checked. Evaluating the
model (the Lean function) by `decide` is allowed, and is the intended
cheap route where the instance is small. `native_decide` is excluded by
the standard-axioms check.

### 10.2 The reusable pieces

**Per libc function**, beside the contract:

- **The model.** `Fmt.render` (section 4.3), with lemmas that tie it to
  Lean's `toString`. Examples are `render_d : render [conv none .d]
  [.int (.mk 32 n)] = some (toString n.toInt).bytes`, width padding, and
  `%s` from `StrAt`.
- **A waiting lemma** (`Logic/<F>.lean`, as `Logic/Putchar.lean` is): the
  steps of the environment at a pending call, under the contract. It
  idles, breaks the contract, or returns as allowed, after reads whose
  placement obligation the lemma discharges.
- **A call rule** (`Logic/<F>Call.lean`, as `PutcharCall.lean` is). From
  a state about to call F with the precondition stated in P1–P3's memory
  predicates, it gives a `Reach` step to the continuation. The rule
  carries:
  - the contract's precondition at this call, the obligation that
    replaces `PreTrue` (section 3.1);
  - the effect on memory (`memcpy` sets the destination's bytes,
    `malloc` gives a fresh block of the size);
  - the result;
  - the trace's new events, as a step of `Run W out` (section 5): for an
    output call, its piece of `out` written whole, or a prefix with an
    error.
- **Output composition.** The pieces of `Run` compose, and
  `says_of_outcome` derives `Says` over `written` (section 5).

**Loops.** `exec_loop` cuts a silent loop with an invariant and a
variant. Sample programs loop over calls with events: times, collatz and
fizzbuzz print inside their loops, and roman and rgb (group A) do too.
The infrastructure adds the following:

- **`Reach.loop`.** A loop rule at the `Reach` level whose invariant is
  over the iteration index `i`, the memory and the trace so far. The
  usual invariant is that the trace so far is a run of `out i`, the
  model's output for the first `i` iterations (`Run W (out i)`). So the C
  half proves that the output is the model's for every `i`, and never
  unrolls. Group-A programs may use it or their own `Reach` induction, as
  fib and hanoi do.
- **Locals in a loop body.** collatz's `for` body declares `int k`, which
  `exec_loop` does not cover yet ("a loop whose body declares locals").
  The rule binds and frees the body's locals per iteration.
- **Array invariants.** Statements of the form "bytes `[0, i)` of block
  `b` are `f 0, …, f (i-1)`", with read and write rules, come from P3 and
  are used as loop invariants (sieve's `composite`, the hash state
  arrays).

### 10.3 Examples

- **sieve.** The invariant is stated at the entry to the outer loop's
  iteration `i` (with `2 ≤ i ≤ N + 1`). For every `k` with `2 ≤ k ≤ N`,
  `composite[k] = 1` exactly when `k` has a prime factor `p < i` with
  `p < k`, and `count = π(i - 1)`. `composite[0]` and `composite[1]` are
  never written. At the end, the program prints
  `sieveOut N = s!"{π N} primes up to {N}\n"`.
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
  `#define`. The proposal:
  - guard it as `#ifndef LIMIT` / `#define LIMIT 100000` / `#endif`. The
    default build's output is unchanged, and so is the row's gcc
    comparison;
  - add a programs.toml row `collatz-100`, a copy of `collatz` with
    `defs = ["-DLIMIT=100"]`, whose run is compared with gcc's like every
    row;
  - put the theorem on `collatz-100`.

  No benchmark changes.

  The model is `steps n` (with fuel) and the records list. The model
  gives, for every start below 100, termination, a trajectory below 2^64
  (its largest value is 9232, from 27) and a step count of at most 118.
  So `int k++` cannot overflow (C17 6.5p5). The C half's invariant is
  over general `n`, using those bounds and the fuel bound for the loop's
  variant.

  Math: line 7 is `    27  111`, and the last line is `longest below
  100: 97 (118 steps)`. Both are by `decide` on 99 starts.
- **wc.** The model is a fold over the input bytes, and the math
  evaluates it on the 90 bytes.
- **group C and D hashes.** The model is the algorithm's Lean definition
  (MD5 per RFC 1321, SHA-256 per FIPS 180-4, and so on). The C half
  proves each compression function equal to the model's, per block. Where
  the C code loops over rounds, the proof is by invariants over the round
  index. Where it is unrolled (WjCryptLib's MD5 `STEP` sequence), the
  proof composes the straight-line rounds against the model's rounds.
  Math: the test vector, by `decide` on the model.

  Zlib-adler32's 136k calls over a 100000-byte buffer are a general
  invariant. Only the printed checksums are evaluated, by the model.

## 11. Per-program needs

The group A programs are roman, cells, arena, lcg, ptrdiff, rgb, words and
records. They need the prerequisite layer (section 1), and, for their
output loops, `Reach.loop` or their own `Reach` induction. They are
otherwise not this note's subject.

"No extra libc" below means no contract beyond the driver's `putchar`.

| Program | Fact | Needs (sections) |
|---|---|---|
| hello | line 0 = `hello, world` | printf (4.3), written text (5) |
| sieve | line 0 = `9592 primes up to 100000` | printf `%d`, array invariants (10.2), π (10.3) |
| times | line 6 = ` 7:   7  14  21  28  35  42  49` | printf with widths, exposure (3.5), `Reach.loop` |
| fizzbuzz | line 14 = `FizzBuzz` | fputs with `stdout` (4.2, 4.5), `Reach.loop` |
| wc | line 0, field 1 = `17` | getchar with the world's stdin (4.6), printf `%ld` |
| collatz-100 | line 7 = `    27  111` | printf, locals in a loop body, the `collatz-100` row (10.3) |
| strrev | line 0 = `olleh` | argv (6), strlen, puts; the corollary depends on #645 |
| listsort | last line, field 2 = `y` (or `Exits 0`) | malloc and free (4.7), `Exits` (9) |
| bcon-md5 | line 1 = `900150983cd24fb0d6963f7d28e17f72` | several units (7), memset |
| bcon-sha1 | line 1 = `a9993e364706816aba3e25717850c26c9cd0d89d` | several units, memset |
| bcon-sha256 | line 1 = `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad` | several units, memset |
| bcon-md2 | line 1 = `da853b0d3f88d99b30283a69e6ded6bb` | several units, memcpy |
| bcon-arcfour | line 0 = `bbf316e8d940af0ad3` | several units, no extra libc |
| bcon-base64 | line 5 = `Zm9vYmFy` | several units, no extra libc |
| bcon-rot13 | line 0 = `nopqrstuvwxyzabcdefghijklmNOPQRSTUVWXYZABCDEFGHIJKLM 0!~` | several units, strlen |
| wjcrypt-aes | line 0 = `69c4e0d86a7b0430d8cdb78070b4c55a` | several units, no extra libc |
| zlib-adler32 | line 0 = `11e60398` | several units |
| wjcrypt-rc4 | `Rc4Initialise(ctx, "Key", 3, 0)` then `Rc4Xor(ctx, "Plaintext", out, 9)`: `out` = `bbf316e8d940af0ad3` | library call (8), two calls (below), no libc |
| wjcrypt-md5 | `Md5Calculate("abc", 3, d)`: `d` = `900150983cd24fb0d6963f7d28e17f72` | library call (8), memcpy, memset |
| wjcrypt-sha256 | `Sha256Calculate("abc", 3, d)`: `d` = SHA-256("abc") | library call, memcpy |
| wjcrypt-sha512 | `Sha512Calculate("abc", 3, d)`: `d` = SHA-512("abc") | library call, memcpy |
| amosnier-sha256 | `calc_sha_256(d, "abc", 3)`: `d` = SHA-256("abc") | library call, memcpy, memset |
| branchless-utf8 | section 8.5's descriptor: `*c = 0x20AC`, `*e = 0`, result `buf + 3` | library call (8), the wrapper (8.5) |

**Wjcrypt-rc4 needs two calls into the library.** Its fact needs a
context that `Rc4Initialise` sets up before `Rc4Xor`. So `CallIn`
generalises to a sequence of calls on the same buffers, each at its own
symbol, with `Leaves` about the last return. The library-call PR
includes this, at about 150 more lines. Each of the other rows has one
call.

## 12. Order and sizes

The sizes are in lines of Lean, excluding generated program modules, with
fib's and hanoi's directories (about 3.6k and 3.1k lines, most of them
program-specific) as the reference. P1–P3 and #884 come first (section 1).

1. **This note.** Docs only.
2. **The statement generalisation** (`TrackerTheorems` and `scripts/tracker`;
   not trusted spec). About 700 lines of Lean and 900 of Python and tests:
   - `World` with `libc`, `envOf` with `putchar` only, `syms`, `SymsAt`,
     units lists, `UnitOpts` and `Exits`;
   - `Text.lean`, and fib and hanoi restated;
   - theorem-ast.py brought to programs.toml rows and record sources,
     with the include digests;
   - theorem-proofs.py brought to the new row fields, the fact forms and
     the math checks;
   - generate.py's `theorem_of`, collect.py's stdin digest and arguments,
     and the negative-row harness;
   - the MANIFEST and NOTICE terms for each record with a theorem.
3. **TRUSTED: stdio contracts.** `printf` with `Fmt` and `StrAt`, `puts`,
   `fputs`, and the `stdout` premise in `putchar`'s text. Also, in
   `TrackerTheorems`, the written-text `Says` and `Run` (section 5). About
   600 lines of Lean, mostly documentation, plus the render tests.
   Section 13's Q1, Q2 and Q5 come first.
4. **Stdio proof tools.** About 2500 lines:
   - the waiting lemmas and call rules for `printf`, `puts` and `fputs`;
   - the per-call precondition obligation that replaces `PreTrue`;
   - `Run` composition, `Reach.loop`, and locals in a loop body;
   - the exposure question of section 3.5.
5. **The stdio programs.** **hello** first, as the pilot of PRs 3–4, at
   about 600 lines. Then **times**, **fizzbuzz**, **collatz-100** (with
   its row and the `#ifndef`) and **sieve**, at about 1000–2500 each.
   Sieve is the largest.
6. **TRUSTED: getchar with a fixed stdin**, with its tools (about 600),
   then **wc** (about 1000).
7. **TRUSTED: memfns, malloc and free.** About 500 lines of contracts and
   1500 of tools. Then **listsort** (about 3000; it is recursive, with
   20000 heap nodes).
8. **Group C.** About 1500 lines of tools: pointer arguments for internal
   calls, and eventful function specifications (section 7). Then the
   rows, at about 1500–4000 each:
   - first those with no extra libc: **bcon-arcfour**, **bcon-base64**
     and **wjcrypt-aes**;
   - then **bcon-rot13** (strlen), **zlib-adler32**, and the Conte hashes
     (memset, memcpy), which need PR 7.

   The hashes' models are `TrackerTheorems/Math/Hash`.
9. **TRUSTED: `callTop` and `Leaves`**, with call sequences. About 400
   lines of contract and 1500 of tools: the bridge's extension to `void`
   and pointer returns and to eventful bodies, and
   `cspec_of_cImplements`. Then the rows:
   - **wjcrypt-rc4** (no libc);
   - the WjCryptLib hashes and amosnier, each its own implementation
     proof against the shared models, after PR 7;
   - **branchless-utf8**, after Q4.
10. **TRUSTED: `hostedTopArgv`**, then **strrev**, which also needs
    `strlen` and `puts` (PRs 3 and 7), once Q3 is settled.

After PR 2 lands, the trusted PRs 3, 6, 7, 9 and 10 can be reviewed in
parallel. Each program PR waits for the contracts and tools it uses.

**What touches `VerifiedCCSpec`.** Only `VerifiedCCSpec/C/Libc.lean`, or
its split:

- PR 3: the stdio contracts, `Fmt`, and the `putchar` text;
- PR 6: `getcharFrom`;
- PR 7: the memfns, `malloc` and `free`;
- PR 9: `callTop`;
- PR 10: `hostedTopArgv`.

Each is a TRUSTED PR with Codex rounds. The statement-dependency golden
(docs/TRUST.md) follows the main theorems' statements, which quantify
over every environment and name none of these definitions. So these PRs
do not change it, and each runs the existing check to confirm that. The
sample statements are not tracked there: theorem-proofs.py checks them.

`Statements.lean`, `Common.lean`, `Text.lean` and the row checks are in
`TrackerTheorems` and `scripts/tracker`. They are read as part of a sample
theorem's statement, and are not trusted spec.

**`Correctness.lean` statement text: none of these PRs changes it.** One
dependency is flagged. Strrev's machine-code corollary covers the real
run only once the argument area is outside the footprint, which in
general is #645's per-call stack ownership. That change's statement text
goes to Kim's review (section 6, Q3). Nothing else in this plan waits for
Kim, apart from Q1–Q5.

## 13. Questions, as principles

- **Q1: what a printed fact means when the library fails.**
  - Section 4.9 keeps output errors inside the contracts, and makes input
    and allocation failures premises.
  - Section 5 reads a fact from the bytes written to `stdout`, cut at the
    first failed output call.
  - That changes fib's and hanoi's published `Says`: after a failed
    `putchar`, today's attempts still count, and the new form cuts there.
  - The alternative keeps the attempt-based `Says` for putchar-only
    programs, and adds a second, written-bytes predicate for the rest.

  The proposal is one predicate for every row. Do you agree?
- **Q2: may a trusted contract's premise be widened to fit a program?**
  Fizzbuzz reads `stdout`, which `putchar`'s premise excludes today
  (section 4.2). The proposal admits reads of `stdout`, with the premise
  that it holds the library's stream and that nobody writes it. Each such
  widening is stated in docs/TRACKER.md *Theorems*. The alternative
  refuses the program until a stdio model covers `FILE` objects.
- **Q3: may a sample theorem's corollary wait on a statement change?**
  Strrev's corollary is empty for the real run if Linux's argument area
  is inside the footprint (section 6). Either publish the C theorem and a
  corollary flagged as depending on #645, or hold strrev until #645
  lands.
- **Q4: may a theorem row change what the tracker compiles?** The
  branchless-utf8 unit gains an exported wrapper (section 8.5), and
  collatz gains an `#ifndef` and a sibling row (section 10.3). The
  proposal accepts changes that leave the library's code and the default
  outputs unchanged, and records each on the row's page. The alternative
  is a statement inside the unit with no corollary, for branchless-utf8.
- **Q5: what a sample theorem does with a C17 condition that neither the
  contract nor the semantics' safety covers.** There are two:
  - `printf`'s argument types, which the contract cannot see past the ABI
    shape (section 4.3);
  - the address space for the blocks a call exposes, which an
    adversarial initial layout can exhaust (section 3.5).

  The proposals:
  - types: an AST conjunct `PrintfTyped` in the C theorem, proved per
    program. The alternative is a recorded restriction ("less defined
    than C17", decision 72), or a change to the contract format that
    gives `pre` the promoted argument types, which touches
    `VerifiedCCSpec/C/Env.lean`;
  - address space: if exposure failure is undefined behaviour, a premise
    that the startup memory leaves headroom, which the corollary
    discharges from the image's layout. The alternative is a resource
    outcome in the fact, as the stack fault is.

## 14. Left to the implementing PRs

- the exact names, and whether `World` is a structure or the environment
  takes the pieces directly;
- `homeOf`'s choice among several declaring units (section 3.1);
- whether the semantics checks alignment by address or by the block's
  recorded alignment (section 4.7);
- that `C.Linked.statics` includes function symbols (section 3.2);
- the render tests' full format list, and the run time of sieve's
  evaluation (section 10.3);
- the zero-length cases of the memory functions, with a null and a
  one-past pointer (section 4.8).
