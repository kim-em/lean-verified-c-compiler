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

## 1. Prerequisite: the pointer, array and member layer

`VerifiedCCLogic` and `TrackerTheorems/Logic` have no rules yet for
pointers, arrays or members. `pureVal` and `exec_pure` cover integer
constants, variables, arithmetic, comparisons and conversions only. Pointer
addition and subtraction, dereference, `&`, member access, compound
assignment, `&&`, pointer comparison, array decay, stores through a
pointer, local arrays, aggregate initialisers and statics with non-zero
initial data are all missing. That layer is being built in three PRs:

- P1, pointer and array reads, with rgb;
- P2, pointer comparison and subtraction, with ptrdiff;
- P3, members, stores and local arrays, with cells, words and records.

The open call-in bridge (#884, `TrackerTheorems/Logic/CallIn.lean`:
`cImplements_of_exec`) proves `C.CImplements` from an `Exec` proof of a
body.

This note does not redesign that layer. It builds on it: every contract
below is used through memory predicates of P1–P3 (a string in a block, a
byte range's contents), and the library-call form (section 8) is proved
through #884. Section 12's order and sizes count P1–P3 and #884 as done
first.

## 2. What exists today

- **Statements.** `Common.CSpecOf program P` and `Common.MachineSpecOf
  program P` (`TrackerTheorems/Statements.lean`). Both take one unit,
  linked as `[(o, program)]`, in the environment `Common.env A`.
- **The environment** (`TrackerTheorems/Common.lean`). `putchar` has
  `Libc.putchar`'s contract, every other function has `Contract.any`, and
  the top-level caller is `Libc.hostedTop`. `hostedTop` calls in once with
  no arguments and answers the return with `.exit s`.
- **The fact** (`Common.Says P`) is a property of `text`. That is the
  characters the trace's `putchar` calls pass, read from the events' own
  arguments, so a fact is about attempts, which a call may fail with
  `EOF`. The proofs show the full description `Common.Outcome out` and
  derive the fact (`says_of_outcome`).
- **Proof tools.** `Run.Reach` is total correctness through an invariant,
  except at the environment's waits, composed per function. `c_exec`
  (`VerifiedCCLogic`) handles internal silent steps, with loops cut by
  `exec_loop` (an invariant and a variant). `TrackerTheorems/Logic` has
  the call rules: internal calls, and `putchar` (`Putchar.lean`,
  `PutcharCall.lean`).
- **Function specifications.** `C.CallSpec` and `C.CImplements`
  (`VerifiedCCSpec/C/CallSpec.lean`, #239) are total correctness of one
  call in, against a precondition and postcondition over the shared view.
  `CImplements.toImage` (docs/design/IMAGE-CHECK.md, PRs 1–4) has not
  landed.
- **Program modules.** `scripts/tracker/theorem-ast.py` accepts only a
  program that is the build of one `bench/run.py` workload, with one
  source of this repository and defines only. Today those are fib and
  hanoi.

Fib already has the two-half shape that section 10 asks for. `c_run` proves
that the unit prints `output`, a Lean function of `fib`, for the whole
loop. `output_line38` then computes line 38 cheaply (`fibPair`). Hanoi has
the same shape.

## 3. The generalised statement

All four groups (stdout facts, argv, several units, library calls) use one
statement shape. The groups differ only in the environment and the
property.

### 3.1 The world and the symbol addresses

```lean
/-- What the environment of a sample theorem is fixed to. -/
structure World where
  /-- The bytes `stdin` holds (wc). -/
  stdin : List (BitVec 8) := []
  /-- How the program is started. -/
  start : Start := .main

inductive Start where
  /-- `int main(void)`, called with no arguments (`Libc.hostedTop`). -/
  | main
  /-- `int main(int argc, char **argv)` with these strings after
  `argv[0]` (section 6). -/
  | argv (rest : List (List (BitVec 8)))
  /-- One call of the exported function `sym` (section 8). -/
  | call (sym : String) (c : CallIn)

/-- The environment of `W`. `syms` gives the addresses of the named
symbols the contracts need (the `stdout` object, the entry `sym`). -/
def envOf (W : World) (syms : String → Option Nat) (A : Nat → Prop) : EnvSpec
```

`envOf` gives each libc function of section 4 its contract (others get
`Contract.any`), and gives the top-level caller by `W.start`. `Common.env A`
becomes `envOf {} (fun _ => none) A`. Fib and hanoi are restated over
`envOf` in the same PR, which is cheap because their proofs only use
`putchar`'s branch.

The contracts see memory only through the shared view, by address, with
no names (`C.SharedView`). So a contract that has to recognise a symbol
(fputs's `stdout` argument, the library call's entry) takes its address
as a parameter, `syms`. The statements tie `syms` to the program:

- **The C theorem** quantifies over `syms` that agree with the initial
  state's memory: `SymsAt c₀ syms`. Each named symbol with
  `syms s = some a` has a block in `c₀` at address `a`. The blocks these
  contracts name are shared (an exported function, an object the
  environment defines and the units use), and `C.InitMem.revealed` gives
  every shared block its address at startup.
- **The machine-code corollary** takes `syms s := Open.addrNat L s`. The
  initial state `Main.ImageStart` gives places every revealed block of a
  static object at its label's address (`Main.ImageMem`), and the pins
  (`Main.pins`) place the others. So `SymsAt c₀ (Open.addrNat L)` follows
  from `ImageStart`, and the corollary proves it once
  (`symsAt_of_imageStart`). The PR that adds `syms` first checks that
  `C.Linked.statics` includes function symbols, which the pins'
  definition suggests. If it does not, the entry's address comes from the
  pins instead, with no statement change.

### 3.2 The statements

```lean
def CSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts) (A : Nat → Prop) (c₀ : C.State × List C.Event) (syms : String → Option Nat),
    UnitOpts os units → C.openInit (srcOf Target.x86_64_linux (os.zip units)) c₀ →
    SymsAt (srcOf Target.x86_64_linux (os.zip units)) c₀ syms →
      Safe (C.openLTS (srcOf …) (envOf W syms A)) c₀ ∧
        ∀ b, Behaves (C.openLTS (srcOf …) (envOf W syms A)) c₀ b → P b

def MachineSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  -- today's MachineSpecOf with `[(o, program)]` replaced by `os.zip units`,
  -- under `UnitOpts os units`, and `Common.env A` by `envOf W (Open.addrNat L) A`
```

`UnitOpts os units` says that there is one option record per unit, each
with the C17 profile, and with pairwise distinct `unitTag`s (local labels
are qualified per unit tag, docs/design/LINKING.md). The statements
quantify over every such list, so over every optimisation level and
every tag choice, as today's quantify over every `o`. A one-unit program
is the list `[program]`.

The corollary's proof keeps today's route. `Main.compile_safe` holds for
every environment `E` whose image area covers the footprint, so it takes
`envOf W (Open.addrNat L) A` unchanged. The proof gives the C half from
`ImageStart`, as fib's `image_outcome` does. No main theorem changes.

### 3.3 How the corollary sees a contract

The machine semantics checks no contract. The corollary matches each
machine behaviour, through `Main.abiRel`, with a source behaviour in
`envOf W …`. A call out to `printf` is the source's `extCall "printf" vs
sp`, and its response's operations are equal on both sides
(`Abi.AbiMatch`'s `.extRet` case: `ops = ops'`). So the bytes the machine
run's `printf` wrote (`EnvOp.output 1 v`) are those of the source
behaviour, and the fact holds of them.

Where the real C library answers outside its contract, the source
behaviour is `Beh.envBad` at that response, and the guarantee ends there,
as for `putchar` today. So each contract is a trusted premise about glibc,
read by whoever trusts a sample theorem (docs/TRUST.md, the environment's
operations).

### 3.4 The theorems.toml row and the checks

```toml
[[theorem]]
program = "bcon-md5"
namespace = "TrackerTheorems.BconMd5"
ast = ["TrackerTheorems/BconMd5/Md5.lean", "TrackerTheorems/BconMd5/Driver.lean"]
world = "TrackerTheorems/BconMd5/World.lean"   # optional, generated: stdin, argv
file = "TrackerTheorems/BconMd5/Spec.lean"
statements = ["CSpec", "MachineSpec"]
proofs = ["c_spec", "machine_spec"]
math = ["TrackerTheorems/BconMd5/Math.lean"]   # section 10.2
```

- `ast` is a string (one unit) or a list in link order: the row's
  programs.toml `srcs`, then its `repo_srcs`, in the order collect.py
  compiles and links them. Each module defines `program`.
- `world`, when present, is generated by `theorem-ast.py` from the row's
  programs.toml `stdin` file and `args`. It defines `world : World` and
  records the SHA-256 of the stdin file. `--check` compares that digest
  and the literal.
- `theorem-proofs.py` checks that each statement is, as written,
  `Common.CSpecOf [M₁.program, …] W FACT` and then
  `Common.MachineSpecOf [M₁.program, …] W FACT`. The list must be the
  `ast` modules' programs in order, and `W` must be the `world` module's
  `world`, or `{}` with no `world`. A single-unit row may write `[program]`.

`theorem-ast.py` is generalised from bench workloads to programs.toml
rows:

- a row with `bench` keeps today's path;
- a row with `srcs`, `repo_srcs` and `defs` is compiled per unit as
  collect.py compiles it (`lean-cc -O1 -std=gnu17 DEFS -I… -c`, with the
  row's `incs`, `repo_incs` and generation directory);
- a source of a manifest record is read from `$BENCH_CACHE`, after
  bench/fetch.sh's digest check. Its module records the source's SHA-256,
  as for a repository source. `--check` reports SKIP when the cache lacks
  the record, as it does for foreign system headers.

The page shows a theorem only for results whose recorded unit digests
match. collect.py records `unit_sha256` for one source, so it is
generalised to one digest per unit.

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
   library.** A `pre` that rules out more calls than the standard does
   makes the theorem prove more, namely that the program makes no such
   call. That is sound. An `allowed` that rules out a response glibc can
   give turns that real run into `envBad`, where the theorem says
   nothing. So each excluded response is either impossible for glibc
   under the stated premises, or a named premise (section 4.9).
2. **Writes are listed, reads are not.** Every change the environment
   makes is a listed operation (docs/TRUST.md), and reads change nothing.
   So `memcpy`'s response lists the writes to the destination
   (`EnvOp.write`) and no reads. `strlen` lists nothing. Output to a
   stream is `EnvOp.output 1 v`, input is `EnvOp.input 0 v`, and the
   allocator's operations are `EnvOp.alloc` and `EnvOp.free`.
3. **Each contract gives the type** (`Contract.type`, C17 7.21.6.3p1 and
   the others) with its home unit. For a type naming `FILE` (fputs), the
   home is the unit that declares the call. `envOf` takes it from `syms`'
   companion `homes`, with unit 0 as the default. This is to be confirmed
   in the stdio PR against `ExtDefOK`.
4. **No foreign code, and the library's own state.** Every contract
   inherits `putchar`'s premises: no callback, no handler, no signal, and
   the library's private state outside modelled memory.
5. **Diverging is `False`** for every function here. Each one returns
   (`Step.envIdle` is not checked, so an idle call is still a behaviour
   the fact allows).

### 4.2 `putchar`, and `stdout` as an object

`putchar` keeps its contract. One premise changes, for fizzbuzz:
`fputs(…, stdout)` reads the object `stdout` (glibc's `extern FILE
*stdout`). The unit then uses library state, which `putchar`'s text puts
outside the contract. The amended premise reads as follows:

- the units may read `stdout`, which then becomes modelled memory, but
  may not write it;
- they may not use the stream's control object (`_IO_2_1_stdout_`);
- the library's unlisted reads of `stdout` change nothing, under rule 2.

This is a trusted text change to `Libc.putchar`'s documentation, and its
definition does not change. Section 13, Q2 asks about it.

### 4.3 `printf`, with a fixed-format subset

`Libc.printf` lives in `Libc/Stdio.lean`, with a format model
`Libc.Fmt`:

```lean
inductive Fmt.Conv | d | ld | u | lu | s | c | pct   -- %d %ld %u %lu %s %c %%
structure Fmt.Spec where (width : Nat) (conv : Fmt.Conv)  -- optional decimal width, no flags
inductive Fmt.Piece | lit (b : BitVec 8) | conv (s : Fmt.Spec)
def Fmt.parse : List (BitVec 8) → Option (List Fmt.Piece)      -- none outside the subset
def Fmt.render : List Fmt.Piece → List AbiVal → SharedView → Option (List (BitVec 8))
```

The subset is `%d %ld %u %lu %s %c %%`, each with an optional decimal
field width (right-justified, padded with spaces, C17 7.21.6.1p4, p8),
and literal bytes, a newline among them. That covers hello, sieve
(`%d`), times (`%2d`, `%3d`), wc (`%ld`) and collatz (`%6lu`, `%4d`,
`%lu`). The task also listed fizzbuzz, which calls `fputs` and `putchar`
but not `printf` (section 4.5). wc needs `%ld`, so it is in the subset.

- **`pre`:** the first argument points to a null-terminated string in a
  shared block of the view, and `Fmt.parse` of it succeeds. Each
  conversion's argument is present with the conversion's type: an `int`
  for `%d` and `%c`, a `long` for `%ld`, and so on. A `%s` argument points
  to a null-terminated string in the view. A mismatch is undefined in C17
  (7.21.6.1p9). A format outside the subset is a `pre` failure, which is
  stricter than C17 and sound by rule 1.
- **`allowed`:** the call returns. Either the output is exactly
  `Fmt.render`'s bytes as `EnvOp.output 1` and the result is their count
  as an `int`, or the result is negative (an output error, 7.21.6.3p3)
  after writing a prefix of those bytes.
- **`type`:** `int printf(const char *restrict, ...)`, variadic. The
  variadic arguments reach the contract as the call's ABI values, after
  the default argument promotions. Their shapes (`AbiVal.mk 32`,
  `AbiVal.mk 64`) give `int` and `long`. A `%s` argument's string is read
  from the shared view: the call shares the blocks its arguments reach
  (`ExposeClosure`), collatz's local format arrays included.

`Fmt.render` is a pure Lean function and is trusted as part of the
contract. Its specification is decimal rendering (`Nat.toDigits 10`, a
leading `-`, and padding), and the tests in `tests/lean` check it against
gcc on the formats the programs use.

### 4.4 `puts`

`puts(s)` (C17 7.21.7.9): `pre`, `s` points to a null-terminated string in
the view. `allowed`: either the string's bytes and then `'\n'` as
`EnvOp.output 1`, with a non-negative result, or `EOF` after a prefix of
them.

### 4.5 `fputs` to `stdout`

`fputs(s, f)` (7.21.7.4): `pre` asks for the string as for `puts`, and
asks that `f` equal the value of the object `stdout`. That value is the 8
little-endian bytes of the view at `syms "stdout"`, which the units only
read (section 4.2). A call with any other stream is a `pre` failure, which
is sound by rule 1. `allowed`: the string's bytes as `EnvOp.output 1`
with a non-negative result, or `EOF` after a prefix.

### 4.6 `getchar` with a fixed stdin

`getchar` (7.21.7.6) takes `World.stdin` as a parameter,
`Libc.getcharFrom (inp : List (BitVec 8))`. Let `k` be the number of
earlier `getchar` calls in `log`, all of them answered, since one call is
pending at a time. Then:

- for `k < inp.length`, the call returns `inp[k]` zero-extended to `int`,
  with ops `[.input 0 inp[k]]`;
- otherwise it returns `EOF` with no ops.

The statement is "on this input". A read error, or a stdin that is not
`inp`, is outside the contract (section 4.9). `world`'s stdin is
generated from the row's `stdin` file and digest-checked (section 3.4),
so wc's fact is about `scripts/tracker/classics/wc.input` as committed.

### 4.7 `malloc` and `free`

`malloc(n)` (7.22.3.4):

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

Whether the semantics checks an access's alignment against the address
or against the block's recorded alignment (`m.alloc n 1`) is checked in
the malloc PR. If it uses the block's, listsort's `struct node` accesses
need the address fact above.

`free(p)` (7.22.3.3): `pre`, `p` is null or the start of a live block the
environment's heap owns (`PtrView.blocks` with owner `.envHeap`). Any
other pointer is undefined in C17 (p2). `allowed`: no ops for null,
otherwise `[.free p]`, and the result is `void`.

### 4.8 `memcpy`, `memset` and `strlen`

These are in `Libc/String.lean`.

- **`memcpy(d, s, n)`** (7.24.2.1). `pre`: `d` and `s` point into shared
  objects with `n` bytes from each, `d`'s writable, and the two ranges
  disjoint (overlap is undefined, p2). Every source byte has an integer
  value in the view (`SharedView.byte`). That is stricter than C17 for a
  copy of indeterminate bytes or of pointer fragments without a revealed
  address, and it is sound by rule 1. `allowed`: ops
  `[.write (d+i) (s's byte i) | i < n]` in order, and the result `d`. A
  copied pointer becomes integer bytes, and a later load of them as a
  pointer recovers an exposed pointee's provenance (`Mem.Decode.ptrInts`,
  `Mem.IntToPtr`). No tracker program copies pointers.
- **`memset(d, c, n)`** (7.24.6.1). `pre`: `n` writable bytes from `d`.
  `allowed`: `n` writes of `c` truncated to `unsigned char`, and the
  result `d`.
- **`strlen(s)`** (7.24.6.3). `pre`: a null-terminated string at `s` in
  the view. `allowed`: no ops, and the result is the count as `size_t`
  (`AbiVal.mk 64`).

The units may instead reach these as builtins (`__builtin_memcpy`). Then
the semantics' own builtin applies, and no contract does. Each program's
proof uses whichever form its AST has.

### 4.9 Library failures

The contracts treat failures in two ways:

- **Output errors stay inside the contracts.** `putchar`, `printf`, `puts`
  and `fputs` may fail, and the programs ignore the result, so what they
  compute does not change.
- **Input and allocation failures are premises.** A `getchar` read error,
  and `malloc` returning null for `n > 0`, change what the program
  computes. A fact covering them would need per-program disjuncts. The
  contracts exclude them, so such a run is `envBad`, and the statement
  reads "on this input, with memory enough". So is `malloc(0)`'s
  non-null result.

Section 13, Q1 asks about this split.

## 5. The text a fact is about

Today `text` reads each `putchar` call's argument from its event, so a
fact is about attempts. A `printf` event carries only the format's
address (`extCall "printf" [ptr, …]`), and the rendered text depends on
memory the trace does not record. So the attempt of a `printf`, `puts` or
`fputs` call cannot be read from the trace.

The proposal is to read the text from the bytes the responses wrote:

```lean
/-- The bytes written to `stdout`: the `EnvOp.output 1` ops of the
responses to stdio calls, in order, up to and including the first
response that reports an error (a negative or `EOF` result). -/
def written (tr : List Event) : List Char
/-- Whether the trace has a stdio response that reports an error. -/
def StdioFailed (tr : List Event) : Prop

def Says (P : List Char → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ (¬ StdioFailed tr ∧ P (written tr)) ∨
      (StdioFailed tr ∧ ∃ T, P T ∧ Bytes T ∧ written tr <+: T)
  | .envBad tr => ∃ p e T, tr = p ++ [e] ∧ P T ∧ Bytes T ∧ written p <+: T
  | .diverge tr => (∃ p f vs sp, tr = p ++ [.extCall f vs sp] ∧ IsStdio f) ∧
      ∃ T, P T ∧ Bytes T ∧ written tr <+: T
  | _ => False
```

- With no error, the fact is about exactly what was written.
- With an error, what was written up to the first error is a prefix of a
  text with the fact.
- A `putchar` success writes its argument, so fib's and hanoi's
  `Outcome` implies the new `Says`. Their facts are reproved through a new
  `says_of_outcome`, with no change to their C-side proofs.

This changes the meaning of the two published statements. Today, after a
failed `putchar` the later attempts still count; the new form cuts at the
first failure. Section 13, Q1 asks about it. The alternative keeps `Says`
for putchar-only programs and adds a second predicate, `SaysWritten`, for
the others. That gives two fact forms on the page.

## 6. argv: `main(argc, argv)` with fixed arguments

`Start.argv rest` gives `Libc.hostedTopArgv rest` as the top-level caller,
in `Libc.lean`. Its first response is a `callIn` with
`args = [.mk 32 argc, .mk 64 p]` whose operations allocate and write, and
read nothing. In the view after those operations, the following hold:

- there is a writable shared block at `p` of `8 * (argc + 1)` bytes;
- its element `j` (8 little-endian bytes) is the address `q_j` of a
  writable shared block holding string `j` and a null byte;
- its last element is 0;
- the strings are `argv0 :: rest`, for any `argv0` without a null byte
  (the program name is not fixed, C17 5.1.2.2.1p2);
- `argc < 2^31`.

The return and the `.exit` are as in `hostedTop`. This is the closed
semantics' `C.ArgsMem` (`VerifiedCCSpec/C/Args.lean`), made by the
environment's operations in the open semantics. The strings are
modifiable, as 5.1.2.2.1p2 asks, and strrev reverses them in place.

A load of `argv[i]` reads integer bytes as a pointer. That gives the
exposed string block's provenance (`Mem.Decode.ptrInts`,
`Mem.IntToPtr`), so the program's accesses are defined.

Strrev's row passes programs.toml's `args` (`["hello", "lean-cc"]`) as
`rest`. The fact is line 0 = `olleh`.

**The machine-code corollary has a dependency.** The corollary's image
area covers `[stackLo - 16, top)` (`Open.footprint`). Linux places the
argument strings and the `argv` array on the initial stack, above
`main`'s frame. If they fall inside the footprint, the startup's
allocations there are `EnvBadOps.allocBad`. The real run's source
behaviour is then `envBad` at the first event, and the corollary says
nothing about it. Whether a loaded state exists whose `st.top` lies below
the argument area is a loader question. The general fix is the per-call
stack ownership of docs/design/CODE-MODELS.md §10, *The caller's objects
on the same stack* (#645), whose statement text goes to Kim's review. The
strrev PR checks this first, and either states the C theorem with the
corollary marked as depending on #645, or waits for #645. Section 13, Q3
asks which.

## 7. Several units (group C)

Section 3.2's `CSpecOf` over `units` already covers group C: the bcon-*
drivers (a Conte library unit and our driver), wjcrypt-aes and
zlib-adler32. The programs.toml row's `srcs` and `repo_srcs` give the
units in link order. The calls between units are internal calls in the
linked program, `C.Linked.funDefs` over all units, and the existing
internal-call rules (`Logic/Call*.lean`) cover them once the function
specifications name each callee's unit and bindings
(`VerifiedCCLogic/FunSpec.lean`'s `bindingsOf`).

The units call `memset`, `memcpy` and `strlen` (section 4.8), or no libc
function (arcfour, base64, wjcrypt-aes). The drivers print with
`putchar`.

The proof splits along the units. Each library function gets an internal
`FunSpec` whose postcondition is a Lean function (MD5's compression and
padding, section 10). The driver's proof composes them. The library's
FunSpecs are reused by group D's statements over the same library (the
WjCryptLib units), where the library's unit and bindings are the same.

## 8. Library calls (group D)

The statement for group D is: "calling F on this input leaves this
output in memory".

### 8.1 The caller

`Start.call sym c` gives `Libc.callTop (syms sym) c` as the top-level
caller, in `Libc.lean`. Here `c : CallIn` lists:

- the buffers, each with its size and its initial bytes (`Option (BitVec
  8)` per byte: `none` for a buffer left uninitialised, such as the
  output);
- the argument list: each argument a buffer's address plus an offset, or
  a scalar of a given width.

`callTop fa c`'s first response is a `callIn` at exactly `fa`. Its
operations allocate the buffers in order (`.alloc a_i n_i`) and write
their initial bytes, and read nothing. Its arguments are `c`'s, with the
addresses `a_i` (`AbiVal.mk 64 (a_i + off)`). After the `retOut` no
further response is allowed, so the environment may only stop. A trace
ends with the return.

The contract recognises F by address, `syms sym`, which section 3.1 ties
to F's block in the C theorem and to `Open.addrNat L sym` in the
corollary. So the call goes to F, though the unit exports several
functions (`Md5Initialise`, `Md5Update`, `Md5Finalise`, `Md5Calculate`).

The buffers are the environment's heap objects, outside the image area,
so the call needs no caller-owned stack (#645).

### 8.2 The final-memory predicate

```lean
/-- The call of `c` returned `r`, and its snapshot `Q`. -/
def Leaves (c : CallIn) (Q : List Nat → Option AbiVal → Snapshot → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ ∃ fa args ops lo top t r sn,
      tr = .callIn fa args ops lo top :: t ++ [.retOut r sn] ∧ Q (allocAddrs ops) r sn
  | .envBad _ => True
  | .diverge tr => ∃ p f vs sp, tr = p ++ [.extCall f vs sp]
  | _ => False
```

Here `allocAddrs ops` lists the addresses the call's operations allocated,
in order, so `Q` can say where each buffer is. Wjcrypt-md5's fact, for
example, is `Q bases _ sn := ∀ i < 16, sn (bases[2]! + i) = some digest[i]`,
with buffer 2 the digest's. In the source, the snapshot holds each shared
live byte where that byte has an integer value (`Mem.SnapOK`). So the
proof gets `Q` from the memory at the return, which the function's
postcondition describes.

Branchless-utf8's fact also needs the result (`buf + 3`), so `Q` sees `r`.

### 8.3 What the corollary says about memory

`Abi.AbiMatch` equates a `retOut`'s snapshot with the machine's data
memory at the return (`mem = X64.byte d.dmem`), and the `callIn`'s
operations with the machine event's. So the corollary's matched source
behaviour gives `Q` of the machine's own memory, at the buffers its
caller allocated, at the moment F returns. Nothing is claimed about
bytes outside the buffers, and nothing after the return.

### 8.4 The proof, through `CImplements`

The proof of a group-D statement goes through #884:

1. A `CallSpec` whose `pre` is `callTop`'s entry, read in the shared view,
   and whose `post` is `Q`, gives `CImplements L E sym spec`, from
   `cImplements_of_exec` and an `Exec` proof of F's body.
2. One generic lemma, `TrackerTheorems/Logic/CallTop.lean`:
   `cspec_of_cImplements`. From `CImplements` for `sym` and
   `SymsAt c₀ syms`, it gives every behaviour from `openInit` under
   `callTop (syms sym) c`, with no undefined behaviour, `Leaves c Q`.
   The steps are: the startup wait; the one `callIn`, where `SymAddr`
   comes from `syms`; `CallInTotal` of the invocation; and the final wait.

The corollary is then section 3.2's, through `compile_safe`. It does not
need `CImplements.toImage` (docs/design/IMAGE-CHECK.md), which would give
a per-call guarantee for any caller. That is more than a sample theorem
states.

### 8.5 branchless-utf8: the decoder is `static`

`utf8_decode` is `static`, and the tracker's unit
(`scripts/tracker/packages/branchless-utf8/unit.c`) includes `utf8.h`
and nothing else. So no function is exported, and no caller, the
corollary's included, can reach the decoder. A statement inside the unit
is possible as a `FunSpec` of the static function. It has no
machine-code corollary, because there is no entry to call.

The proposal is a wrapper in the unit: `unit.c` gains one exported
function of ours that calls the decoder and returns its result:

```c
void *vcc_utf8_decode(void *buf, uint32_t *c, int *e) { return utf8_decode(buf, c, e); }
```

The library's code is unchanged, and the tracker then compiles a reachable
decoder. An unused static function need not be emitted at all, so today
the row may compile no decoder code. The statement calls
`vcc_utf8_decode`. Section 13, Q4 asks about it, because it amends the
packaging rule for that row ("nothing else").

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
`fun b => Says P b ∧ Exits 0 b`. The statements are monotone in `P`
(`CSpecOf.mono`), and the corollary pairs one source behaviour with both
conjuncts. The status is the 32 bits passed to `exit`, as `hostedTop`
records them. The host observes their low 8 bits (C17 7.22.4.4p5,
`hostedTop`'s documentation).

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
- `Math.lean`: the featured fact about the model, such as
  `Piece '\n' 0 "9592 primes up to 100000" (sieveOut 100000).toList`. It
  imports only `Model.lean` and `TrackerTheorems/Math/*`.
- the proof modules: `c_run : CSpecOf … (Outcome (sieveOut 100000))` by
  invariants, then `c_spec` and `machine_spec` from `c_run` and the fact,
  as today.

The row's `math` field names `Math.lean`. `theorem-proofs.py` checks that
its import closure has no module of `VerifiedCCSpec`, `VerifiedCC`,
`Main` or `VerifiedCCLogic`. So the math half cannot run the semantics.
Running the model (the Lean function) by `decide` stays possible, and is
the intended cheap route where the instance is small. `native_decide` is
excluded by the standard-axioms check.

### 10.2 The reusable pieces

**Per libc function**, beside the contract:

- **The model.** `Fmt.render` (section 4.3), with lemmas that tie it to
  Lean's `toString` (`render_d : render [conv ⟨0, .d⟩] [.mk 32 n] V =
  some (toString n.toInt).bytes`, width padding, `%s` from a string in
  memory).
- **A waiting lemma** (`Logic/<F>.lean`, as `Logic/Putchar.lean` is): the
  steps of the environment at a pending call, under the contract. It
  idles, breaks the contract, or returns as allowed.
- **A call rule** (`Logic/<F>Call.lean`, as `PutcharCall.lean` is): from
  a state about to call F with the precondition stated in P1–P3's memory
  predicates, a `Reach` step to the continuation. The rule carries the
  effect on memory (`memcpy` sets the destination's bytes, `malloc`
  gives a fresh block of the size), the result, and the trace's new
  events as `Prints s evs`. That generalises `Writes`: the events of
  stdio calls that write `s`.
- **Output composition.** `Prints.append`, and `says_of_outcome`
  over `written` (section 5).

**Loops.** `exec_loop` cuts a silent loop with an invariant and a
variant. Sample programs loop over calls with events: sieve's marking loop
is silent, but its count is printed after it, and times, collatz and
fizzbuzz print inside their loops. The infrastructure adds:

- **`Reach.loop`.** A loop rule at the `Reach` level whose invariant is
  over the iteration index `i`, the memory and the trace so far. The
  usual invariant is "the trace so far `Prints (out i)`", with `out i` the
  model's output for the first `i` iterations. So the C half proves the
  output is the model's for every `i`, and never unrolls.
- **Locals in a loop body.** collatz's `for` body declares `int k`, which
  `exec_loop` does not cover yet ("a loop whose body declares locals").
  The rule binds and frees the body's locals per iteration.
- **Array invariants.** Statements of the form "bytes `[0, i)` of block
  `b` are `f 0, …, f (i-1)`", with read and write rules, come from P3 and
  are used as loop invariants (sieve's `composite`, the hash state
  arrays).

### 10.3 Examples

- **sieve.** `c_run`: after the outer loop's iteration `i`, `composite[k]
  = 1` exactly for the `k ≤ N` with a prime factor below `i` other than
  `k` itself, and `count = π(i - 1)`. At the end the program prints
  `sieveOut N = s!"{π N} primes up to {N}\n"`. Math: `π 100000 = 9592`.
  π is defined in `TrackerTheorems/Math/Prime.lean` (there is no Mathlib
  in this project). The value comes from a sieve over a `Nat` bitmask,
  proved equal to π and evaluated by `decide`, where the kernel's GMP
  acceleration of `Nat.lor`, `Nat.shiftLeft` and `Nat.testBit`-style
  operations keeps it cheap. Its run time is measured in the sieve PR.
  The trial-division definition is the fallback.
- **collatz.** The tracker's `scripts/tracker/classics/collatz.c` is not
  shared with bench/micro. `bench/micro/collatz.c` is a separate file (the
  micro suite's, `putchar` only, a limit of 1000000, printing only the longest start and its steps).
  The tracker's program is not a `bench/run.py` workload either. Its
  `LIMIT` is an unconditional `#define`. The proposal:
  - guard it as `#ifndef LIMIT` / `#define LIMIT 100000` / `#endif`. The
    default build's output is unchanged, and so is the row's gcc
    comparison;
  - add a programs.toml row `collatz-100`, a copy of `collatz` with
    `defs = ["-DLIMIT=100"]`, whose run is compared with gcc's like every
    row;
  - put the theorem on `collatz-100`.

  No benchmark changes. The model is `steps n` (with fuel, proved to
  terminate below 100 by evaluation) and the records list. Math: line 7
  is `    27  111`, and the last line is `longest below 100: 97 (118
  steps)`. Both are by `decide` on 99 starts, the largest value being 9232
  (from 27). The C half's invariant is over general `n`. It needs only
  that each start's trajectory stays below 2^64, which the model gives.
- **wc.** The model is a fold over `World.stdin`, and the math
  evaluates it on the 90 bytes.
- **group C and D hashes.** The model is the algorithm's Lean definition
  (MD5 per RFC 1321, SHA-256 per FIPS 180-4, and so on). The C half
  proves each compression function equal to the model's, per block, by
  invariants over the round index. Math: the test vector by `decide`.
  Zlib-adler32's 136k calls over a 100000-byte buffer are a general
  invariant. Only the printed checksums are evaluated, by the model.

## 11. Per-program needs

The group A programs below need only the prerequisite layer (section 1),
and are not this note's subject. They are roman, cells, arena, lcg,
ptrdiff, rgb, words and records.

| Program | Fact | Needs (sections) |
|---|---|---|
| hello | line 0 = `hello, world` | printf (4.3), written text (5) |
| sieve | line 0 = `9592 primes up to 100000` | printf `%d`, array invariants (10.2), π (10.3) |
| times | line 6 = ` 7:   7  14  21  28  35  42  49` | printf with widths, `Reach.loop` |
| fizzbuzz | line 14 = `FizzBuzz` | fputs with `stdout` (4.2, 4.5), `Reach.loop` |
| wc | line 0, field 1 = `17` | getchar with `World.stdin` (4.6), printf `%ld` |
| collatz-100 | line 7 = `    27  111` | printf, locals in a loop body, the `collatz-100` row (10.3) |
| strrev | line 0 = `olleh` | argv (6), strlen, puts; the corollary depends on #645 |
| listsort | last line, field 2 = `y` (or `Exits 0`) | malloc and free (4.7), `Exits` (9) |
| bcon-md5, -sha1, -sha256 | line 1 = the digest of `abc` | several units (7), memset |
| bcon-md2 | line 1 | several units, memcpy |
| bcon-arcfour, bcon-base64, wjcrypt-aes | line 0, 5 or 0 | several units, no libc call |
| bcon-rot13 | line 0 | several units, strlen |
| zlib-adler32 | line 0 = `11e60398` | several units |
| wjcrypt-rc4 | `Rc4Xor` output bytes | library call (8), no libc call |
| wjcrypt-md5, -sha256, -sha512, amosnier-sha256 | digest bytes | library call (8), memcpy, memset |
| branchless-utf8 | `*c = 0x20AC`, `*e = 0`, result `buf + 3` | library call (8), the wrapper (8.5) |

## 12. Order and sizes

The sizes are in lines of Lean, excluding generated program modules, with
fib's and hanoi's directories (about 3.6k and 3.1k lines, most of them
program-specific) as the reference. P1–P3 and #884 come first (section 1).

1. **This note.** Docs only.
2. **The statement generalisation** (`TrackerTheorems` and `scripts/tracker`;
   not trusted spec). It adds `World`, `envOf` with no new contracts,
   `syms`, `SymsAt`, units lists, `UnitOpts` and `Exits`. Fib and hanoi
   are restated. It also brings theorem-ast.py to programs.toml rows and
   record sources, theorem-proofs.py to the new row fields and the `math`
   import check, and per-unit digests to collect.py. About 600 lines of
   Lean and 600 of Python and tests.
3. **TRUSTED: stdio contracts.** `printf` with `Fmt`, `puts`, and
   `fputs`; the `stdout` premise in `putchar`'s text; the written-text
   `Says` (section 5). About 500 lines of Lean, mostly documentation,
   plus the render tests. Section 13, Q1 and Q2 come first.
4. **Stdio proof tools.** The waiting lemmas and call rules for
   `printf`, `puts` and `fputs`, `Prints`, `Reach.loop`, and locals in a
   loop body. About 2000 lines.
5. **hello**, the pilot of PRs 3–4. About 600 lines. Then **times**,
   **fizzbuzz**, **collatz-100** (with its row and the `#ifndef`), and
   **sieve**, at about 1000–2500 each. Sieve is the largest.
6. **TRUSTED: getchar with a fixed stdin**, with its tools (about 600),
   then **wc** (about 1000).
7. **TRUSTED: memfns, malloc and free.** About 400 lines of contracts and
   1200 of tools. Then **listsort** (about 3000; it is recursive, with
   20000 heap nodes).
8. **Group C.** First the libc-free ones: **bcon-arcfour**,
   **bcon-base64**, **wjcrypt-aes**. Then **bcon-rot13** (strlen),
   **zlib-adler32**, and the Conte hashes (memset, memcpy). About
   1500–4000 each. The hashes share the model library
   `TrackerTheorems/Math/Hash`.
9. **TRUSTED: `callTop` and `Leaves`**, and `cspec_of_cImplements`. About
   300 lines of contract and 600 of the lemma. Then **wjcrypt-rc4** (no
   libc), the WjCryptLib hashes and amosnier (reusing group C's models),
   and **branchless-utf8** after Q4.
10. **TRUSTED: `hostedTopArgv`**, then **strrev**, once Q3 is settled.

PRs 2, 3, 6, 7 and 9 can be reviewed in parallel once 2 has landed. The
program PRs follow their own prerequisites.

**What touches `VerifiedCCSpec`.** Only `VerifiedCCSpec/C/Libc.lean` (or
its split): PR 3 (the stdio contracts, `Fmt`, and the `putchar` text),
PR 6 (`getcharFrom`), PR 7 (memfns, `malloc` and `free`), PR 9
(`callTop`) and PR 10 (`hostedTopArgv`). Each is a TRUSTED PR with Codex
rounds and the statement-dependency golden updated. `Statements.lean`,
`Common.lean` and the row checks are in `TrackerTheorems` and
`scripts/tracker`. They are read as part of a sample theorem's statement,
and are not trusted spec.

**`Correctness.lean` statement text: none of these PRs changes it.** One
dependency is flagged. Strrev's machine-code corollary covers the real
run only once the argument area is outside the footprint, which in
general is #645's per-call stack ownership. That change's statement text
goes to Kim's review (section 6, Q3). Nothing else in this plan waits for
Kim, apart from Q1–Q4.

## 13. Questions, as principles

- **Q1: what a printed fact means when the library fails.** Section 4.9
  keeps output errors inside the contracts and makes input and allocation
  failures premises. Section 5 reads a fact from the bytes written to
  `stdout`, cut at the first failed stdio call. That changes fib's and
  hanoi's published `Says`: after a failed `putchar`, today's attempts
  still count, and the new form cuts there. The alternative keeps the
  attempt-based `Says` for putchar-only programs and adds a second,
  written-bytes predicate for the rest. The proposal is one predicate for
  every row. Do you agree?
- **Q2: may a trusted contract's premise be widened to fit a program?**
  Fizzbuzz reads `stdout`, which `putchar`'s premise excludes today
  (section 4.2). The proposal narrows the premise to writes of `stdout`
  and uses of the stream's object, and states each such widening in
  docs/TRACKER.md *Theorems*. The alternative refuses the program until a
  stdio model covers `FILE` objects.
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

## 14. Left to the implementing PRs

- the exact names, and whether `World` is a structure or the environment
  takes the pieces directly;
- `Contract.type`'s home unit for `FILE`-typed functions (section 4.1,
  rule 3);
- whether the semantics checks alignment by address or by the block's
  recorded alignment (section 4.7);
- that `C.Linked.statics` includes function symbols (section 3.1);
- the render tests' format list, and the run time of sieve's evaluation
  (section 10.3).
