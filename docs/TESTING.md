# Differential and ABI testing

PLAN.md, *Testing*, items 1 (differential testing) and 2 (ABI interop),
for milestone 3 (the first slice: `int`, pointers, functions, `if`/`while`,
globals and external calls, as `VerifiedCCSpec/Frontend/Slice.lean` decides
it). The harnesses are ready before `lean-cc` compiles C. Until it does,
they run against gcc as a self-test and must detect deliberately injected
faults. As soon as `lean-cc` has the frontend and the slice check, every
generated program and every corpus file is checked with it. Once
`lean-cc` compiles C they test it automatically: `tests/run.sh` and the
nightly job switch over on their own, with no change to the scripts.

| Script | Does |
|---|---|
| `tests/difftest/gen_slice.py` | seed-reproducible generator of first-slice programs |
| `tests/difftest/gen_ints.py` | the integer-types part of the generator (feature `ints`) |
| `tests/difftest/rt.c` | the environment of those programs: their external functions (always built by gcc) |
| `tests/difftest/difftest.py` | `run` a seed range against the reference; `corpus` (in-slice corpus files); `slice` (the real slice check of generated programs); `check` (the interestingness test); `reduce`; `probe`; `sanitizers` |
| `tests/difftest/reduce.py` | test-case reduction: cvise or C-Reduce if installed, else a built-in line-based reducer |
| `tests/difftest/check_slice.py` | lexical approximation of the slice check, used only when the real one is unavailable |
| `tests/difftest/fault_cc.py` | a deliberately wrong compiler (a gcc wrapper with one injected fault), for the self-tests |
| `tests/difftest/fake_interp.py` | a stand-in for the interpreter hook, for the self-tests |
| `tests/difftest/harness.py` | shared helpers: the compiler under test, the slice check, running commands, seed ranges, sanitizer detection |
| `tests/difftest/harness_test.py` | unit tests of the harnesses' pieces, run by the quick mode |
| `tests/difftest/quick.sh` | quick mode and self-tests, run by `tests/run.sh` |
| `tests/abi/gen_abi.py` | seed-reproducible generator of caller/callee pairs and their probes |
| `tests/abi/abi.py` | `run` a seed range in all four combinations and the delivery path; `slice`; `one` (a single combination, for the self-tests); `narrow` and `varargs`, the narrow-integer and varargs calls tests |
| `tests/abi/abi_rt.c`, `tests/abi/abi_asm.S` | the ABI tests' driver and hand-written assembly helpers |
| `tests/abi/narrow/` | the narrow-integer ABI test: `narrow.c` (under test), `probe.c`, `dirty.S` and `ext.S` (gcc) |
| `tests/abi/varargs/` | the varargs calls ABI test: `caller.c` (under test), `callee.c` and `al.S` (gcc) |
| `tests/abi/quick.sh` | quick mode and self-tests, run by `tests/run.sh` |

Every script, generator and runtime file is original work. No third-party
program generator is fetched (see *Third-party generators*); the
third-party test inputs are the c-testsuite corpus and the listed test
files of the pinned lean-c-frontend (see *Corpora*), and the pinned real
projects the build-systems tests build, expat, zlib and inih (*Build
systems*); `tests/run.sh`'s Lake area also uses a separately pinned
Lean release, `tests/MANIFEST`'s `[lean-toolchain-v4-37-0]`
(docs/DRIVER.md, *Lean's Lake*). The workflows also fetch pinned
third-party tools: CI and the nightly `long` job fetch actionlint
(*Nightly*), and the nightly `cerberus` job clones and builds Cerberus (`docs/design/CERBERUS-WITNESS.md`).
The differential and ABI harnesses always run Python as `python3 -I`.

## The compiler under test

Both harnesses take the compiler under test from `--cc`, else
`$CC_UNDER_TEST`, else `.lake/build/bin/lean-cc`. The value is split as a
shell command line, so it may carry flags (`CC_UNDER_TEST="gcc -O2"`).
A lean-cc from another revision is checked with the harness of that
revision: the harness recognises the driver's refusals by their exact
messages, which change as refusals are retired (#1135). The
harness invokes it in two ways:
- `CC -c FILE.c -o FILE.o`, the object then linked by gcc with the
  gcc-built runtime;
- `CC FILE.c... RUNTIME.o... -o EXE`, the compiler's own link: the
  *delivery path*. PLAN.md, *Testing* item 6, makes the linked-image check
  part of it (`lean-cc` fails if the linked image does not match), so
  every program is also delivered this way and the delivered executable
  is run and checked too. This exercises the check on every compiled
  program; the check's own ability to reject a bad image is tested with
  the check itself.

### Code model

Milestone 3's code model is non-PIC code in non-PIE executables, whatever
the host gcc's default. Both harnesses pass `-fno-pie` to every compile
(the reference, the compiler under test, `rt.c`, `probe.c` and the ABI
support objects, the sanitizer and init-guard builds) and `-no-pie` to
every link (gcc's links and the compiler under test's own delivery
link): on a gcc that defaults to PIE, a PIE link would otherwise reject
the compiler under test's valid non-PIE objects (`R_X86_64_32`
relocations). The flags are `harness.CODE_MODEL_CC` and
`harness.CODE_MODEL_LD`; the summaries record `"code_model": "non-pie"`.
PIE and then PIC shared libraries are later code-model slices (PLAN.md,
milestone 6), which will add their own mode here. The self-tests
simulate a PIE-default gcc (a wrapper first on `PATH`) with a compiler
under test that emits non-PIE code, which both harnesses must pass.

`difftest.py probe` compiles a one-line program. It exits:
- 0 if that works;
- 3 if the compiler is `lean-cc` refusing C input with its milestone-1
  diagnostic ("compiling C requires lean-c-frontend, which is not yet
  available");
- 4 if it is `lean-cc` with the frontend and slice check but no code
  generation: the program is accepted by the slice check, and then
  refused with "in the first slice, but code generation for C is not
  implemented yet" (`Driver/Main.lean`, milestone-3 intake);
- 1 on anything else.

A refusal counts only with `lean-cc`'s error exit (1) as well as the
message: a crash, a timeout or another status after either message is
exit 1, so a broken compiler is never skipped.

The quick modes and the nightly job skip running the compiler under
test's code *only* on exit 3 or 4. Since milestone 3, `lean-cc` compiles
C through the verified pipeline (`compileUnit`) and gives neither
refusal, so its probe exits 0 and the compiler under test runs on every
seed and corpus: any failure to compile a generated program counts as a
failure. (The two refusals stay recognised, so that an older `lean-cc`
given as `--cc` is still skipped, never passed; a changed refusal
message fails rather than skips.)

### The slice check

The authority on whether a program is in the first slice is the slice
check itself: `lean-cc -fsyntax-only FILE.c`, which runs lean-c-frontend
and the driver's checks of the source domain and nothing else: the
frontend's own checker (`WellTyped`), the driver's source checks (its
refusals: the prechecks of the elaborated unit in `Driver/Frontend.lean`,
the constant-overflow, folded-remainder, static-initialiser
(`Driver/BoolInit.lean`) and attribute checks among others, the whole
sequence being `Driver/Frontend.lean`'s `frontendSliceFull`; the harness
recognises only some of their messages, listed below), and
`Compile.sourceCheck`, the predicates compilation itself decides: the
first slice (`VerifiedCCSpec/Frontend/Slice.lean`), its bounds
(`Bounds.check`, so a well-formed C17 definition can still be outside it,
for example one with more parameters than the bound), its symbol names
(`Names.check`) and the facts `Typed` and `Scoped` (Driver/Frontend.lean).
`-fsyntax-only` and compilation share this source-intake decision
(`sourceCheck_ok_iff` characterises the Lean intake predicate), but not
every check compilation makes: a check of the output that follows
intake (the `hiddenLibrarySymbol` refusal of a library symbol under
`-fvisibility=hidden`, tests/visibility) can still refuse a source that
`-fsyntax-only` accepts. The slice checker
is `--slice-check`, else `$SLICE_CHECK`, else `.lake/build/bin/lean-cc`.
It runs in the compiles' code model (`harness.CODE_MODEL_CC`, `-fno-pie`,
given after the file), whatever the checker's default: the verdict
depends on it, since the model's flags select the preprocessor's
`__PIE__` and `__PIC__`, and so the source (and a caller that chooses a
PIC model gets the PIC compile's refusal of an external function's
address, `[driver.fn-addr-pic]`).
`harness.probe_slice` requires it to accept an in-slice probe and to
reject an out-of-slice one (a `long double` function) with a `[slice.*]`
diagnostic. `--slice auto` (the default) uses it when it is available and
otherwise falls back to `check_slice.py`, a lexical approximation
(keywords, literals, punctuators, casts, function-pointer declarators);
`--slice on` requires it. The quick modes and the nightly job use
`--slice on` as soon as `lean-cc` has the frontend (probe exit 0 or 4), so
from then on:
- every generated program (`run`, `slice`), every ABI caller/callee pair,
  and every candidate of a reduction is checked with it. A generated
  program outside the slice is `out-of-slice`, a failure (a generator
  bug), and never a compile failure of the compiler under test;
- corpus files are selected with it.

A file is out of the slice only if the checker exits 1 with at least one
`file:line:col: error:` diagnostic (the path is printed unquoted, so it
may contain spaces), or exits 1 with lean-cc's own refusal. A refusal is
the frontend's warnings and notes, if any, then exactly one
`lean-cc: LOCATION: MESSAGE` line (the driver stops at a unit's first
refusal), then the summary `lean-cc: 1 of 1 C inputs rejected` (the
harness gives the checker one C input). The line
must be one of the driver's subset refusals, compared in full with its
text in `Driver/Frontend.lean` or `Driver/FnAddr.lean` (`harness.subset_reason`). The driver
does not print them as diagnostics. One comes before elaboration, and
may follow a preprocessing error (an `#error` after the include, say),
which then decides as the diagnostic rule below says:
- a C99 unit that reads the system `<threads.h>` (C11's thread support
  library, which C99 does not have; decision 70(b)), located at the
  input's path.

The others are refusals of units that lean-c-frontend accepted
(`frontendSlice`):
- an overflowing constant, or an overflow check that could not be
  completed, or an explicit hidden visibility on a C library name
  (`[driver.hidden-library]`, which `-c` also prints for a name hidden
  otherwise), located at the input's path;
- a folded `%`, or a static initialiser's token that
  `Driver.BoolInit` refuses (one that may form a pointer or convert one
  to `_Bool`, an identifier it does not admit, or any identifier or
  `__builtin_offsetof` in a unit with a scope hazard), or the address of
  a function with external linkage in a PIC compile (`Driver.FnAddr`,
  `[driver.fn-addr-pic]`), located at `FILE:L` or `FILE:L:C`.

The diagnostic rule comes first, unchanged from before: any
`file:line:col: error:` line with exit 1 is a rejection, whoever printed
it, unless the run is a driver failure (below). The refusal rule
applies only to runs without such a line. In that rule, whatever a path
or a `#line` name holds, it cannot turn a failure into a rejection. lean-cc prints `#line` names raw, so they may contain any
text, newlines included. Where a name could make the output ambiguous,
the check fails closed and the run is a checker error:
- the refusal's `FILE` holds `: `;
- a `lean-cc: ` line precedes a warning;
- anything other than the summary follows the refusal.

The driver's other errors are checker errors, and so is any run where
a `lean-cc: PATH: ` line is one of the driver's failure messages,
recognised by its fixed start or end (`harness.driver_failed`, checked
before the diagnostic rule). A diagnostic that only quotes such words,
whether a frontend warning or an error at a `#line` name that starts
`lean-cc: `, is not one. Those errors include a failed
preprocessor probe, whose message may quote an `error:` diagnostic; the
frontend's checker rejecting its own output, unless the intake refuses the
pruned program (since fn-ptr F3a the driver then reports the intake's
diagnostics, `Compile.sourceCheck`'s, of Slice, Bounds and Names alike,
`Driver/Frontend.lean`, a rejection like any other: `[slice.type]` for a
qualified function type the frontend keeps, as in `typedef int FT(int);
const FT *p;` with `p(1)`, C17 6.7.3p9; the qualifier it drops, in `extern const FT f;`,
is c17-163's, lean-c-frontend#384); and an internal error. The startup probe's out-of-slice program must be
rejected by the same rule, with a `[slice.` diagnostic (`slice` exits 1
for rejections and 2 for checker errors; the self-tests' generated,
prototyped `+fnptr` programs are accepted since fn-ptr F3b-i, while the
reducer self-test's unprototyped `int (*p)() = g;` stays outside the
real intake). Any other failure of the checker (a
death by signal, a timeout, a launch failure, another exit status, a
failure without a diagnostic) is `slice-check-error`, a failure of the
run: a broken checker can never silently remove programs or corpus files
from a run.

## Differential testing (PLAN.md, *Testing* item 1)

### The generator

`gen_slice.py --seed N [--size small|medium|large] [--features ±name,...]`
writes one translation unit to standard output. The output depends only
on `GENERATOR_VERSION`, the seed, the size and the feature set (Python's
`random.Random(seed)`, whose sequence is stable across Python versions for
the methods used). `GENERATOR_VERSION` is bumped whenever a change alters
the output for some seed, so recorded seed ranges keep their meaning. Every
summary and every case records the version.

**Slice restriction.** The programs use only `int`, `int *`, `void` (as a
return type), one-dimensional `int` arrays (global and local, with
initialisers), functions (up to eight parameters), `if`/`else`, `while`,
`return`, globals (`static` and external, initialised or not, and global
pointers initialised with addresses), and direct calls of named
functions, including external ones. There is no function pointer (the
`+fnptr` feature below adds them), no
other type, no
cast, no pointer subtraction, no string, character or floating literal,
and no varargs (the program defines no variadic function and calls
none); with the default feature set there is also no `switch` and no
`goto` (`+switch` and `+goto` add them; issue #78). This is the first slice as `VerifiedCCSpec/Frontend/Slice.lean`
decides it, and the real slice check confirms it (*The slice check*); the
quick mode, when the frontend is available (`real_slice`), applies it to 1440 generated programs (120 of them with `+loops`, 120 with `+switch,+loops`, 120 with `+goto,+switch,+loops`, 120 with `+bits,+loops,+switch`, 120 with `+memcpy,+loops,+switch`, 120 with `+voidptr,+loops,+switch`, 120 with `+const,+loops,+switch`, 120 with `+strinit,+loops,+switch` and 120 with `+fnptr,+loops,+switch`) in its batches, and one more, medium seed 5 with `+fnptr,+loops,+switch` (of the differential `cut-fnptr` run, and run again alone, where it must agree; built by gcc with an execution marker on each call form, it must execute both), pinned beside large seed 0 of the `+fnptr` batch for the forms they must exercise (a call of `dt_apply`, a function-pointer local called indirectly), and the lexical check, in its
shell batches, to 240 (the default programs of 40 seeds at three sizes,
and the 120 large `+strinit,+loops,+switch` programs, a batch the real
check also takes, so both checks see the same sources; the feature
checks add single programs, and the harness's unit tests 40 medium
`+strinit` programs, checked with and without the allowance). Pointer subtraction is excluded by construction: every `-` the
generator writes has `int` operands.

The operators covered are `+ - * / %`, the comparisons, `&& || !`,
`& | ^ ~ << >>`, unary `-`, `?:`, `&`, `*`, `==`/`!=` on pointers, array
indexing, pointer + int, compound assignment (`+= -= &= |= ^=`) and
`++`/`--`. The calls covered are direct calls, recursion (direct, mutual,
and through calls back from the environment into the unit's named
function `dt_unit_cb`), and calls with up to six arguments. All of
these are on by default, and the unit tests check that each occurs in the
default output. The opt-in feature `+manyargs` adds functions and calls
with up to eight arguments, some on the stack, which were outside the
slice's parameter bound (`Bounds`, `[bounds.params]`) until stack
parameters (#755): it was on by default until generator version 3, when
lean-cc began compiling C, and stays opt-in so that the default output
keeps its meaning. The opt-in feature `+fnptr` adds
function pointers (`int (*)(int, int)` locals, indirect calls,
`dt_apply`), whose function-pointer parameters are in the slice since
fn-ptr F3b-i: both slice checks admit its output, and quick.sh compares
lean-cc with gcc on it (`+fnptr,+loops,+switch`). The opt-in
feature `+loops` adds `do`-`while` and `for` loops (with and without a
step, and `for (;;)` left by `break`) and guarded `break` and `continue`
inside loop bodies, all in the first slice since milestone 4; every loop
still counts down its own counter, which is decremented before any
`continue` can run, so each loop terminates. The opt-in feature
`+switch` adds `switch` statements (in the first slice since milestone
4): a few distinct `case` values in -3 to 5, often with a `default`
label, over a controlling expression often masked into that range; each
label's statements are a block of their own, so the body declares
nothing a jump to a label could pass, and each block ends with `break`
or falls through to the next label. The opt-in feature `+goto` adds
labels and `goto` (in the first slice since milestone 4): a backward
`goto` to a label on a block, after the initialisation of its own
counter, which the labelled block decrements first and the `goto`
tests, so it terminates as a loop does; and a forward `goto` out of a
block (from a block inside it) to a label at the start of the next
sibling block, before its declarations. So no jump passes an
initialised declaration into its scope, and no backward jump reaches a
declaration again in a block it stays in (`slice.jump-init`,
`slice.goto-back`, `slice.goto-reinit`). The opt-in feature `+bits` adds
GCC's byte swaps and bit counts (`__builtin_bswap16/32/64`, `clz`,
`ctz`, `popcount` and their `l` and `ll` forms, in the first slice since
milestone 4) on `int` operands, which convert to the builtin's unsigned
type; a `clz` or `ctz` operand is or-ed with a nonzero constant (both
are undefined for zero), and a byte swap's unsigned result is shifted
right, so that the enclosing arithmetic, which it may make unsigned,
wraps rather than overflows. They are rarer than the other operators:
each lowers to a tree of up to 64 terms (`Compile/BitOps.lean`), and a
program with many of them links too slowly with the image check for the
harness's timeout (the check's call-target pass is quadratic, issue #70),
so a unit has at most 16 of them (`BITS_CAP`; seed 27 at `--size large`
with `+bits,+loops,+switch` had 29, and its checked link took over 125 s,
issue #92). The lexical check admits the builtins only
with `--allow bits` (`difftest.py` passes it for `+bits`). The opt-in
feature `+memcpy` adds `__builtin_memcpy` (in the first slice since
milestone 4) of a literal size, whose ranges are disjoint and in bounds
by construction: 4 bytes between two distinct `int` variables (the
destination assignable, so never a loop counter), a multiple of 4 bytes
within both of two distinct `int` arrays, or 0 bytes between any two
pointers to live `int` objects. Its value is discarded, as a statement
or the left operand of a comma. The lexical check admits it only with
`--allow memcpy` (`difftest.py` passes it for `+memcpy`). The opt-in
feature `+const` adds `const` and `restrict` (in the slice since
milestone 4, docs/design/SLICES.md, *Qualifiers*): `const int` globals
(in `.rodata`: their initialisers are literals), locals and parameters, read only and never addressed,
since the generator's pointers are `int *`; `int *const` locals and
parameters, written through but never assigned; `const int *` locals,
read through; and reads through a pointer to `int` converted to `const
int *` (C17 6.3.2.3p2) as the argument of `dt_cread` and of `dt_csum`,
whose parameters are `const int *restrict`, or by a cast. The lexical
check admits the qualifiers only with `--allow const` (`difftest.py`
passes it for `+const`). Feature `voidptr` reaches an `int` through
`void *` and back, by casts, and, with nested declarations (the
default), also implicitly through a `void *` local declared in a block
of its own; with `-nested` only the cast forms are generated
(`--allow voidptr`). The opt-in
feature `+strinit` adds `char` and `unsigned char` arrays, local and
global, initialised from string literals (in the first slice since
milestone 4): `char s[] = "..."` (the size from the literal, its null
included), `char s[N]` with `N` the literal's length (the null dropped,
C17 6.7.9p14), its length plus one (the null fits exactly) or larger
(the rest zero-filled, 6.7.9p21), the literals made of
letters, digits, spaces, three-digit octal escapes and two-digit hex
escapes (each followed by `""`: the first quote closes the
string-literal token containing the escape and the second opens the next adjacent literal, `"\x41""F"`, so that a
hex digit after it is not part of it, an empty one at the run's end,
`"\x41"""`). The arrays are only
read. The reads in generated expressions go through `dt_idx`, which
keeps their random indices in bounds. The observation reads use
constant subscripts, chosen in range from the array's length: each local
array's elements (see `Gen.str_decl` and `Gen.observed`) are passed to `dt_out` right after its declaration, and each global one's at
the end of `main`, whenever the run reaches the declaration (for a
local) or the end of `main`. `dt_out` folds every value into the
checksum but prints only the first 4,000 (`DT_PRINT_LIMIT`, rt.c): a
wrong byte whose dedicated observation is among the printed values shows
directly, and one whose dedicated observation comes later contributes
there only to the 32-bit checksum, which may collide (a generated
expression reading the byte may still change an earlier printed value). `sizeof` of a literal
is a `size_t` (6.5.3.4p5), converted to `int` by `dt_add`'s parameter
(a small value, so the conversion keeps it). With `--allow strinit`
(`difftest.py` passes it for `+strinit`), the lexical check admits the
token patterns below, which cover the generator's output for the
feature mixes the self-tests generate (with `+fnptr` as well, the
`fnptr` allowance admits its `dt_apply` prototype and local
function-pointer declarators, so both allowances together admit the
mix, `harness_test.py`'s combined check) and some sources it never writes
(`char a[9999] = "\000";` say), matched token by
token (see `check_slice.strinit_ok`; for what that admits in contexts
the intake refuses, and reduction, see `difftest.Config.lexical_unreducible`):
- `char NAME[] = LIT;` or `char NAME[N] = LIT;` (`unsigned char` too)
  after `;`, `{` or `}` or at the file's start, `static` before it
  at file scope only, with `N` a positive decimal constant of at most
  four digits, no leading zero, at least the literal's number of
  decoded code units (explicit zero units included, the appended null
  not), and a file-scope `NAME[]` only as
  `check_slice.declarators` allows;
- `sizeof LIT` opening a call's arguments in a function body (whose
  outermost brace follows a header the generator writes, see
  `check_slice.fn_header`; braces nested inside the body, a compound
  literal's say, do not change it),
  the token prefix `NAME ( sizeof LIT ,` (`dt_add(sizeof LIT, ...)`;
  `f(sizeof LIT)` is refused);

where `LIT` is a run of adjacent unprefixed literals, each of letters,
digits, spaces and three-digit octal escapes up to `\377`, and an
optional final two-digit hex escape. Every other string or character literal, and every
other `char`, `unsigned` or `sizeof` (without `--allow ints`), is
refused, as is every such literal in a unit outside the allowance's
allowlist (see `check_slice.PLAIN_BYTES`, `check_slice.headers_ok`,
`check_slice.nested_def`, `check_slice.block_fn_decl` and
`check_slice.ALT_SPELLING`),
including many forms the real intake accepts (`signed char`,
`const`, braces, later declarators, other escapes, prefixed literals):
the check over-refuses rather than parse C. Not parsing, it may also
take a sequence of these tokens that is not C (`g(sizeof "ab",)`, say):
difftest's `classify` compiles with the compiler under test first, then
checks membership, then compiles the reference with gcc, and agreement
needs that reference compile to succeed. Gcc rejects such a sequence,
so in a generated run whose lexical membership check succeeds it is
classified `invalid` or `cut-compile-fail` (see `difftest.classify` and
`REFUSAL_EXIT`; for reduction see `difftest.Config.lexical_unreducible`);
it never counts as agreement. Corpus mode
(`difftest.py corpus`) passes no feature allowances, so its lexical
fallback is the base check and excludes even `char a[] = "ok";`, which
the real check admits. A program the active check refuses is excluded
from the comparison (an `out-of-slice` failure, a `not-in-slice` corpus
file, an uninteresting reduction candidate), never counted as agreeing.
The corpus summary reports, for each corpus with candidates, its excluded count and the check
that excluded them (`dir: 3 of 4 in the slice (1 excluded by the lexical
slice check)`, `not_in_slice` in summary.json), so a growing exclusion
rate shows. The base check's known acceptances of out-of-slice
programs, which predate `strinit`, are listed in #276; for those of the
`strinit` allowance see `check_slice.strinit_ok` and
`difftest.Config.lexical_unreducible`. The lexical check is a stand-in
for the real slice check, not its equal.
The quick mode runs the compiler under test on all eight (`+loops`,
`+switch,+loops`, `+goto,+switch,+loops`, `+bits,+loops,+switch`,
`+memcpy,+loops,+switch`, `+const,+loops,+switch`,
`+voidptr,+loops,+switch` and `+strinit,+loops,+switch`). `gen_slice.py --seed 0 --list-features` lists all
features.

**No undefined behaviour, and a unique observation, by construction.**
Each item below makes this hold:
- Signed arithmetic that could overflow goes through guarded helpers
  defined in the program (`dt_add`, `dt_sub`, `dt_mul`, `dt_div`,
  `dt_mod`, `dt_neg`, `dt_shl`, `dt_shr`), which the compiler under test
  also compiles. Otherwise it is applied directly to operands masked into
  a range where it cannot overflow, for example `((e & 1023) << 20)` or
  `(e / 7)`.
- `>>` of a negative value is implementation-defined, not undefined. Its
  result is the target's (`docs/PROFILE.md`), and it is tested.
- Every variable is initialised where it is declared.
- Pointers only ever hold the addresses of live objects. The generator
  tracks the lifetime of each pointee:
  - a pointer variable never holds the address of an object in a block
    that ends before the pointer's own scope;
  - global pointers hold only the addresses of globals;
  - functions return only the addresses of globals.
- Every call except the pure helpers is a whole statement (`v = f(...);`,
  where `v` is a plain variable). So no expression contains two side
  effects in unspecified order, and no left-hand side is evaluated
  unsequenced with a call.
- Termination:
  - each `while` loop counts down a dedicated counter, which nothing
    else can write or take the address of;
  - each generated function decrements a global budget (500 calls) on
    entry, and returns at once when the budget is exhausted;
  - `main` resets the budget before each of its top-level calls (one per
    function) and before its random statements, so an early recursive
    call cannot use up the budget of the later ones: every function
    called from `main` runs its body;
  - so every run terminates, recursion is at most 500 calls deep, and
    no run does more than a few million operations. 500 frames of the
    verified backend (unoptimised: a slot for every temporary, up to
    about 16 KiB a frame) can exhaust the default 8 MiB stack, which is
    a permitted outcome (PLAN.md, "Finite stack") that compares nothing,
    so every program observed -- the reference, the sanitizer builds and
    the compiler under test -- runs with a 1 GiB stack limit
    (`harness.STACK_LIMIT`).

The checks below confirm this for every program tested.

**The integer types** (feature `ints`, off by default; milestone 4).
`+ints` adds functions from `tests/difftest/gen_ints.py` over every
integer type of the intake: the promotions, the usual
arithmetic conversions, conversions on assignment, argument passing and
return, casts, suffixed decimal and hexadecimal constants, `sizeof`,
shifts, division, compound assignment, `++`/`--`, `if` and counted
loops, helpers with narrow parameters and results, and pointer
arithmetic with indices of every integer type over arrays of every
integer type. The generator models C17's integer arithmetic on LP64
(with GCC's modulo reduction for out-of-range conversions to a signed
type) and evaluates every expression as it emits it, so it never emits
an operation with undefined behaviour: one that would overflow, divide
by zero, overflow a quotient or shift out of range is replaced by `^` or
by its operands cast to an unsigned type; loops are simulated in full;
every helper is generated for its one call site, with the arguments'
values known. `_Bool` appears in locals, results, casts, arrays and
loop-body assignments, never as the target of a compound assignment or
`++`/`--` or as a helper's parameter type (both outside the intake);
the model converts to it by truth (C17 6.3.1.2), and an index is never of
type `_Bool`. `python3 -I gen_ints.py SEED` prints a stand-alone program
and re-evaluates every expression from its text (a self-check of the
model). The feature draws its random numbers after the rest of the
program, so the rest is the same with and without it. The lexical check
admits these programs with `--allow ints` (the integer types, casts to
them, `sizeof`, integer suffixes).

**The environment** (`rt.c`, always compiled by gcc -O0) provides:
- `dt_out`: records a value, which is printed and folded into a
  checksum;
- `dt_mix` and `dt_mix8`: pure functions, the second with eight
  arguments;
- `dt_load` and `dt_store`: memory accesses through pointers the unit
  exposes;
- `dt_touch`: changes the environment's global `dt_shared` and the
  unit's exported `dt_unit_global` behind the unit's back, so caching a
  global across an external call is caught;
- `dt_call_unit`: calls back into the unit, twice, through the unit's
  named function `dt_unit_cb` (every generated unit defines it; with the
  default features it calls `f0`, whose signature is `int (int, int)`);
- `dt_apply`: calls back through a function pointer (only for `+fnptr`);
- `dt_finish`: prints the checksum and returns the exit status.

### One seed

`difftest.py run` does the following for each seed:
1. It generates `prog.c`.
2. It compiles `prog.c` with the compiler under test (`CC -c`). A
   failure is recorded, and classified at step 9.
3. It checks that `prog.c` is in the first slice (*The slice check*),
   independently of whether the compiler under test compiled it. If the
   check refuses it, the class is `out-of-slice`; if the checker itself
   fails, `slice-check-error`. Either way nothing is linked.
4. It builds the reference: `gcc -O0`, with `-Werror` on the warnings
   that mark a broken program (implicit declarations, missing returns,
   pointer/int conversions), links it with `rt.o` (`rt.c` compiled once
   by gcc) and runs it. A reference with no observation ends the seed
   (`difftest.classify` gives its classes): if it does not compile, a
   failure step 2 recorded with another status than the refusal exit
   is `cut-compile-fail` at once.
5. If step 2 compiled, it links the compiler under test's object with
   gcc and `rt.o` and, if that link succeeds, runs it; and, unless
   `--no-deliver` is given, whether or not that link succeeded, has
   the compiler under test deliver the program itself (`CC prog.c rt.o
   -o prog`, *The compiler under test*) and runs that. A failed link or
   delivery is recorded, and classified at step 9, except a delivery
   the non-PIE link guard refuses (exit 1, no crash, its last diagnostic
   record the `[driver.fn-addr-nopie]` refusal of the address of a
   function no lean-cc unit of the link defines with external linkage,
   by `difftest.deliver_refusal`, and no file at its output path, by
   `classify`): a
   refusal on purpose, which leaves no delivered program and is no
   failure. It is kept in the seed's result as `cut_deliver_refused`
   (with its status and code; a corpus result's export, *Corpora*, keeps
   both: the status under `statuses`, the code as `deliver_refused`, in
   the summary's `selected` entry and a failing case's `meta.json`). Runs have the
   timeout `--timeout`, 10 s by default. A
   program that cannot be started at all (a launch failure, for
   instance an executable on a `noexec` file system) is
   `launch-fail`: it is never turned into an exit status and compared.
6. If an interpreter is given, it gets the interpreter's verdict, and
   validates it (see *Interpreter hook*).
7. It decides which observations (exit status and standard output) are
   *permitted*: those of a conclusive interpreter verdict (`unique` or
   `set`), else exactly the reference's (the generated programs have a
   unique observation by construction, so without an interpreter, or
   with an inconclusive verdict, exact equality with gcc is required).
8. It builds the program with every sanitizer that works on the host,
   and runs each build (with four times the `--timeout`). A build whose run shows any sanitizer report is
   `invalid`, whatever it printed and however it exited: the runtimes
   are run with `exitcode=223` (a status no generated program has), and
   stderr is searched for their diagnostics (`runtime error:`,
   `AddressSanitizer`, `MemorySanitizer`, `SUMMARY:` ...). A corpus
   program may exit 223 itself, so for corpora only the diagnostics
   count. A clean run
   must also have a permitted observation. The builds are, in order of
   preference:
   - gcc ASan+UBSan, or else clang ASan+UBSan: the first of the two
     enabled (`DIFFTEST_SANITIZERS`, below) whose build passes both
     probes (below), so clang's is used when gcc's does
     not build, does not run the clean probe cleanly, or does not report
     the deliberate error, not only when gcc's runtime is missing;
   - clang MSan, which catches uninitialised reads.

   `harness.detect_sanitizers` only keeps a sanitizer whose deliberately
   wrong probe program reports the expected diagnostic (`runtime error:
   signed integer overflow` for UBSan, `use-of-uninitialized-value` for
   MSan) with the sanitizer exit status. A timeout, a launch failure, a
   crash or a trap without that diagnostic is not detection, and the
   build is not used. A reference that fails, times out or crashes is
   also `invalid`. An invalid program is a generator bug, and counts as
   a failure.
9. It classifies (`difftest.classify` gives the order): a failure
   recorded at step 2 or 5 is `cut-compile-fail`, `cut-link-fail` or
   `cut-deliver-fail` unless an earlier step has classified the seed;
   then a tested program's timeout or death by a signal is a
   `disagree`; then a compiled or delivered program with an
   observation that is not permitted is a `disagree`, or an
   `interp-disagree` if it agrees with the reference and the
   interpreter's verdict excludes both. A reference outside a
   conclusive verdict is `interp-disagree`. Otherwise the seed is
   `interp-inconclusive` (an inconclusive verdict) or `agree`. A corpus
   file has further rules (*Corpora*).

At the end, `run` prints the counters, writes `summary.json`, and exits 0
only if there was no failure:

```
difftest: 60 seeds, 0 disagreements, 0 compile failures, 0 link failures, 0 delivery failures, 0 invalid programs, 0 out of slice, 0 interpreter errors, 0 launch failures, 0 inconclusive (60 agree; interpreter: pending) in 4.3s
```

The failure classes are `disagree`, `cut-compile-fail`, `cut-link-fail`,
`cut-deliver-fail`, `invalid`, `out-of-slice`, `interp-disagree`,
`interp-error`, `launch-fail` and `slice-check-error`.
`interp-inconclusive` (and, for corpora, `reference-rejects` and
`uninit-dependent`) is reported, and is neither a pass nor a failure.
Each non-failing class other than `agree` (these, `compile-only`, and a
corpus file outside the slice) is reached only once every other step is
accounted for: a crash, a timeout or a tool failure anywhere (the
reference compiler, the slice checker, either path of the compiler under
test) is a failure, never one of them.

**Interpreter coverage.** PLAN.md asks for a three-way comparison with
the frontend's interpreter. Until the interpreter is connected
(`--interp`, `$INTERP_UNDER_TEST`), an `agree` is a two-way agreement
with gcc only: the summary records `"three_way": 0` and
`"interp_coverage": "pending"`, the counters say `interpreter: pending`,
and the nightly job prints a notice. With an interpreter, `three_way`
counts the programs whose agreement was decided by a conclusive verdict.

Each failing seed is kept in `OUT/cases/seed-N/`:
- `prog.c`;
- `meta.json`: the seed, generator version, configuration (including
  the slice check used), class, the observations and diagnostics.

`--keep` keeps passing cases too. The default `OUT` is
`tests/out/difftest`, which git ignores.

### Corpora

`difftest.py corpus` tests the in-slice files of corpora, each a
program complete on its own (no `rt.c`):
- `--dir D`: every `.c` file under `D`;
- `--frontend`: the frontend corpus, the files of lean-c-frontend's
  `tests/` listed in its `tests/MANIFEST` record (from
  `.lake/packages/LeanCFrontend`, present once lean-c-frontend is a
  dependency; none from its `fail/` directories of rejection tests);
- `--c-testsuite`: c-testsuite's `tests/single-exec`, fetched by
  `bench/fetch.sh c-testsuite` at the revision, checksum and licence
  evidence recorded in `tests/MANIFEST` (`kind: tool`). The corpus mode
  itself verifies the record (`bench/fetch.sh --verify-only --kind=tool
  c-testsuite`, which also checks that the cached tree, `.expected` files
  included, is exactly the checksummed archive's) and refuses otherwise;
  it opens only the directory of the recorded revision, and leaves out
  the record's `exclude:` files (`00001.c`, which has no `.otags` and so
  no stated licence; `00141.c`, which reads uninitialised locals and
  discards the result, so no check can see it; and `00200.c`, which
  left-shifts negative signed values, undefined by C17 6.5.7p4, so gcc's
  output is no oracle (gcc 11's UBSan stops it, so, as it passes the
  real slice check, where the harness selects gcc's sanitizers, as on
  the CI image, it would be an `invalid` failure; clang 18's folds the constant shifts and runs it). It reads the cases from
  the cache root it verified (`$BENCH_CACHE`, else `.cache/bench`), and
  refuses if a case without `.otags` is not excluded.

The frontend corpus has its own record, `[lean-c-frontend-corpus]`
(`kind: tool`): the revision, the licence evidence (Apache-2.0, from its
`LICENSE` and `NOTICE`), the redistribution policy, and the selected
files with their checksums. `--frontend` refuses unless
`lake-manifest.json` pins lean-c-frontend at that revision, the checkout
is at it, and every listed file has its checksum; only the listed files
are candidates.

Each candidate is selected with the slice check (the real one whenever
available); the others are counted, not tested. A selected file goes
through the same steps as a generated program, with these differences:
- c-testsuite cases use the suite's own oracle (`runners/single-exec/posix`
  at the revision): the program must exit 0, and its standard output and
  error, in one stream, must equal `CASE.c.expected`. A `--dir` corpus
  file with a `FILE.c.expected` gets the same oracle. The reference must
  meet it, else the case is `invalid`; every observation (compiled,
  delivered, sanitizer builds) is taken the same way and must meet the
  oracle too, whatever an interpreter permits. A file with an
  `.expected` must define `main` (else `invalid`);
- before anything is compared, an uninitialised-read guard builds the
  file with `-ftrivial-auto-var-init=pattern` and with `=zero` (gcc 12+,
  or clang) and runs each twice: if each build repeats itself but the two
  differ, and a conclusive interpreter verdict does not permit both, the
  program reads uninitialised storage, has no valid reference
  observation, and is `uninit-dependent` (reported, not a pass). A
  program that varies from run to run is left to the comparisons. The
  guard is evidence, not proof (two runs can agree by chance): it
  replaces only the comparisons with gcc and the sanitizer builds, so a
  failure of the compiler under test, a crash or a timeout on either
  path, or a miss of the suite's oracle still fails.
  Without such a compiler the guard is off, with a notice;
- a file whose reference object does not define `main` (checked with
  `nm`, not from the linker's messages) is `compile-only`: it passes if the compiler
  under test's output is an x86-64 ELF relocatable object that defines
  the same external symbols as the reference's, with the same kinds
  (function, data object, ...) and bindings, and the same sizes for data
  objects (from `readelf -s`; section placement and function sizes may
  differ), else `cut-compile-fail`. If nm or readelf cannot read the
  reference's object (readelf's checks, the same for both objects: a
  nonzero status, an error or a warning readelf
  reports while exiting 0, a section named `.symtab` that is not a
  symbol table, a symbol table other than one `.symtab`, in the section
  headers or readelf's listings (a `.dynsym`: the pinned toolchain's
  relocatable objects have none, and the harness expects that layout), a
  table whose entry 0 is not the null symbol or whose `sh_info` does not
  divide its locals from the rest, a table that is not a whole number of entries or has
  none, or a symbol it prints as `<corrupt>`, a defined external symbol
  without a name, or a symbol in a bad section, which readelf passes
  over silently; an object with no symbol
  table at all, as GNU as writes for a unit that only declares, defines
  nothing), the file is
  `invalid`, the reference's failure and never a pass, unless the
  compiler under test failed rather than refused the file (a crash, one
  reported with exit 1 among them, a failed host tool, a Lean panic even
  in a compile that exited 0, a timeout or a launch failure), which is
  `cut-compile-fail` regardless. The log and the failing case's
  `meta.json` give the reason redacted, up to its first `: `, and
  `summary.json` the class; the reference tool's diagnostic, in either
  case, is in the raw result (`--raw-out`, its `ref_symbols`), with the line that shows the compiler under test's crash, if one does (`cut_crash`: it may come after the record's excerpt of the compiler's output, which is read whole, in the C locale, and in the tools' default text format of diagnostics: a `--cc` with `-fdiagnostics-format=json`, say, is not read so).
  The compiler under test's object gets an ELF header check and the same
  readelf checks (nm only probes the reference's for `main`); an output
  that fails the header check is `cut-compile-fail` even when the
  reference's symbols cannot be read. The
  reference's object comes from the pinned host gcc and binutils, so a
  reference object damaged on purpose is outside the harness's threat
  model; the compiler under test's objects are not trusted so.
  A file that defines `main` but does not link is `invalid`;
- with an interpreter connected, an inconclusive verdict leaves the
  permitted observations unknown, so a compiled program that runs
  normally but differs from gcc is `interp-inconclusive`, not
  `disagree`, but only after both paths (the object linked by gcc and the
  delivered executable) have run normally and met the suite's oracle: a
  crash or a timeout on either is still a failure. The interpreter is
  given absolute paths, since it runs in a scratch directory. Generated
  programs are unique by construction, so for them gcc stays the oracle;
- a file the reference compiler rejects (for instance a GNU extension
  newer than the host gcc: exit 1 with an error diagnostic, not an
  internal compiler error) is `reference-rejects`: there is no reference
  observation, so it is reported, neither a pass nor a failure. A crash,
  a timeout or a launch failure of the reference compiler is `invalid`,
  and so is a compiler under test that crashed, timed out or could not
  be started on the file (`cut-compile-fail`): a missing gcc oracle
  prevents a comparison, not the report of a failure. Files are
  compiled in the default dialect; the frontend corpus's per-file dialect
  annotations are not used.

The summary records, per corpus, how many candidates there were and how
many are in the slice, and lists every selected file with its path,
sha256, origin (c-testsuite's `.otags`: the upstream project,
revision and file each case came from), class and exit statuses (`statuses`), as `tests/MANIFEST` requires.
`statuses` holds the step statuses kept in the case's redacted result. Under `ref` is the run of the
reference's program; under `cut` the run of the compiler under test's
object linked by gcc; and under `cut_delivered` the run of the program the
compiler under test linked itself. Under `cut_compile` is the compiler under
test's compile (`-c`), when it exits nonzero or no file exists at its
output path; under `cut_link` gcc's link of that object, when it fails; and
under `cut_deliver_refused` that of a delivery the non-PIE link guard
refused (with the guard's code also under `deliver_refused`); under `cut_deliver` the status of the compiler under test's invocation that
builds the program from the source itself (its compile, its link and, for
lean-cc, its linked-image check when it gets that far), when it exits
nonzero or no file exists at its output path (only when it exits 0 and
a file exists there is that file run; one that cannot be started is
recorded under `cut_delivered` as `"launch-error"`). A status is present only when the case's
result keeps it: a compile-only file, which is not run, has none, and a case classed before a step, or as `reference-rejects`
(whose result drops the compile's), has none for it. A status is the
process's exit status, `-N` for its
death by signal N, `"timeout"`, or `"launch-error"` when it could not be
started.
Nothing exported quotes a corpus file. The summary lists each selected
file by path and checksum, with its origin, its class and its exit
statuses, and no reason (an absent origin is `null` there). A failing
case's `meta.json` records the file's corpus, path, checksum and class,
its origin when it has one, the statuses, and, when the case has them,
the interpreter's status (`interp`) and the reason (the three-way
result is set only on agreement, so it is counted in the summary, not
in a failing case), without the diagnostics or output the reason quoted (the text up to its first `: `, at most 200
characters, `difftest.redact`); and the log prints each failing or
noted file's path, class and that reason, without the `statuses` map
(a reason can itself name a status, `reference compiler failed (status
timeout)`). Compiler diagnostics quote source lines and observations are
the program's output, so the raw results of failing and inconclusive
files are written only with `--raw-out DIR`, a local directory that CI
never sets or uploads. So nothing third-party is redistributed. At the
milestone-3 slice the real check selected 4 of c-testsuite's then 218
candidate cases (220 less the excluded `00001.c` and `00141.c`; most use
old-style `main()` definitions or library headers, which are outside the
slice; `00200.c` has been excluded since, so there are now 217
candidates, `tests/MANIFEST`), and the 8
files of the frontend corpus's record (of its 34 files outside `fail/`): 7
compile-only, and `layout/enums_wide.c`, which gcc 11 rejects
(`reference-rejects`).

### Interpreter hook

PLAN.md requires comparison with the frontend's reference interpreter.
Exact equality is required only where the interpreter shows the
observation is unique; elsewhere the result must be in the permitted set.
The pinned frontend has the interpreter (`LeanCFrontend.Interp`,
`lean-cfront --run`), and the hook already runs any command that
speaks the protocol below; what is missing is an adapter from
`lean-cfront --run` to it (see the end of this section). Until a run
passes one, the coverage is reported as pending (*One seed*). `--interp CMD` (or
`$INTERP_UNDER_TEST`) names a command run as `CMD prog.c rt.c` (`CMD
FILE.c` for a corpus file). It must exit 0 and print one JSON object:

| `status` | other fields | the harness requires |
|---|---|---|
| `unique` | `exit` (0..255), `stdout` (string) | every observation (reference, compiled, delivered, sanitizer builds) equals it |
| `set` | `outcomes`: non-empty list of {`exit`, `stdout`} | every observation is a member; members may differ from each other, so a compiled program need not equal gcc |
| `ub` | | nothing: the program is `invalid` (a generator bug, since programs are UB-free by construction) |
| `unsupported`, `out-of-fuel` | | nothing: counted `interp-inconclusive`, never as a pass |

`exit` is a normal process exit status: a death by signal is never a
permitted observation. `stdout` is the output as text: UTF-8, with each
byte that is not part of valid UTF-8 (one of 0x80 to 0xff) written as
the lone surrogate U+DC00 + byte, U+DC80 to U+DCFF (Python's
`surrogateescape`; in JSON, `"\udc80"` for byte 0x80 and `"\udcff"` for
byte 0xff). The map is injective, so the harness compares exact bytes. A
compiled program outside the verdict is `disagree` (or
`interp-disagree` if it equals gcc's observation); a reference outside it
is `interp-disagree`. A reply from a command that exits non-zero, that is
not JSON, or whose fields are missing or of the wrong type
(`harness_test.py` lists the cases) is `interp-error`, a failure blamed
on the interpreter, never a verdict about the program. The interpreter has to model
`rt.c`'s functions. `rt.c` is plain C, so an interpreter that takes
several translation units with `printf` in its libc model can run it as
the second unit. Otherwise an adapter maps the `dt_*` calls onto the
interpreter's external-contract format. That adapter, from
`lean-cfront --run`'s output to the JSON object above, is still to be
written; `--interp` takes it as `CMD` once it is. It gives `unique` or
`set` only from a `complete` report whose entries are all normal exits
and that has no `floating: free` result (the frontend's docs/INTERP.md,
*The report*).

### Reproducers

`run --reduce` (at most `--reduce-max`, default 3, cases per run) and
`difftest.py reduce CASE` both minimise `prog.c` into `CASE/reduced.c`,
logging to `CASE/reduce.log`. The interestingness test is `difftest.py
check --meta CASE/meta.json FILE`. A file is interesting iff all of these
hold:
- it shows the case's failure class;
- it is still in the first slice, under the case's slice check (the real
  one whenever the run had it), checked independently of the compiler
  under test: so, under the real check, the reduction of a
  `cut-compile-fail` cannot drift to a program the compiler rightly
  rejects for being outside the slice (under the lexical one it can, see
  below; a
  `+voidptr` case is reduced only under the real check: the lexical one
  does not know a cast operand's type (for the operands of the casts
  `--allow voidptr` admits, see `check_slice.py`), so it passes casts
  the intake refuses, such as `*(int *)(void *)(k ? &x : p)` with `int
  *p`, whose arms the intake classifies differently (`slice.expr`); so is a
  `+strinit` case, and a `+fnptr` one, whose allowance passes an
  unprototyped `int (*p)() = g;` the intake refuses, see `difftest.Config.lexical_unreducible`);
- the reference still compiles under the `-Werror` set;
- the reference terminates;
- every sanitizer build runs without a report and with a permitted
  observation.

(The last two hold only of files that are run: a failure found on the
`compile-only` path, and a crash of the compiler under test found while the reference's
symbols cannot be read, are decided before the reference runs or a
sanitizer build is made, so their reductions have no run-time evidence.)

So a reduction under the real slice check cannot drift out of the
slice. Under the lexical fallback (no real checker in the run), it can:
`check_slice.py` approximates the slice by its tokens, and does not know
the intake's bounds, so a candidate with more parameters than
`Bounds.check` allows (`[bounds.params]`) passes it, and its
`cut-compile-fail` may be that rightful refusal. A case keeps the check
its run had (`reduce` does not take `--slice`): to reduce a generated
case under the real check, rerun `run` with its seeds and `--slice on`,
and reduce the case that gives. A corpus case's directory has no
`prog.c` (corpus files are not copied, *Corpora*), so `reduce` cannot
start from it as written: rerun `corpus` with its `--dir`, `--frontend`
or `--c-testsuite` and options and `--slice on`, then, for a
file that does not depend on where it is (no quoted `#include` that is
found from the file's own directory, which gcc searches first, C17
6.10.2p3 leaving the search to the implementation, whether beside it,
below it or by `../`; and no dependence on its name, `__FILE__`, C17
6.10.8.1), copy the file its `meta.json` names to `CASE/prog.c` locally,
confirm that `difftest.py check --meta CASE/meta.json CASE/prog.c` finds
it interesting, and reduce that. A file that does depend on its place
cannot be reduced so: the slice check, and every candidate the reducers
write elsewhere, would lose its includes, so inline them into the copy
by hand first; a file whose failure depends on its presumed name
(`__FILE__`) keeps it with a `#line 1 "NAME"` directive at the top of
the copy (C17 6.10.4p3, 6.10.8.1); and one that depends on its physical
path (GCC's and the frontend's `__BASE_FILE__`, which `#line` does not
change) cannot be reduced so: remove that dependence from the reproducer
first.
Otherwise
check the reduced file with `lean-cc -fsyntax-only` before taking it as
a defect. The other checks, where they run, are
evidence against undefined behaviour, not a proof of its absence: a
candidate can still have UB that neither the `-Werror` set nor the
sanitizers catch, two unsequenced modifications of one scalar for
example (`i++ + i++`, C17 6.5p2), which GCC warns about only outside that
set and no sanitizer build detects. Before a reduced program is taken as
evidence of a compiler defect, check it for such UB by hand.
The reducer is:
- **cvise** or **C-Reduce**, if one is on `PATH` (`--reducer auto`).
  These are optional host tools. They are not fetched, and CI does not
  install them. If CI ever installs one, it gets a `kind: tool` record
  in `tests/MANIFEST` first. Their interestingness script
  (`reduce.interestingness_script`) shell-quotes every path, so a
  checkout or case directory with spaces in its path works.
- **The built-in reducer** otherwise, or with `--reducer builtin`. It
  works on lines, using the generator's one-statement-per-line layout. In
  each round it:
  - deletes whole brace-balanced blocks;
  - unwraps `if`/`while`/block statements and drops `else` branches;
  - deletes runs of lines, halving the run length down to one line
    (delta debugging).

  It repeats the rounds until nothing changes. The lines that keep a
  program terminating and defined are deleted only together with their
  whole block. These are the loop-counter decrements, the budget checks
  and the bodies of the `dt_*` helpers. This saves building candidates
  that would loop or overflow.

The quick mode checks reduction end to end. It reduces a disagreement
under the `sub-as-add` fault, typically from about 165 lines to 20. It then
checks that the reproducer still fails with the faulty compiler and
passes with gcc.

Generated programs and their reductions are original (generated by this
repository's generator), so a retained reproducer has no third-party
provenance. Record one under *RETAINED TEST CASES* in `tests/MANIFEST`
only if it was derived from a third-party program.

## ABI interop (PLAN.md, *Testing* item 2)

`gen_abi.py --seed N --out DIR` writes, for the first slice:
- **`callee.c`**: 3 to 7 functions. Parameters:
  - up to 14 of them, so some always go on the stack;
  - each one is an `int`, an `int *` to a value the callee checks and
    overwrites, or an `int *` to a global whose address the callee
    checks.

  Results are `int`, `void` or `int *`. Each function:
  - checks on entry that the stack was 16-byte aligned at the call
    (`abi_align`);
  - checks every argument at the boundary;
  - writes through its value pointers;
  - calls back into the other unit: it calls each of its callbacks,
    named functions `cb_K_I` with up to 9 `int` parameters defined in
    `caller.c`, with known arguments, and checks the result. These
    are direct calls of external functions, across the two units (the
    generator predates the slice's function-pointer parameters, fn-ptr
    F3b-i).

  `callee_0` always has stack arguments, a value pointer on the stack,
  and a callback that itself takes stack arguments.
- **`caller.c`**: `abi_run` calls each function with known arguments.
  The arguments are literals, or variables. The caller then checks:
  - the result;
  - every write through a value pointer;
  - that its own live values survived the call. These values come from
    `abi_val` (`abi_rt.c`), which computes them from a salt read at run
    time, and the check calls `abi_val` again: no compiler can fold the
    check away, so gcc -O2 keeps the values in callee-saved registers
    across the call, where a callee that clobbers one is caught.

  It also defines the callbacks, which check their own alignment and
  arguments. `abi_clobber` (assembly) returns an `int` with garbage in
  the upper half of `%rax`, and garbage in every other caller-saved
  register. The caller must still see the right value, and its live
  values must survive.
- **The call sequence.** Both units report every event of `abi_run` to
  the trusted runtime (`abi_ev`, `abi_evp` in `abi_rt.c`): each callee and
  callback entered, with the arguments it received, and the caller's
  view after each call (the result, the writes through pointers, the
  live values), then `abi_clobber`'s. `abi_clobber` itself reports its
  entry and argument (it calls `abi_clobber_entered` in `abi_rt.c`), so
  a caller that replaces the call by its result fails. It also checks,
  before it moves `%rsp`, that the stack was 16-byte aligned at the call
  (`FAIL abi_clobber: stack misaligned on entry`), since the runtime it
  calls might tolerate a misaligned stack. The runtime records them only while
  `abi_run` runs, and after it returns compares the recording with the
  generator's plan (tables in `probe.c`): every expected event, in order,
  with its expected value, and nothing more. So a caller that makes none
  of its calls, skips one, or never looks at the results fails, however
  the standalone probes then fare; the decision is made by gcc-built
  code only.
- **`probe.c`** (gcc only): calls `abi_run` itself, and then every callee
  and every callback again, through `abi_probe_call` (assembly). Before
  each call it:
  - loads sentinels into `%rbx`, `%rbp` and `%r12`–`%r15`;
  - puts garbage in the upper 32 bits of every `int` argument, in
    registers and on the stack;
  - aligns `%rsp`.

  After the call it checks the sentinels and `%rsp`. This catches a
  compiled function (including the caller unit's `abi_run`) that relies
  on the upper halves of `int` arguments, or does not preserve
  callee-saved registers. It does so deterministically, whatever gcc's
  register allocation. The probe forms a pointer to the stack arguments
  (`a + 6`) only when there are more than six arguments, so it never
  forms a pointer beyond one past the end of its argument array.

Every check has a numbered site. A failing run prints its sites, and
`meta.json` maps them to descriptions, for example `callee_2: parameter 9
(stack) int value`.

`abi.py run --seeds A:B` first checks that `caller.c` and `callee.c` are
in the slice (*The slice check*; a pair outside it is `invalid`). Every
pair has stack arguments (at most 14 parameters), which the slice passes
since stack parameters (`Bounds.maxParams`, 22, #755), so any compile
failure by the compiler under test fails, `[bounds.params]` included.
Until #755 every pair was an expected rejection of `lean-cc` for that
bound alone.
It compiles them once with the compiler under test and once with gcc. It
links all four combinations with `probe.c` (gcc -O2), `abi_rt.c` and
`abi_asm.S`, and runs each. It also has the compiler under test compile
both units and link them itself with those objects (`delivered-by-cut`,
the delivery path). A combination passes iff it exits 0 and reports
`abi: 0 failures`. The gcc side uses `-O0` for even seeds and `-O2` for
odd ones, so gcc keeps values in callee-saved registers across calls into
the compiler under test. The gcc–gcc combination is a control. If it
fails, the test itself is wrong and the seed counts as `invalid`. A
failure keeps `OUT/cases/seed-N/`, with the three sources and
`meta.json`. An empty or reversed seed range is an error (exit 2).

```
abi: 100 seeds, 0 failing (0 invalid), 500 combinations run, 14793 check sites, in 4.0s
```

`abi.py one --seed N --caller CC --callee CC [--skip-probes]` builds and
runs a single combination; the self-tests use it to put a fault in one
unit only. `--skip-probes` (`ABI_SKIP_PROBES`) skips the probes of the
callees and callbacks, so that the caller's own checks are shown to work
alone; `abi_run` is still probed. `run` removes `ABI_SKIP_PROBES` from
the environment, so an exported variable cannot remove the probes from
a full run.

**Narrow integers** (`tests/abi/narrow/`, milestone 4). `narrow.c`,
compiled by the compiler under test, has functions with `char`, `signed
char`, `unsigned char`, `short`, `unsigned short` and `unsigned`
parameters (widened to 64 bits, combined in `int` arithmetic, used as
pointer-arithmetic indices) and narrow results, and calls `dirty.S`'s
functions, whose results have garbage in every bit above the result
type's width. `probe.c` (gcc) calls them directly and through
`abi_probe_call` with garbage in every bit above each argument's width
(the psABI leaves those bits unspecified; docs/PROFILE.md, *Integers*).
`narrow.c`'s `n_out` passes narrow arguments (negative signed values,
unsigned ones with their top bit set) to `ext.S`'s foreign callees,
which check the low 32 bits of each argument register: the unit must
extend its narrow arguments to 32 bits, as GCC's and Clang's callees may
expect. `_Bool`: `narrow.c`'s `n_ret_b` converts a `long` to its
`_Bool` result (`probe.c` checks 0 and 1 from 0, 256, -1 and a value
with only high bits set), `dirty.S`'s `d_b` and `d_b0` return 1 and 0
with garbage above bit 7, and `n_out` passes `_Bool` arguments converted
from 256, `k` and `k - 1` to `ext.S`'s `x_extb`, which checks each is 0
or 1 zero-extended to 32 bits. `tests/lean/BoolTests.lean` checks the
lowering of the conversion to `_Bool` and the intake's `_Bool` checks. `abi.py narrow` builds and runs it with the harness's compiler
command line (`--cc` split as a shell command, `CC_UNDER_TEST='gcc -O2'`
works) and non-PIE code model (`-fno-pie`, links `-no-pie`), and tells
a build failure or a crash (exit 2) from an observed mismatch (exit 1).
The quick mode runs it with gcc -O0 (must pass), with clang -O2 when
present (must show a wrong value at `n_wide` or `n_mix`, run with
`--values`, which skips the probes indexing a table with an argument, so
that the program runs to completion: Clang's callees rely on their
callers extending narrow arguments to 32 bits, so this shows the test can
fail), and with the compiler under test.

**Varargs calls** (`tests/abi/varargs/`, issue #687). `caller.c`,
compiled by the compiler under test, calls `callee.c`'s variadic `vmix`
(gcc), which reads its trailing arguments with `va_arg` at the types its
first argument names and folds them into one value, with none to five
trailing arguments of the integer types and pointers (`char`, `short`
and `_Bool` among them, promoted to `int`, and a null pointer); each
call goes through `al.S`'s `vmix_al`, which records `%al` and counts its
entries; a call of the `void` `vput` (through `vput_al`, with its own
slot and count) stores the same fold in a global; and call 9, of
`vmix2`, passes an `int` to a named `short` before the format. Calls 10,
11 and 14 pass 22, 8 and 7 arguments in all through `vmix_al`, the
seventh on the stack (narrow ones and pointers among them; call 14's
one stack argument alone in its slot); call 16, of `vmix6`, has six
named parameters, so that the callee's first `va_arg` reads the overflow
area; calls 17 to 21 (#868) pass floating trailing arguments, which
`vfold` (called by `vmix`, and by `vmixd` for call 21) reads with
`va_arg` and records by position as their 64 bits (copied with
`memcpy`), compared one by one as well as through the fold: one `double`, a `float`
promoted to `double` and a negative one among integer arguments, eight
(the most the slice passes), two after eight trailing INTEGER arguments
(the seventh to ninth INTEGER operands on the stack), and, through
`vmixd_al`, seven after a named `double` of `vmixd`; and call 12, of `vclob`, passes
12, which the callee folds and then overwrites in its stack argument
area (through GCC's `va_list`; check 15: it scribbled their 48 bytes);
the caller then rereads the values it passed (check 13; their addresses
escape to `vkeep`, in another unit, before the call, so that the
caller's compiler, which compiles its unit on its own as the harness
does, reloads them): the area is the callee's (psABI 3.2.3): it is the bottom of the
caller's frame (lean-cc's outgoing area), and the caller's locals,
spills, saves and return address are above it. The caller
checks each value (the fold is a polynomial in unsigned arithmetic, so
a wrong register or wrong bits almost surely change it; a pointer is
observed by its target, or by whether it is null), and, for each call
through a shim (all but the direct calls 9, 12 and 16, of `vmix2`,
`vclob` and `vmix6`), that `%al` is at most 8 (psABI 3.5.7), for calls
17 to 21 also at least their number of floating arguments, and that the call
entered its own shim once and the others not at all, exiting for the failing call `n` with `n` for a
wrong value, `100 + n` for a `%al` above 8, `150 + n` for one below the
floating count (calls 17 to 21 check `%al` before the value, since a
GCC `-O0` callee here, entered with `%al` zero, skips saving the vector
registers, so its `va_arg` may read stale bytes, which can happen to equal
the expected ones, while one entered with a nonzero count too low saves
the registers its `va_arg` reads, and only the count check sees it) and `200 + n` for a call
that missed its shim or entered another (the three shims' entries are
counted together) (13 if a value passed to `vclob` changed, 15 if
`vclob` did not scribble its 48 bytes).
That the frontend promotes a narrow trailing
argument is not observable there (the emitter extends narrow arguments
anyway). `abi.py varargs` builds and runs it with the harness's compiler command
line and code model, and tells a build failure or a crash (exit 2) from
a mismatch (exit 1); with `--link-cc` the objects are linked by that
command. The quick mode runs it with gcc -O0 (the reference), with the
compiler under test, and with lean-cc's checked link
(`-fvcc-require-image-check`) of its caller and the GCC objects.

Floats, aggregates, unions, packed types, the rest of varargs
(aggregate arguments, calls of more than 22 INTEGER or eight SSE
arguments, and the varargs builtins in variadic definitions, with the
forwarding tests of PR 1b, #1242; variadic definitions themselves are
admitted since varargs-defs PR 1a, tests/intake/accept/va-overflow.c;
`long double` stays outside by the slice's policy, PLAN.md; the outbound
varargs test above
covers integer, pointer and `double` arguments, INTEGER ones in
registers and on the stack) and function pointers
(the rest of PLAN.md's item 2) belong to their own language slices.
`gen_abi.py` gains those parameter kinds with them, and bumps
`GENERATOR_VERSION`.

## Self-tests

Until `lean-cc` compiles C, the harnesses have to be shown able to fail.
Each quick mode ends with a completion trailer, `difftest: N results`
(`abi: N results`), N the number of its PASS, FAIL and SKIP lines;
`tests/run.sh` fails a harness whose last line is not that trailer, so
one that stopped early, or returned 0 having run nothing, is not a pass
(#649; its other sub-harnesses, the mutation-check, tracker, link-image
and bench tests, end the same way, and since #773 so do the driver
children under `tests/driver/`, `tests/build-systems/run.sh` and
`selftest.sh`, `tests/visibility/run.sh`, `tests/emit/smoke.sh` and
`tests/regalloc-corpus.sh`; `tests/difftest/quick.sh` checks the unit
tests' own trailer, `difftest unit: N results`, the same way).
The quick modes (`tests/difftest/quick.sh` and `tests/abi/quick.sh`, run
by `tests/run.sh`) check:
- the unit tests of `harness_test.py` (run by `tests/difftest/quick.sh`
  only; they cover both harnesses' pieces), each a regression for a way the
  harnesses could pass without testing: empty seed ranges, launch
  failures, the two lean-cc refusals (exit 1 with the message; a crash, a
  timeout or another status after it is broken) and the slice-check
  probe, a compiler-under-test crash on a file gcc rejects, the init guard
  not hiding a crash, the kinds and data sizes of compile-only objects,
  a corpus program exiting 223 under the sanitizers, sanitizer
  reports and the sanitizer probe (a timeout, a launch failure, a crash,
  a trap or a failing status without the expected diagnostic is not
  detection), interpreter replies (exit statuses 0..255, exact bytes),
  the slice checker's verdicts (a crash, a timeout, an exit without a
  diagnostic are checker errors, never rejections), the c-testsuite
  oracle (exit 0; stderr is part of the expected output; it binds the
  compiler under test whatever an interpreter permits; a file with an
  `.expected` must define `main`), compile-only detection by `nm` and the
  check of the tested object (an empty file, or other external symbols,
  fail), inconclusive verdicts on corpus programs (a crash on the delivery
  path still fails), a reference compiler killed by a signal (a failure,
  not `reference-rejects`), run-to-run variation under the uninitialised-read
  guard (not `uninit-dependent`), absolute paths for the interpreter, the
  redaction of exported corpus results, slice diagnostics for paths with
  spaces, the probe's rejection rule (a crash after a diagnostic is
  broken), the lexical check of `+fnptr` programs, no reduction of a
  `slice-check-error`, the manifest records of the corpora (including the
  c-testsuite licence evidence and the `00001.c` exclusion), the reducer script's quoting, the
  generators' slice features (arrays, pointer arithmetic, compound
  assignment, `++`/`--`, calls back from the environment, no function
  pointers), the fresh budget of every top-level call, and the ABI
  probes;
- the generators are seed-reproducible, and their output passes the
  lexical check (240 differential programs, with single programs for the
  feature checks, and 50 ABI pairs) and, whenever `lean-cc` has the
  frontend, the real slice check (1,440 differential programs in the
  batches and medium seed 5 pinned, 200 ABI pairs); the opt-in function
  pointers (`+fnptr`) pass both too, the
  lexical check with its function-pointer allowance, since fn-ptr F3b-i;
- gcc against gcc agrees on every seed, through both links. For the
  differential harness the quick mode also checks gcc -O2, and clang -O1
  when it is installed, so the programs are not sensitive to the
  optimisation level;
- the fault wrapper with no fault (`fault_cc.py --fault=none`) passes;
- the harnesses detect each fault injected by `fault_cc.py`. It compiles
  with `gcc -O0 -S`, rewrites the assembly, and assembles it. The
  differential harness must find at least one disagreement in the quick
  range for each mode:
  - `sub-as-add`;
  - `xor-as-or`;
  - `sar-as-shr`;
  - `lt-as-le` (`setl`→`setle`, `jge`→`jg`);
  - `stack-arg-shift` (reads the second stack argument for the first);
  - `clobber-rbx` (overwrites `%rbx` on entry);
  - `misalign-stack` (moves `%rsp` 8 bytes after the prologue).

  The ABI harness must find at least one failing seed for each of
  `clobber-rbx`, `stack-arg-shift` and `misalign-stack`. In practice it
  finds one on every seed. It must catch `stub-abi_run` (an `abi_run`
  that returns at once) and `skip-abi_clobber` (the call of `abi_clobber`
  replaced by a copy of its argument) on every seed, by the call-sequence
  check, `misalign-abi_clobber` (that call made with `%rsp` 8 bytes off,
  restored afterwards) on every seed, by the helper's own alignment
  check, and still run the callee probes with `ABI_SKIP_PROBES` exported.
  It
  must also catch a callee clobbering `%rbx`
  with the caller's liveness checks alone (gcc -O2 caller, probes
  skipped), and a caller unit clobbering `%rbx` in `abi_run` with the
  probe around `abi_run`;
- the delivery path: `--fault-in=link` puts the fault only in the
  compiler's own link (`-c` stays right). Both harnesses must catch
  `sub-as-add`/`clobber-rbx` there, the ABI harness in exactly the
  `delivered-by-cut` combination, and a failing link
  (`--fault=refuse --fault-in=link`) is `cut-deliver-fail`;
- the interpreter hook, with `fake_interp.py`: unique verdicts give
  three-way agreements; a `set` verdict containing gcc's observation and
  that of the `sub-as-add` compiler accepts the faulty compiler's
  different, permitted outputs; a wrong unique verdict is
  `interp-disagree`; a reply followed by a failing exit status, and a
  malformed reply, are `interp-error`; `unsupported` is inconclusive,
  never a pass; and without an interpreter the coverage is `pending`;
- reduction works end to end (*Reproducers*), and an out-of-slice
  candidate is not interesting for the reduction of a compile failure;
- a program with signed overflow is classified `invalid` by its
  sanitizer report, also one that prints nothing and exits with the
  sanitizers' own status, so that only the report on stderr tells it
  apart. This runs only when a UBSan build is available (an MSan-only
  configuration is recognised and skips it);
- the corpus mode, on a local corpus (in-slice programs, one checked
  against an expected output, a compile-only file, an out-of-slice file
  skipped; each selected file's exit statuses in the summary, a failing
  one's equal to its case's; the PASS line of a corpus counting the
  classes, never claiming agreement for a compile-only file; a fault
  detected; a wrong expected output `invalid`; a program
  that does not link `invalid`; a program reading an uninitialised local
  `uninit-dependent`), with a slice checker that passes its probes and
  then crashes (every case `slice-check-error`, the run fails; likewise
  for `run`, which must not reduce them), with a diagnostic quoting a
  corpus file (only in `--raw-out`, never in the log or `--out`), on
  c-testsuite when its cache is present (the nightly `long` job fetches it; a present cache
  that does not verify is a failure, not a skip, and the self-tests check
  this on a copy with a changed `.expected`; also with a
  manifest whose checksum is wrong, which must be refused; with a
  manifest that does not exclude the unlicensed `00001.c`, refused; and
  from an alternate `$BENCH_CACHE`, whose files must be the ones run),
  and on the frontend corpus when lean-c-frontend is a dependency (also
  with a wrong recorded checksum, refused);
- the code model: with a simulated PIE-default gcc, a compiler under test
  that emits non-PIE code passes both harnesses (*Code model*);
- a configured `$INTERP_UNDER_TEST` stays out of the self-tests, which
  assume a two-way comparison or bring their own stand-in; it applies to
  the runs of the compiler under test;
- the compiler under test passes the quick range (differential seeds
  0–59, ABI seeds 0–99) and the corpora. Before `lean-cc` compiles C,
  this is skipped as described under *The compiler under test*.

`DIFFTEST_QUICK_SEEDS` and `ABI_QUICK_SEEDS` (`A:B`) change the quick
ranges. `DIFFTEST_SANITIZERS` (names, comma-separated) restricts the
sanitizer builds.

### Deliberate crashes and the core-dump helper

Several checks run a program that is meant to die by a signal that dumps
core (SIGSEGV, SIGABRT, SIGILL). On the development host,
`kernel.core_pattern` pipes to systemd-coredump
(`|/usr/lib/systemd/systemd-coredump ...`) and `kernel.core_pipe_limit`
is 16. There the kernel starts the helper for each such death of a
dumpable process (up to that many at once), and does not reap the dying
process until the helper has read it. That cost about 1 to 5 s per death
there, and passed a check's 120 s limit under load. `RLIMIT_CORE` 0
(`ulimit -c 0`) does not prevent it: the kernel does not apply the limit
to a pipe, and passes it to the helper, which as configured there stores
no core then, but has still run. So each deliberate crash is set up in
one of three ways, each skipping the helper while the process still
dies by its signal. What is preserved is the signal: a Python caller's
negative return code, and a shell's 128 + N. The wait status's
core-dump bit, and a shell's "(core dumped)", can go.

- A C program the suite writes and builds calls
  `prctl(PR_SET_DUMPABLE, 0)` before it crashes. Where it has no C
  library, it makes the same system call directly: 157 on x86-64 Linux.
  The kernel dumps no core of a process that is not dumpable, and starts
  no helper. An ordinary `execve` resets the attribute, so the program
  has to set it itself. Not being dumpable also stops an ordinary
  debugger from attaching.
- A shell script, which cannot make that call, first sets its own core
  limit to exactly 1 byte: `prlimit --pid $$ --core=1:1` (util-linux).
  bash's `ulimit -c` counts blocks, of 1024 bytes in its default mode
  and 512 in POSIX mode, so `ulimit -c 1` is not 1 byte. For a pipe
  pattern, the kernel's `do_coredump` treats a limit of 1 as its guard
  against a recursive dump (the helper itself runs with that limit) and
  gives up before starting the helper. For a file pattern, 1 byte is
  less than any core, so none is written. The limit is inherited, so it
  also covers what the script runs.
- The differential and ABI harnesses set their own core limit to that
  1 byte, soft and hard, once, when `tests/difftest/harness.py` is
  imported (`core_limit`). Every command a process that imports it
  starts then inherits the limit, whether or not through `harness.run`.
  The programs their self-tests build with deliberately wrong compilers
  crash by design, as may any program under test. A process whose hard
  limit is already 0 cannot raise it to 1. The import then leaves the
  limit as it is, and those crashes start the helper again. A descendant
  may lower its own limit, but cannot raise it above 1, so none of them
  leaves a kernel core dump. (gdb's `generate-core-file` is a separate
  operation.)

The sites refer to this section.

## CI

Hosted CI (`.github/workflows/ci.yml`) is started by pushes to `main` (a
newer push replaces a run still pending, so not every revision is
checked) and on demand, never on PRs: PRs are merged on the local gate's evidence, which
covers the areas a change touches. It checks only what is essential, and
must stay fast and cheap (ledger 200; about 10 minutes with a warm cache):

- `lake build`, and the Cerberus witness's Lean check modules
  (`VerifiedCC.Spike.WitnessProbes` and `VerifiedCC.Spike.WitnessCheck`,
  named explicitly);
- `scripts/dep_pins.py` (the dependency checkouts at their pins);
- `scripts/audit.sh` (forbidden constructs, the import-ownership checks
  and the pins);
- `scripts/check-axioms.sh` and `scripts/statement-deps.sh`;
- a smoke subset of `tests/run.sh`:
  `--only fixtures,intake,emit,workflows`, with actionlint required.

It caches elan and `.lake`, restoring both before the build and saving
them straight after it, so that saving no longer needs the later steps to
pass (the cache action's own save runs only when the whole job succeeds:
while `main` was red no run saved, and after a manifest change in December
2026 no cache matched, so every run built cold until one passed). A save
still does nothing when its key already exists (keys are immutable) and
only warns when the upload fails. The `.lake` key hashes the Lean sources,
the manifest and `lakefile.toml`; the restore takes an exact match of it,
else the newest cache of the same image, toolchain and manifest, else the
newest of the same image and toolchain (after a dependency bump), else
none, and Lake then rebuilds whatever is missing or out of date.

The rest runs nightly, in `nightly.yml`'s `long` job, in the same pinned
container: every check above (the witness modules named explicitly too),
every area of `tests/run.sh` (the differential and ABI quick modes,
`bench-smoke.sh`, the sample theorems, the mutation-check and tracker
tests, the pinned real build-system projects), with c-testsuite and
actionlint fetched, and `scripts/audit-selftest.sh`. Once the build has
passed, the audit, its self-test, the axioms and the statement
dependencies run there before the suite, each in its own step, so that no
area's failure or hang can hide them; the build and the suite each have a
150-minute limit, inside the job's 360, and each fetch is a step of its
own, which the suite does not depend on. `long` restores CI's `.lake` cache read only. The
other nightly jobs (`kernel`, `difftest`, `cerberus`, `pinned`) and the
weekly mutation checks are unchanged. Locally, `tests/run.sh` with no
option still runs every area, and the gate is unchanged.

## Nightly

The `difftest` job of `.github/workflows/nightly.yml` runs these steps:
1. It probes `lean-cc`. If `lean-cc` does not compile C yet (probe exit
   3 or 4), it sets `CC_UNDER_TEST=gcc` and records a notice. From probe
   exit 4 on, it requires the real slice check (`--slice on`). Without
   an interpreter it records that interpreter coverage is pending.
2. With the real slice check, it checks generated programs with it:
   seeds 0–9999 (medium), 0–1999 (large) and ABI seeds 0–1999.
3. It runs the differential harness on:
   - seeds 0–9999 at size medium;
   - seeds 0–1999 at size large;
   - an open-ended range of 5000 seeds starting at
     1000000 + 5000 × the run number, so each night tests new programs.

   All three use `--reduce`.
4. It fetches c-testsuite (`bench/fetch.sh c-testsuite`) and runs the
   corpus mode on it and on the frontend corpus.
5. It runs the ABI harness on seeds 0–1999.
6. It uploads `tests/out/nightly`: the summaries, and the cases with
   their reproducers (corpus cases by path, checksum, class and exit
   statuses only: no diagnostics or output, and no `--raw-out`).

The job sets `TMPDIR` to the runner's temporary directory in its first
step (`$RUNNER_TEMP` into `$GITHUB_ENV`): the `runner` context is not
available in job-level `env`, and a workflow that uses it there is
rejected before any job starts. `tests/run.sh` runs
`tests/workflow_check.py` on every workflow (`.github/workflows/*.yml`), which checks the contexts
of workflow- and job-level `env`, each scope with its own allowlist
(workflow-level `env` has no `matrix`, `needs` or `strategy`), and runs
`actionlint` (with `.github/actionlint.yaml`, which names the
self-hosted `bench-pinned` label). In CI and in the nightly `long` job
actionlint is mandatory: each fetches the release pinned in
`tests/MANIFEST` (`[actionlint]`, v1.7.12, archive and binary checksums;
`bench/fetch.sh actionlint`) and runs `tests/run.sh` (CI: its smoke
subset, which includes the workflows area) with `REQUIRE_ACTIONLINT=1`,
under which a missing actionlint fails. `long` passes the fetched
actionlint to the suite only when its fetch step passed, so a failed
fetch fails the workflows area rather than running an unverified file. Elsewhere it runs if installed.
actionlint checks each `run:` script with shellcheck, which
`tests/workflow_check.py` hands it explicitly (`$SHELLCHECK`, else on
`PATH`): without one the integration is off and the check says so, and
under `REQUIRE_ACTIONLINT=1` a missing shellcheck fails too (the pinned
container of `ci.yml` and `long` installs the image's). Before, actionlint used a shellcheck only if it
found one, so the same workflow passed on a host without it and failed
in CI. Its pyflakes integration is always off (no workflow has a
`shell: python` step).

## Daily local run of main

A PR's gate runs only the areas its change touches (decision 57:b), so
`scripts/daily-main.sh` runs the full suite on main every day at 03:00
Sydney time (AEDT in summer), by cron on the dev host. It refreshes a
dedicated worktree at origin/main (`/var/tmp/daily-main/wt`) and runs
`bench/fetch.sh c-testsuite`, `bench/fetch.sh actionlint`, `lake build`,
the gate's checks (statement-deps, check-axioms, audit, spec-imports,
pipefail-lint, the mutation-check and tracker unit tests) and
`tests/run.sh` with every area (a failed build skips the rest), in one
user scope capped at 64G and 32 CPUs. It compares the failures with the
last run that observed each check: a gate check by its name only (new if
it fails now and there is no earlier result for it, or the last one
passed; a run that stopped before the check leaves the earlier result in
place), the tests one by one, by the names on tests/run.sh's FAIL lines,
against the last run in which tests/run.sh ran every area and finished
with a summary that agrees with its exit status, passed some test, had a
FAIL line for each failure it counted and no more than 5000 FAIL lines. When there are new ones it files
one issue, "Daily main run DATE TIME AEDT: N new failures" (AEST in
winter), with the failing names, the last lines of a failing check's log
or a failing test's FAIL line, as far as the body holds them, and main's
revision, unless an open issue of the script's already lists them all.
Failures it could not file (GitHub down, or more than one issue holds)
go first in the next run's issue. `scripts/daily_main.py` is that report
step, and `tests/daily_main_test.py` tests it, and runs the script twice end to end against a scratch repository: once with the directory it was started from removed while its suite runs, and once with a differing version on main, run as a candidate and installed. Cron runs the installed copy in `~/.local/share/vcc-daily-main`. Each run works from a snapshot of the script and its helper of its own, in the state directory. A run started by cron or by hand makes it as it starts, before it takes the state's lock, under a shared lock that installing a version takes exclusively (if the directory it was started from has gone already, it copies the version its entry point names now); a candidate runs from a snapshot its launcher makes from the worktree. So installing another version while a run goes on (from another state's run, say) cannot take its report step away (#675). A version installed by hand outside that lock can still remove a directory as a starting run is about to copy it. The log is
`/var/tmp/daily-main/cron.log`; each run's check logs (and, once
reported, its `report.json`) are in `/var/tmp/daily-main/runs/`, the
newest 30 kept, and any not yet reported kept until it is.

## Exit criteria for milestone 3

These are the proposed numbers for milestone 3, with `CC_UNDER_TEST` =
`lean-cc` and the default feature set. Each run counts every failure
class.
- **Differential:**
  - seeds 0–9999 (medium) and 0–1999 (large), with 0 disagreements, 0
    compile, link or delivery failures, 0 invalid or out-of-slice
    programs;
  - the in-slice cases of c-testsuite and the frontend corpus, with 0
    failures;
  - the open-ended nightly range clean on 7 consecutive nights.

  Until the frontend interpreter is connected these are two-way results,
  and the interpreter coverage is reported as pending; once it is, report
  the three-way and `interp-inconclusive` counts as well.
- **ABI:** seeds 0–1999, all four combinations and the delivery path, 0
  failures. Until stack parameters (#755) every pair was a rejection of
  `lean-cc` (`[bounds.params]`); since then the criterion applies.

The quick ranges in `tests/run.sh` ran in CI from the first day that
`lean-cc` compiles C; since ledger 200 they run nightly, in the `long`
job (*CI*).

## Third-party generators

Csmith and YARPGen (PLAN.md, *Testing* item 1) cannot be restricted to the
first slice:
- Csmith's programs use the fixed-width integer types and casts among
  them, its loops are `for` loops, and its runtime header prints through
  `printf`;
- YARPGen generates many integer types and arrays.

So milestone 3 uses `gen_slice.py`. Csmith and YARPGen are added with
the all-integer-types slice, the first slice whose programs they can
produce. Each gets a `kind: tool` record in `tests/MANIFEST`, with:
- its pinned revision and checksums;
- licence evidence;
- a statement that only its output is used and nothing is redistributed;
- a pinned build in the nightly job.

They plug into `difftest.py` as further generators, through the same
`classify` path.

## Build systems (PLAN.md, *Testing* item 3; milestone 5)

`tests/build-systems/run.sh LEAN-CC OUTDIR`, run by `tests/run.sh`,
builds real projects with `CC=lean-cc` (its header comment lists every
check).

**The toy projects** (original work, Apache-2.0), one per build system:
`tests/build-systems/autoconf` (Autoconf and Automake), `cmake` and
`meson`, sharing the C sources of `tests/build-systems/common`. Each has
two translation units in a static library (`arith.c`, `seq.c`), a
demonstration program and a test program, two configure-time link probes
(`putchar`, which must link, and `mini_no_such_function`, which must not;
both programs are in the slice), and its own test runner (`make check`,
`ctest`, `meson test`). Each is built with gcc (the control) and with
lean-cc. With lean-cc it must configure with the configuration header
gcc's gets, build with every object lean-cc's (listed), pass its tests,
keep the dependency information gcc's gives, but gcc's implicit
`<stdc-predef.h>`, which the frontend does not read (issue #540; the
sources include no system header), and rebuild after a header
changes (Autoconf and Meson only: Automake's `.deps`, Ninja's deps log;
CMake writes no `-MD` files for a compiler it does not identify, so its
dependency tracking is not compared), and both programs must pass
the linked-image check. The driver runs it on the build system's link,
from the unit records of lean-cc's objects (docs/DRIVER.md, *Checking
separate links*). The harness runs it again from the records alone
(`lean-cc --check-image=FILE`) and against the sources
(`--check-image --c-unit`), each unit at the optimisation level the
build compiled it at, read from the recorded compiles (with `CFLAGS`
unset, Autoconf gives a compiler that defines `__GNUC__`, as lean-cc
does, `-O2`, with `-g` too where the compiler accepts it, which lean-cc
does since M11 D1b3a; CMake's and Meson's builds here are at `-O0`). The
projects are linked with
`-no-pie -Wl,-z,now -Wl,--emit-relocs`, as the driver links them on a
host whose gcc does not default to PIE.

Autoconf's native configure must succeed: its check "whether we are
cross compiling" compiles, links and runs a program that calls
`fopen ("conftest.out", "w")`, whose string literals are in the slice
since the string-literal expressions PR (if it fails, the failure is
reported and the rest is checked on a cross build,
`--build=x86_64-unknown-linux-gnu --host=x86_64-pc-linux-gnu`). Meson's
setup and build with its defaults must succeed: its default `debug`
build type passes `-g` (and `b_staticpic`'s `-fPIC`), which lean-cc
carries out since M11 D1b3a (line rows; PLAN.md's milestone 14
line-table exit), and the `-Ddebug=false` tree, the workaround before
it, is set up, built and tested too.

Autoconf 2.69 is skipped (its test program `int main ()` has no
prototype); CMake identifies lean-cc as an unknown compiler
(`CMakeCCompilerId.c` is outside the slice), so it passes no
compiler-specific flags (no `-MD` dependency files, no `-fPIC`) until the
slice covers that file.

**The pinned real projects** (`tests/MANIFEST`, kind tool, except zlib,
which is kind bench as the input of a benchmark workload too): expat 2.6.4
(Autoconf and Libtool, MIT), zlib 1.3.1 (CMake, Zlib) and inih r58 (Meson,
BSD-3-Clause), built when `bench/fetch.sh expat zlib inih` has fetched them
(the nightly `long` job does; CI does not). Each is configured and built
with gcc as the control, then with lean-cc, whose build must either succeed
or fail cleanly: every lean-cc error a slice rejection with its reasons, a
rejection by lean-c-frontend with its diagnostics, or the refusal of a
named option with its reason. The log summarises the reasons, so it says
what each project waits for. As checked at main `c66ab0614` (2026-12-20:
Expat's configure run with `CC=lean-cc`, and each zlib and inih source
compiled once with `lean-cc -c`, zlib's with the flags of the tracker's
`zlib` row, `scripts/tracker/programs.toml`):

| Project | Where lean-cc stops | Waiting for |
|---|---|---|
| expat | configure (Autoconf 2.71): "Expat requires a C99 compiler". Autoconf 2.71's C99 test program declares a variable-length array unconditionally (it does not consult `__STDC_NO_VLA__`, which lean-c-frontend's profile defines), so it stops at `[profile.vla]` | VLAs (milestone 9); behind them, the same test program has other blockers, among them (not a complete list): automatic `va_list` objects (in the System V AMD64 ABI an array of a structure, here declared without an initialiser, which the intake refuses, though `va_start` and `va_copy` then initialise them) with `va_copy` and `va_arg` (of a `double` too), variadic definitions, function-pointer parameters and an indirect call, `float` and `double` operations and initialisers, `_Bool` compound assignments and a flexible `double` array member |
| zlib | standalone compile probes (each library source compiled once, not the CMake build): 3 of the 15 compile (`adler32.c`, `gzclose.c`, `gzlib.c`); the other 12 are outside the slice | among others (not a complete list): structures and unions (members, assignment, uninitialised locals), function pointers (`zalloc`, `zfree`), identity pointer casts, definitions with eight parameters and calls with eight arguments, enumerated values, `gzvprintf`'s `va_list` parameter and `gzprintf`'s variadic definition; and, in single files, multidimensional arrays and a type-punned access (`crc32.c`, `[slice.pun]`), backward `goto`s (`inffast.c`, `[slice.goto-back]`), a call in an expression whose other accesses the call's body could order (`inflate.c`, `[slice.call-order]`, decision 72): a conservative guard, which fires here on `strm->adler = state->check = adler32(0L, Z_NULL, 0)`, defined in C17 (`adler32` touches neither target); docs/C-SEMANTICS.md's `pick` and `peek` are examples of the cases the semantics defines less than C17 does (C17 6.5p2, 6.5.2.2p10); and an unsequenced union access (`trees.c`, `[slice.union-unseq]`), also a guard hit: that guard refuses both cases C17 already leaves undefined (`u.i++ + u.i`, 6.5p2) and defined ones on separate members |
| inih | a standalone compile probe (`ini.c` compiled once with `lean-cc -c`, not the Meson build): `ini.c` outside the slice, with 24 diagnostics: function-pointer parameters, indirect calls and casts (23) and an uninitialised automatic structure (1) (its `-fvisibility=hidden`, from `gnu_symbol_visibility`, is honoured since #245) | function pointers (fn-ptr F3a and F3b), the identity cast of a function pointer to its own type (`(ini_reader)ini_reader_string`, `ini.c:302`; fn-ptr work after F3b-i, #782, which leaves it refused, plan #712; #808 admitted only object pointers' identity casts) and aggregates PR A. Separately, `ini_parse_file` calls `fgets` through `(ini_reader)fgets`, a type incompatible with `fgets`'s (its third parameter is `void *`, where `fgets` takes `FILE *`; C17 6.7.6.3p15, 7.21.7.2p1): the cast is allowed (6.3.2.3p8), but the call through it is undefined (6.5.2.2p9): passing inih's file-based tests does not establish defined behaviour there (PLAN.md, milestone 14) |

The lean-cc builds run with a `PATH` whose first directory holds only
copies of `tests/build-systems/lean-cc-wrap.sh`, as `cc`, `gcc`, `c99` and
`clang`, and get that `cc` as `CC` (one word, whatever the checkout's
path); the gcc controls run with the original `PATH`. The wrapper runs
lean-cc, and nothing else (it refuses any other compiler), with that
directory removed from `PATH` (so lean-cc's own host gcc is the host's),
and records each invocation's arguments, working directory, diagnostics,
exit status and, after a success, the SHA-256 of each output as lean-cc
left it. It checks each output while it still exists, before the build
system can read or delete it: an object or an executable without
lean-cc's `__vcc_` symbols (assembly without its `__vcc_` labels) fails
that compile, with status 99; the one exception is lean-cc's empty object
for a unit that defines nothing (Automake's dependency probes), which has
no symbol at all (gcc's has its file symbol) and no contents beyond notes. Each invocation is judged on its own record, after a successful
build as well as a failed one: a crash, a signal, a timeout, an internal
error, a preprocessor-subprocess failure (`[cpp.failed]` and the other
`cpp.*` infrastructure diagnostics), a host tool's crash that lean-cc
reports with its own status 1 (`'gcc' failed with exit status 139`) or any
crash marker (`Segmentation fault`, `core dumped`, `terminated by signal`,
collect2's `ld terminated`, gcc's `Killed signal terminated program`,
`internal compiler error`, and Make's report
of a recipe killed by a signal, `*** [TARGET] Terminated` and the like, or
a signal-encoded `Error N`, N >= 126), whatever the exit status, fails,
whatever expected rejections the same build has; the build tools' own
logs must show no crash marker either (a sub-make's crash): every `*.log`
and `*.yaml` (CMake's `CMakeConfigureLog.yaml`) and every `*.txt` under
`CMakeFiles` or `meson-logs`.
Every invocation that exits 1 needs a recognised reason: a clean
rejection, whose slice reasons match its own intake-id lines, whose
frontend rejection has its error with an id, and whose refused option
gives its reason (source paths may contain spaces), or, in a configure
step only, a host tool's status 1 (a probe that compiled and failed at the
link) or gcc's "no input files" (CMake runs the compiler without input to
identify it).

Provenance is by construction: after every configure step and every
build (the Meson default build and the real projects included), every
object and every other ELF file in the build tree (an executable, a
configure-time `a.out`), a symbolic link resolved with `realpath`, must
match, by path for an object and by content for the rest (CMake copies its
checks' executables), an output the wrapper recorded from a successful
lean-cc invocation; and every object must carry lean-cc's local `__vcc_`
symbols. So a gcc object (even with `-fno-ident`), a copied object, a link
to a gcc object, or an executable no recorded invocation made, fails. The
negative configure-time probes (`mini_no_such_function`) must compile and
be refused by the linker, not the compiler. Meson's default build must
succeed, with `-g` in every recorded compile and the debug setting in
each object's unit record (since M11 D1b3a; before it, a failure on
exactly its `-g` refusals was accepted). Every source tree a build
uses is a private copy made with `cp -RL` that must contain no symbolic
link, and nothing is written through the cache: each real project's
cached record is first copied to a private snapshot, which is verified
and must have no link, and every tree a build uses is copied from that
snapshot. expat's gcc control runs on its own copy, both configures run
with `--disable-maintainer-mode`, and both copies' `configure` are checked
against `tests/MANIFEST` afterwards, so a regenerated script fails. After
`mini.h` is touched, Autoconf's `make check` and Meson's `ninja` must
rebuild every object (all four include it).

The harness and the self-tests start from a known environment: `CDPATH`,
`DEPENDENCIES_OUTPUT` and `SUNPRO_DEPENDENCIES` unset, and `LC_ALL=C`, the
locale in which the build tools' crash diagnostics are matched; every `cd`
names an absolute or `./` path. Everything is built in a private
workspace, a `mktemp -d` directory (mode 0700) under `TMPDIR` resolved with
`realpath -e` (absolute, no symbolic link; one with whitespace or a
newline, before or after resolution, is refused), every directory of
whose path is owned by the user or root and is not writable by its group
or others unless sticky (the driver's rule for its staging directory),
which is the working directory, too; the self-tests run their deliberate crashes there, with
core dumps off. Only at the end are the workspace's logs copied into
`OUTDIR`, as plain files, into a new `OUTDIR/logs.XXXXXX` written from
inside it; the workspace is then removed. If the logs cannot be
published, the run fails and the workspace is kept. So nothing is built in `OUTDIR`,
and another process adding an entry to it cannot redirect a write.

Deletion is safe by construction (PR 50's second review): the harness
and the self-tests remove only directories they made with `mktemp -d` in
the same run (one helper, which refuses any other path, and a directory
put in the place of one it made: its device and inode must be the ones
recorded when it was made). A caller's
`OUTDIR` is never deleted or emptied: it must not exist (it is then
created) or be an empty real directory, checked after stripping trailing
slashes and resolving its parent; a symbolic link (with or without a
trailing slash), a file, a non-empty directory (whatever its entries'
names), one that cannot be listed, or a path with a newline (also one that a link resolves to) is refused. The harness verifies the
pinned trees against the checked-in `tests/MANIFEST` whatever
`BENCH_MANIFEST` says, pins CMake's generator (`Unix Makefiles`), bounds
the demonstration programs with a timeout, and, under
`BUILD_SYSTEMS_REQUIRE=toy,real` (as the nightly `long` job sets it) or `toy` (a local setting), fails a part
that cannot run instead of skipping it. `tests/build-systems/selftest.sh`
(run by `tests/run.sh`) tests each of these (PR 50's first six reviews).

There is no fallback to another compiler (PLAN.md, *Goal*: "There is no
fallback path that would hide a failure"; *Testing* item 7: zero
fallbacks): a project outside the slice fails.

**Host tools.** The toy projects need Autoconf >= 2.70 with Automake,
CMake >= 3.16, and Meson with Ninja; each part is skipped when its tool is
missing. The pinned CI container (`ubuntu:24.04`, `ci.yml` and nightly's `long`,
`docs/TOOLCHAIN.md`) installs `autoconf automake cmake meson ninja-build`
from apt (Autoconf 2.71). On the development host
(Autoconf 2.69, no Meson or Ninja) they were installed user-locally under
`/var/tmp/m5-buildtools`, put first on `PATH`: Meson 1.12.1 and Ninja
1.13.2 in a Python virtual environment (`python3 -m venv`, `pip install
meson ninja`), and Autoconf 2.72 built from `autoconf-2.72.tar.gz`
(sha256 `afb181a76e1ee72832f6581c0eddf8df032b83e2e0239ef79ebedc4467d92d6e`,
from ftp.gnu.org) with `--prefix=/var/tmp/m5-buildtools`.
