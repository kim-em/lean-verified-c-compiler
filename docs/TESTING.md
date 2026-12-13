# Differential and ABI testing

PLAN.md, *Testing*, items 1 (differential testing) and 2 (ABI interop),
for milestone 3 (the first slice: `int`, pointers, functions, `if`/`while`,
globals and external calls). The harnesses are ready before `lean-cc`
compiles C. Until it does, they run against gcc as a self-test and must
detect deliberately injected faults. Once `lean-cc` compiles C they test
it automatically: `tests/run.sh` and the nightly job switch over on their
own, with no change to the scripts.

| Script | Does |
|---|---|
| `tests/difftest/gen_slice1.py` | seed-reproducible generator of first-slice programs |
| `tests/difftest/rt.c` | the environment of those programs: their external functions (always built by gcc) |
| `tests/difftest/difftest.py` | `run` a seed range against the reference; `check` (the interestingness test); `reduce`; `probe` |
| `tests/difftest/reduce.py` | test-case reduction: cvise or C-Reduce if installed, else a built-in line-based reducer |
| `tests/difftest/check_slice1.py` | lexical check that a file stays in the first slice |
| `tests/difftest/fault_cc.py` | a deliberately wrong compiler (a gcc wrapper with one injected fault), for the self-tests |
| `tests/difftest/harness.py` | shared helpers: the compiler under test, running commands, sanitizer detection |
| `tests/difftest/quick.sh` | quick mode and self-tests, run by `tests/run.sh` |
| `tests/abi/gen_abi.py` | seed-reproducible generator of caller/callee pairs and their probes |
| `tests/abi/abi.py` | `run` a seed range in all four combinations |
| `tests/abi/abi_rt.c`, `tests/abi/abi_asm.S` | the ABI tests' driver and hand-written assembly helpers |
| `tests/abi/quick.sh` | quick mode and self-tests, run by `tests/run.sh` |

Every script, generator and runtime file is original work. No third-party
generator, test or tool is fetched (see *Third-party generators*). Python
is always run as `python3 -I`.

## The compiler under test

Both harnesses take the compiler under test from `--cc`, else
`$CC_UNDER_TEST`, else `.lake/build/bin/lean-cc`. The value is split as a
shell command line, so it may carry flags (`CC_UNDER_TEST="gcc -O2"`). The
harness only ever invokes it as `CC -c FILE.c -o FILE.o`. Linking is always
done by gcc, together with the gcc-built runtime.

`difftest.py probe` compiles a one-line program. It exits 0 if that
works, and 3 if the compiler is `lean-cc` refusing C input with its
documented milestone-1 diagnostic ("compiling C requires lean-c-frontend,
which is not yet available", `Driver/Main.lean`). It exits 1 on anything
else. The quick modes and the nightly job skip the compiler under test
*only* on exit 3. Once `lean-cc` accepts C, any failure to compile a
generated program counts as a failure. A changed refusal message also
fails rather than skips.

## Differential testing (PLAN.md, *Testing* item 1)

### The generator

`gen_slice1.py --seed N [--size small|medium|large] [--features ±name,...]`
writes one translation unit to standard output. The output depends only
on `GENERATOR_VERSION`, the seed, the size and the feature set (Python's
`random.Random(seed)`, whose sequence is stable across Python versions for
the methods used). `GENERATOR_VERSION` is bumped whenever a change alters
the output for some seed, so recorded seed ranges keep their meaning. Every
summary and every case records the version.

**Slice restriction.** The programs use only `int`, `int *`, `void` (as a
return type), function pointers of type `int (*)(int, int)`, functions
(up to eight parameters), `if`/`else`, `while`, `return`, globals
(`static` and external, initialised or not, and global pointers
initialised with addresses), and calls to external functions. There is no
`for`, `do`, `break`, `continue`, `switch` or `goto`, no other type, no
cast, no pointer subtraction, no string, character or floating literal,
and no varargs (the program defines no variadic function and calls
none). `check_slice1.py` checks this lexically: the keywords, literals,
punctuators and casts. The quick mode applies it to 120 generated
programs. Pointer subtraction is excluded by construction: every `-` the
generator writes has `int` operands.

The operators covered are `+ - * / %`, the comparisons, `&& || !`,
`& | ^ ~ << >>`, unary `-`, `?:`, `&`, `*`, and `==`/`!=` on pointers.
The calls covered are direct calls, calls through function pointers,
recursion (direct, mutual, and through callbacks from the environment),
and calls with up to eight arguments, some on the stack. The generator
also has three features that are off by default because the first slice
does not list them: `+arrays` (arrays, indexing and pointer + int),
`+compound` and `+incdec`. `--features` turns them on. `gen_slice1.py
--list-features` lists all features.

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
  - so every run terminates, recursion is shallow enough for any stack,
    and no run does more than a few million operations.

The checks below confirm this for every program tested.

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
- `dt_apply`: calls back into the unit through a function pointer;
- `dt_finish`: prints the checksum and returns the exit status.

### One seed

`difftest.py run` does the following for each seed:
1. It generates `prog.c`.
2. It compiles `prog.c` with the compiler under test, then links it with
   gcc and `rt.c`. If this fails, the class is `cut-compile-fail` or
   `cut-link-fail`.
3. It builds the reference: `gcc -O0`, with `-Werror` on the warnings
   that mark a broken program (implicit declarations, missing returns,
   pointer/int conversions).
4. It runs both, with a 10 s timeout, and compares their standard output
   and exit status. A difference, a crash or a timeout of the compiled
   program is a `disagree`.
5. It builds the program with every sanitizer that works on the host,
   and runs each build. Each must exit cleanly with exactly the
   reference's observation. Otherwise the program is `invalid`. The
   builds are, in order of preference:
   - gcc ASan+UBSan, or clang ASan+UBSan if gcc's runtime is missing;
   - clang MSan, which catches uninitialised reads.

   `harness.detect_sanitizers` only keeps a sanitizer that reports a
   deliberate error. A reference that fails, times out or crashes is
   also `invalid`. An invalid program is a generator bug, and counts as a
   failure.
6. If an interpreter is given, it compares the interpreter's verdict
   (see *Interpreter hook*).

At the end, `run` prints the counters, writes `summary.json`, and exits 0
only if there was no failure:

```
difftest: 10000 seeds, 0 disagreements, 0 compile failures, 0 link failures, 0 invalid programs, 0 inconclusive (10000 agree) in 172.7s
```

The failure classes are `disagree`, `cut-compile-fail`, `cut-link-fail`,
`invalid` and `interp-disagree`. `interp-inconclusive` is reported, and
is neither a pass nor a failure.

Each failing seed is kept in `OUT/cases/seed-N/`:
- `prog.c`;
- `meta.json`: the seed, generator version, configuration, class, both
  observations and diagnostics.

`--keep` keeps passing cases too. The default `OUT` is
`tests/out/difftest`, which git ignores.

### Interpreter hook

PLAN.md requires comparison with the frontend's reference interpreter.
Exact equality is required only where the interpreter shows the
observation is unique; elsewhere the result must be in the permitted set.
Until the interpreter exists, the hook is unused. `--interp CMD` (or
`$INTERP_UNDER_TEST`) names a command run as `CMD prog.c rt.c`. It must
print one JSON object:

| `status` | other fields | the harness requires |
|---|---|---|
| `unique` | `exit`, `stdout` | the compiled program's (exit, stdout) equals them (else `interp-disagree`) |
| `set` | `outcomes`: list of {`exit`, `stdout`} | the compiled program's observation is a member (else `interp-disagree`) |
| `ub` | | nothing: the program is `invalid` (a generator bug, since programs are UB-free by construction) |
| `unsupported`, `out-of-fuel` | | nothing: counted `interp-inconclusive`, never as a pass |

Any other output counts as `unsupported`. The interpreter has to model
`rt.c`'s functions. `rt.c` is plain C, so an interpreter that takes
several translation units with `printf` in its libc model can run it as
the second unit. Otherwise an adapter maps the `dt_*` calls onto the
interpreter's external-contract format. Writing that adapter is part of
connecting the interpreter, once `LeanCFrontend.Interp` exists.

### Reproducers

`run --reduce` (at most `--reduce-max`, default 3, cases per run) and
`difftest.py reduce CASE` both minimise `prog.c` into `CASE/reduced.c`,
logging to `CASE/reduce.log`. The interestingness test is `difftest.py
check --meta CASE/meta.json FILE`. A file is interesting iff all of these
hold:
- it shows the case's failure class;
- the reference still compiles under the `-Werror` set;
- the reference terminates;
- every sanitizer build agrees with the reference.

So a reduction cannot drift into a program with undefined behaviour.
The reducer is:
- **cvise** or **C-Reduce**, if one is on `PATH` (`--reducer auto`).
  These are optional host tools. They are not fetched, and CI does not
  install them. If CI ever installs one, it gets a `kind: tool` record
  in `tests/MANIFEST` first.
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
under the `sub-as-add` fault, typically from 126 lines to 24. It then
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
    overwrites, an `int *` to a global whose address the callee checks,
    or a callback `int (*)(int, ...)` with up to 9 parameters.

  Results are `int`, `void` or `int *`. Each function:
  - checks on entry that the stack was 16-byte aligned at the call
    (`abi_align`);
  - checks every argument at the boundary;
  - writes through its value pointers;
  - calls each callback with known arguments, and checks its result.

  `callee_0` always has stack arguments, a value pointer on the stack,
  and a callback that itself takes stack arguments.
- **`caller.c`**: `abi_run` calls each function with known arguments.
  The arguments are literals, or variables. The caller then checks:
  - the result;
  - every write through a value pointer;
  - that its own live values survived the call.

  It also defines the callbacks, which check their own alignment and
  arguments. `abi_clobber` (assembly) returns an `int` with garbage in
  the upper half of `%rax`, and garbage in every other caller-saved
  register. The caller must still see the right value, and its live
  values must survive.
- **`probe.c`** (gcc only): calls every callee and every callback again
  through `abi_probe_call` (assembly). Before each call it:
  - loads sentinels into `%rbx`, `%rbp` and `%r12`–`%r15`;
  - puts garbage in the upper 32 bits of every `int` argument, in
    registers and on the stack;
  - aligns `%rsp`.

  After the call it checks the sentinels and `%rsp`. This catches a
  compiled callee that relies on the upper halves of `int` arguments, or
  does not preserve callee-saved registers. It does so deterministically,
  whatever gcc's register allocation.

Every check has a numbered site. A failing run prints its sites, and
`meta.json` maps them to descriptions, for example `callee_2: parameter 9
(stack) int value`.

`abi.py run --seeds A:B` compiles `caller.c` and `callee.c` once with the
compiler under test and once with gcc. It links all four combinations
with `probe.c` (gcc -O2), `abi_rt.c` and `abi_asm.S`, and runs each. A
combination passes iff it exits 0 and reports `abi: 0 failures`. The gcc
side uses `-O0` for even seeds and `-O2` for odd ones, so gcc keeps values
in callee-saved registers across calls into the compiler under test. The
gcc–gcc combination is a control. If it fails, the test itself is wrong
and the seed counts as `invalid`. A failure keeps `OUT/cases/seed-N/`,
with the three sources and `meta.json`.

```
abi: 2000 seeds, 0 failing (0 invalid), 8000 combinations run, 323495 check sites, in 18.3s
```

Floats, aggregates, unions, packed types and varargs (the rest of PLAN.md's
item 2) belong to their own language slices. `gen_abi.py` gains those
parameter kinds with them, and bumps `GENERATOR_VERSION`.

## Self-tests

Until `lean-cc` compiles C, the harnesses have to be shown able to fail.
The quick modes (`tests/difftest/quick.sh` and `tests/abi/quick.sh`, run
by `tests/run.sh`) check:
- the generators are seed-reproducible, and their output passes
  `check_slice1.py`;
- gcc against gcc agrees on every seed. For the differential harness the
  quick mode also checks gcc -O2, and clang -O1 when it is installed, so
  the programs are not sensitive to the optimisation level;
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
  finds one on every seed.
- reduction works end to end (*Reproducers*);
- a program with signed overflow is classified `invalid`, not as a pass
  (only when a sanitizer is available);
- the compiler under test passes the quick range: differential seeds
  0–59, ABI seeds 0–99. Before `lean-cc` compiles C, this is skipped as
  described under *The compiler under test*.

`DIFFTEST_QUICK_SEEDS` and `ABI_QUICK_SEEDS` (`A:B`) change the quick
ranges.

## Nightly

The `difftest` job of `.github/workflows/nightly.yml` runs these steps:
1. It probes `lean-cc`. If `lean-cc` does not compile C yet, it sets
   `CC_UNDER_TEST=gcc` and records a notice.
2. It runs the differential harness on:
   - seeds 0–9999 at size medium;
   - seeds 0–1999 at size large;
   - an open-ended range of 5000 seeds starting at
     1000000 + 5000 × the run number, so each night tests new programs.

   All three use `--reduce`.
3. It runs the ABI harness on seeds 0–1999.
4. It uploads `tests/out/nightly`: the summaries, and the cases with
   their reproducers.

## Exit criteria for milestone 3

These are the proposed numbers for milestone 3, with `CC_UNDER_TEST` =
`lean-cc` and the default feature set. Each run counts every failure
class.
- **Differential:**
  - seeds 0–9999 (medium) and 0–1999 (large), with 0 disagreements, 0
    compile or link failures and 0 invalid programs;
  - the open-ended nightly range clean on 7 consecutive nights.

  Once the frontend interpreter is connected, report the
  `interp-inconclusive` count as well.
- **ABI:** seeds 0–1999, all four combinations, 0 failures.

The quick ranges in `tests/run.sh` are part of CI from the first day that
`lean-cc` compiles C.

## Third-party generators

Csmith and YARPGen (PLAN.md, *Testing* item 1) cannot be restricted to the
first slice:
- Csmith's programs use the fixed-width integer types and casts among
  them, its loops are `for` loops, and its runtime header prints through
  `printf`;
- YARPGen generates many integer types and arrays.

So milestone 3 uses `gen_slice1.py`. Csmith and YARPGen are added with
the all-integer-types slice, the first slice whose programs they can
produce. Each gets a `kind: tool` record in `tests/MANIFEST`, with:
- its pinned revision and checksums;
- licence evidence;
- a statement that only its output is used and nothing is redistributed;
- a pinned build in the nightly job.

They plug into `difftest.py` as further generators, through the same
`classify` path.
