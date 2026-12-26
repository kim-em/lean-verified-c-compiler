# Optimisations

PLAN.md (*The compiler*, *Optimisations*) asks for every optimisation to
be recorded here, with its expected benefit before it is implemented and
its measured benefit afterwards. The design, with each optimisation's
place in the pipeline and its proof approach, is
`docs/design/OPT.md`. The numbering (M for the middle-end track, B for
the back end) is that design's, section 3; S marks optional rules that
shipped before it.

## How benefits are measured

* **Micro suite** (`bench/micro/`, from PR 1). These are six programs
  inside the current intake. Per program it reports user-space
  instructions and cycles (`perf stat`), the median wall time of five
  runs after a warm-up (by default; `--reps N` sets the count), and
  `.text` bytes, for `lean-cc -O0` and `lean-cc -O1` (by default;
  `--levels` chooses the lean-cc levels) against
  `gcc -O0` and `gcc -O1`. Each resulting executable must exit
  successfully and reproduce the `gcc -O0` executable's output before its
  measurements count. Instruction counts
  are the primary figure on the shared development host, because they
  barely depend on its load. Wall times there are indicative only.
  `bench/micro/measure.sh --base-cc BASE --levels L` gives, for an
  enablement whose declared deciding metric is the instruction count,
  its deciding comparison at the level `L` it is enabled at:
  the geometric mean of candidate against base instructions, `fewer`
  below 0.999, `more` above 1.001, else `tie` (no positive result;
  decided exactly on the integer counts, so a mean at a cutoff is a tie);
  every run of every build is checked, and a build that fails, times
  out or has no counters makes the report incomplete (exit 1). An
  enablement is decided only over all six programs (by default, with
  no programs named, or all six named) in a complete report (exit 0):
  only there does the script give a verdict. Over a subset, in a
  complete report, it prints the mean with `no verdict`; in an
  incomplete report (a subset or not) the verdict is `inconclusive`.
  The verdict line names its scope. The level is the one requested:
  `BASE` and the candidate must compile at the level they are given (a
  wrapper adding or overriding an `-O` option compares other levels),
  which the script does not check.
* **Test corpus** (`scripts/codegen-baseline.sh`, on the corpus pinned at
  `8460710b`, the base and PR builds of `lean-cc` run from one directory): `.text` bytes,
  `compileUnit` time and the whole invocation's wall time (`wall_ns`) (docs/BENCHMARKS.md, *Code size and compile time on
  the test corpus*). The script takes the level as `--level` (default
  `O0`, the driver's default, from PR 1a); every code-changing row here is measured at `-O1` (initially; diverging levels, `docs/design/OPT.md` section 3.3),
  except PR 1's row for turning `Rules.opt` off at `-O0`, measured at `-O0`,
  and S1's historical row, measured at `-O0` before the compiler acted on
  the level.
* **Compile-time caps** (docs/design/OPT.md section 5: all passes at
  most 20 %, each pass at most 5 % net, of the whole `-O0` invocation's
  time; calculated as below by `scripts/compile_caps.py`, since PR
  1b-ii-b, OPT.md section 3.3). The figures come from `codegen-baseline.sh` runs of the base
  and PR builds at the levels concerned, and of the PR build at
  `--level O0` (`P_0`, the invocation with no optional pass or selection
  rule; the baseline stages still run). A *pipeline* is
  everything a level decides in a build: its `Cfg` and `Mx` passes, its
  selection rules (`X64.rulesFor`) and any level-dependent backend mode.
  Levels may share one measurement only where their pipelines agree, in
  every build the figure uses. For the PR's pass, at each level `L`
  whose pipeline it joins, the per-pass figure is
  `(P_L − B_L) / P_0` (`B_L`, `P_L`: the base and PR builds at `L`;
  two levels share a `B_L` and `P_L` only if both builds' pipelines
  agree at them), and the per-pass cap must hold at every such level.
  The all-passes figure is `(P_L − P_0) / P_0` for each distinct
  pipeline of the PR build other than `-O0`'s (one run at a level of
  each), and the all-passes cap must hold for every one of them. Each
  of `P_L`, `B_L` and `P_0` is the sum of a run's `wall_ns` over a set's
  paired inputs, the files `ok` in all the runs the figure uses; the
  figure is then taken from the sums. A cap is checked on each of the two timing sets
  separately, the corpus's `tests/` files and the generated programs,
  never on the script's combined `TOTAL`. A set's figure decides only
  if every run it uses exited 0, its paired inputs are not empty, every
  file `ok` in one of those runs is `ok` in all of them, and the
  denominator is positive; otherwise that set is *inconclusive* (its
  figure, if any, is still reported). A cap then has three outcomes:
  it *fails* if a set's conclusive figure exceeds it (whatever the
  other set gives); it *holds* if both sets are conclusive and neither
  figure exceeds it; otherwise it is *inconclusive*.
  `compileUnit` is reported beside `wall_ns` by the same rule, and does
  not decide.
  The calculator takes the tables and their runs' exit statuses:
  `--p0 FILE STATUS` exactly once, with `--p0-levels LEVELS` for the
  other levels whose PR pipeline is `-O0`'s; `--pr LEVELS FILE STATUS`
  once for each distinct pipeline of the PR build other than `-O0`'s,
  the all-passes cap checked once for each, every level from `O1` to `Og`
  in exactly one `--pr` or in `--p0-levels`; and
  `--base LEVELS FILE STATUS` for the levels the pass joins, `O0`
  included (a baseline change), the per-pass cap checked at each of them
  against the PR run standing for its level (`P_0` at `O0` and at
  `--p0-levels`). `LEVELS` is one level or a
  comma-separated list of levels one run stands for: which levels share
  a pipeline is the caller's to say. It checks that each table's `TOTAL`
  row names one of its levels and agrees with its rows, and that no
table with a `failed` row is given exit status 0, and exits 0 if
  every cap holds, 1 if one fails, 3 if none fails and one is
  inconclusive, and 2 on an input error.
* **`Mx` passes**: the contract of an `Mx` pass (OPT.md section 2.5,
  `Opt.MxBSim` on `Mx.lts` at the same layout and initial flat memory) is
  deferred to the first `Mx` pass's PR; PR 1b-ii-b provides
  `Opt.MxBSim` itself, generic over transition systems.
* **Protocol workloads** (docs/BENCHMARKS.md), on the pinned instance
  under the protocol, as each workload enters the intake. None does yet.

Every measured row names its commit, host and whether it is
protocol-grade; an estimate is an exploratory run or a reasoned guess.
Nothing below is protocol-grade yet.

## The base line

Re-measured by PR 1a on `8a10ad341`, the merge base of its measured revision `dce4b4aa9` (after #292's
optional selection rules, which then ran at every level), with
`bench/micro/measure.sh` as of `dce4b4aa9`, which profiled each
executable directly (the script now profiles it under `waitstatus`,
adding about 130 instructions to each count), (`base-O1` against
`gcc-O1`, GCC 11.5.0), on the
shared development host (AMD EPYC 9R14, 192 CPUs, load average 66–79,
unpinned), so **not protocol-grade**; wall times are indicative only
(per program, the median of five runs; the mean row, the geometric mean
of the per-program ratios). These are `bench/micro/`'s programs, written
for PR 1a: the programs of the earlier measurement below were not kept,
so the two tables are not of the same sources.

| Program | `gcc -O0` time / `gcc -O1` | `lean-cc -O1` time / `gcc -O1` | `lean-cc -O1` instructions / `gcc -O1` |
|---|---|---|---|
| `fib` | 1.19× | 4.05× | 5.56× |
| `sieve` | 1.67× | 5.32× | 12.86× |
| `matmul` | 2.31× | 9.34× | 17.96× |
| `collatz` | 1.26× | 6.61× | 12.71× |
| `interp` | 1.90× | 9.47× | 13.41× |
| `isort` | 3.37× | 15.97× | 13.77× |
| geometric mean | 1.83× | **7.65×** | **12.02×** |

The earlier measurement, at commit `892236cc0` (after milestone 7's PR
7c, before #292), of six programs of the same names and kinds (not
kept), `lean-cc -O1` against `gcc -O1` (GCC 11.5.0), on the same host
(load average 45–95, unpinned), also **not protocol-grade**:

| Program | `gcc -O0` time / `gcc -O1` | `lean-cc -O1` time / `gcc -O1` | `lean-cc -O1` instructions, with direct branches substituted / `gcc -O1` |
|---|---|---|---|
| `fib` | 1.12× | 3.63× | 5.1× |
| `sieve` | 1.47× | 5.72× | 14.9× |
| `matmul` | 2.26× | 10.82× | 20.4× |
| `collatz` | 1.46× | 8.55× | 11.3× |
| `interp` | 1.36× | 12.05× | 12.5× |
| `isort` | 3.48× | 18.79× | 15.1× |
| geometric mean | 1.72× | **8.70×** | |

Compile time on five generated programs (seeds 1–5 of `gen_slice.py`,
`+loops,+switch,+goto`, same host, also not protocol-grade): 1.7 s
start-up (a `lean-cc --version` proxy), then frontend, `compileUnit` and assembler at 2.0–2.7× `gcc -O1
-c`.

## The record

Every enabled optimisation owes PLAN.md's concurrent refinement
(milestone 10); the last column names only obligations beyond it.

| # | Optimisation | Where | PR | Status | Expected benefit (before) | Measured benefit (after) | Milestone-10 obligation beyond concurrent refinement |
|---|---|---|---|---|---|---|---|
| S1 | The first optional selection rules (SSA.md 10, PR 6c, #292): `ptrAddImm`, `ptrAddLea`, `binSwap`, `cmpSwap` | optional rules | #292 | shipped (at every level other than `-O0`, `X64.rulesFor`; off at `-O0` since PR 1a, F3, which records that delta) | fewer instructions for constant pointer offsets, address arithmetic by `lea` and commuted operands (SSA.md 6.3, *As implemented*) | aggregate of all four, at the driver's default `-O0`, when they ran at every level: test-corpus `.text` −4.00 % (`lean-cc` at `add90634` against `786efb64`, shared host, not protocol-grade); `compileUnit` 6.04 s → 6.28 s (+3.9 %, not separable from the host's noise) (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*) | none |
| F3 | `-O0` runs no optional rule: `Rules.opt` off at `-O0` (`X64.rulesFor`; docs/design/OPT.md, F3) | optional rules | 1a | shipped | none wanted: `-O0` is the baseline selection (OPT.md, F3); a cost of S1's benefit at `-O0` only | `lean-cc` at `dce4b4aa9` (executable SHA-256 `3e72ce2afb33218d…`) against `8a10ad341`, the merge base of `dce4b4aa9`, shared host (load average 44–80), not protocol-grade. Micro suite at `-O0` (`bench/micro/measure.sh --base-cc` as of `dce4b4aa9`, profiling each executable directly; the current script adds about 130 instructions to each count, under `waitstatus`): instructions +4.70 % (geometric mean, `more`; `fib` +59 and `collatz` +44 instructions, `sieve` +6.9 %, `matmul` +6.2 %, `interp` +5.8 %, `isort` +9.7 %), wall time +4.4 % (the geometric mean of the per-program median ratios; indicative), `.text` +38 to +470 bytes per program. At `-O1` a tie (geometric mean 1.0000, within the script's 0.1 % tolerance; per program at most 97 instructions apart, run-to-run noise), every program's `.text` equal to the base's, and its assembly byte-identical before the unit note (`-S`; the differences are the note's format word and level). Test corpus at `-O0`: `.text` +4.17 %, exactly S1's saving returned; the whole invocations' `wall_ns` +3.2 % on `tests/` and +1.5 % on the generated programs (base-to-PR deltas over the base's time, not *Compile-time caps*' figures: the row turns an optimisation off, which no cap governs; `compileUnit` −4.6 % and −1.8 %), within the host's noise; peak RSS, over every file compiled by both, at most 103.0 → 101.3 MB on `tests/` and 105.3 → 105.3 MB on the generated programs (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*) | none |
| M1 | The pass framework, and constant folding of constant subexpressions | `Cfg` pass | 1c (#863) | shipped (at every level other than `-O0`; the schedule's first pass until M3-c-3b put slot promotion before it, OPT.md section 3.3, *M1*) | about 1 % of instructions; 6 % of `collatz`'s instructions. Estimate: dropping the sign extension of a just-loaded constant (`movq $c; cltq`). Its value is the framework | `lean-cc` at `0dcdfdb3d` (later commits of the PR change documentation, docstrings and tests only) against `ed9d15a88`, its merge base, at `-O1`. Micro suite (`bench/micro/measure.sh --base-cc --levels O1`): instructions:u measured on the shared dev host (not protocol 3), AMD EPYC 9R14, base ed9d15a88 vs PR at -O1 (load average about 100, unpinned): instructions −2.08 % (geometric mean 0.9792, `fewer`, over all six programs; `fib` −3.36 %, `sieve` −2.50 %, `matmul` −0.05 %, `collatz` −6.24 %, `interp` −0.19 %, `isort` −0.00 %), wall time −5.1 % (indicative), `.text` 10 to 54 bytes smaller per program. Test corpus at `-O1` on the pinned machine (`vcc-bench-ec2`, protocol 3's idle rule): `.text` −3.76 %; compile-time caps hold (`scripts/compile_caps.py` exit 0: per pass +0.56 % on `tests/` and −0.04 % on the generated programs, all passes −0.13 % and −0.25 %) (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*) | none (no memory access is touched) |
| B1 | 32-bit values set by a 64-bit copy (`set64`: copies, same-width and narrowing conversions, and computed values, at 32-bit integer types) | optional rule | 2a (#895) | shipped (at every level other than `-O0`; OPT.md section 3.3, *B1*) | 12 % less time. Estimate: with direct branches, in a separate run, dropping the 32-bit `movq; movl %eax, %eax; movq` pattern (identity conversions and same-width copies whose operand and result share a register) took the geometric mean from 6.17× to 5.40× (8–25 % fewer instructions) | `lean-cc` at `732a57969` (later commits of the PR change documentation, docstrings and tests only) against `3d5e9b36b`, its merge base, at `-O1`. Micro suite (`bench/micro/measure.sh --base-cc --levels O1`): instructions:u measured on the shared dev host (not protocol 3), AMD EPYC 9R14, base 3d5e9b36b vs PR at -O1 (load average about 128, unpinned): instructions −9.19 % (geometric mean 0.9081, `fewer`, over all six programs; `fib` −5.22 %, `sieve` −6.52 %, `matmul` −18.56 %, `collatz` −7.53 %, `interp` −4.36 %, `isort` −12.10 %), wall time −6.1 % (indicative), `.text` 64 to 280 bytes smaller per program. Test corpus at `-O1` on the pinned machine (`vcc-bench-ec2`, protocol 3's idle rule): `.text` −9.25 %; compile-time caps hold (`scripts/compile_caps.py` exit 0: per pass −0.64 % on `tests/` and −2.80 % on the generated programs, all passes −1.02 % and −4.40 %) (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*) | none |
| B2 | Direct branches (`jmp`/`jcc` with forced 32-bit displacements) | emission, object model (`TRUSTED`), asm library | 4 | planned | 28 % less time. Estimate: rewriting the emitted `lea; jmp *%r11` and `cmov`-selected jumps took the geometric mean from 8.79× to 6.31× (one-off measurement; revision unrecorded, raw results not kept). The estimate used bare label branches, which GNU `as` may relax; with B2's forced near forms, the transfer itself shrinks from 21 to 11 bytes for a conditional branch and from 10 to 5 for a jump (the operand loads, `cmp` and edge moves are outside these figures). Dropping jumps to the next block: no measurable change (6.36×), so not planned | — | none |
| B3 | Compare-and-branch: a comparison substituted into its branch and its flags feeding the branch directly, a `jcc` where B2 selects the direct form | `Cfg` pass (the substitution, its own link) and a selection case (terminator lowering) | 2b (2b-i: the selection case, at every level but `-O0`; 2b-ii: the pass) | shipped, at every level other than `-O0` (OPT.md section 3.3, *B3*): the selection case in 2b-i (#1546), the pass (`Opt.cmpbr`, after constant folding) in 2b-ii | 9 % less time, after B2 (before B2 it branches through the present `cmov` sequence). Estimate: with direct branches, removing `setcc`, the copies and the compare with zero, so that the existing `jcc` uses the comparison's flags, took the geometric mean from 6.31× to 5.75× (6–24 % fewer instructions) | 2b-ii, the pass: `lean-cc` at the PR head against `d9ef1d7fa` (2b-i's head, its base), at `-O1`, on the shared dev host (unpinned; not protocol 3). Micro suite (`bench/micro/measure.sh --base-cc --levels O1`): instructions −8.60 % (geometric mean 0.9140, `fewer`, over all six programs; `fib` −11.00 %, `sieve` −11.58 %, `matmul` −5.75 %, `collatz` −16.29 %, `interp` −0.61 %, `isort` −5.51 %), `.text` 63 to 147 bytes smaller per program; wall time 1.032 (indicative; `collatz` and `interp` take more cycles for fewer instructions, the branch still emitted through the `cmov` sequence before B2). Test corpus at `-O1` (`scripts/codegen-baseline.sh`, the same 498 files `ok` in each run): `.text` −2.09 % on `tests/` (128 files smaller, none larger) and −2.32 % on the generated programs (all 100 smaller); `wall_ns` +0.94 % and −0.22 % against the base, and −1.57 % and −4.32 % against `P_0` (the PR build at `-O0`). `scripts/compile_caps.py` exit 3, inconclusive only because each run exits 1 on the same 21 corpus files that need include paths the script does not pass (#1547); both caps hold on the figures. A branch-heavy function (`n` conditions `if (x == k) return k;`, one function): 4.7 s against the base's 5.5 s at `n` = 2000, 18.9 s against 24.1 s at 4000 (the pass counts reads in one walk; a first version that rescanned the function for each candidate took 27.3 s at 4000, +11 %). 2b-i, the selection case alone (before the pass, which brings the main benefit): `lean-cc` at the PR head against `9aa4ebf54`, its merge base, at `-O1`, on the shared dev host (load average about 60 to 70, unpinned; not protocol 3). Micro suite (`bench/micro/measure.sh --base-cc --levels O1`): a tie (instructions geometric mean 1.0000 over the six programs, none of which branches on a comparison before the pass; wall time 1.002, indicative). Test corpus at `-O1` (`scripts/codegen-baseline.sh`, the same 493 files `ok` in each run): `.text` −0.46 % on `tests/` (45 files smaller, none larger) and −0.08 % on the generated programs (75 smaller, none larger), from switch dispatch and the zero-fill loops; `wall_ns` −0.17 % and −0.77 % against the base, and +0.31 % and −3.73 % against `P_0` (the PR build at `-O0`). `scripts/compile_caps.py` exit 3, inconclusive only because each run exits 1 on the same 21 corpus files that need include paths the script does not pass (all three runs alike); both caps hold on the figures | none (pure temporaries only) |
| M2 | SSA of the non-floating temporaries and the SSA value lemma | proofs | 3 (#1024) | shipped (no code change: every level's output is unchanged; OPT.md section 2.3, *As implemented*) | none by itself; enables M3 and M5–M7 | none: the milestone changes no emitted code | none |
| M3 | Slot promotion of scalar locals whose address does not escape | `Cfg` pass | 5 | shipped, M3-c: loads of non-escaping scalar locals read a temporary, every write kept (at every level other than `-O0`; the schedule's first pass, `[promote, fold, cmpbr]`, OPT.md section 3.3, *M3*) | the largest middle-end item. Estimate, a proxy that also keeps dead and repeated accesses: `gcc -O1` with every local `volatile` takes 1.59× as long as `gcc -O1` on the same programs (worst `isort`, 3.26×) | M3-c-3b: `lean-cc` at `7080f22c7` against `f3f7616e9`, its base on main, at `-O1` (the PR's later commits change the selection's search, tests and documentation only; its `-O1` assembly is byte-identical to `7080f22c7`'s on all 514 corpus files). Benchmark suite on the pinned machine (`vcc-bench-ec2`, protocol 3's idle rule; both compilers built there; `bench/compare.py`): runtime geometric mean 0.901 over the targets' 7 workloads (`coremark` 0.923, `embench-md5sum` 0.834, `embench-tarfind` 0.854, `bg-nbody` 0.823, `bg-mandelbrot` 0.969, `bg-fasta` 0.914, `bg-binarytrees` 1.004); `.text` geometric mean 0.981 over the targets (`exe.load_memsz` 0.991); 6 workloads excluded by `compare.py` as missing or failed in the base's run. Micro suite (`bench/micro/measure.sh --base-cc --levels O1`, shared dev host, not protocol 3): instructions −13.60 % (geometric mean 0.8640, `fewer`; `fib` −0.00 %, `sieve` −19.17 %, `matmul` −28.22 %, `collatz` −4.93 %, `interp` −6.43 %, `isort` −19.42 %), wall time 0.801 (indicative), `.text` 47 to 536 bytes smaller per program. Test corpus at `-O1` (`scripts/codegen-baseline.sh`, shared dev host, the PR's final search, the same 514 files `ok` in each run): `.text` −1.37 % on `tests/` (129 files smaller, 29 larger) and −0.69 % on the generated programs (99 smaller, 1 larger); `scripts/compile_caps.py` exit 3, inconclusive only because each run exits 1 on the same 21 corpus files that need include paths the script does not pass (#1547); both caps hold on the figures: per pass +0.886 % (`tests/`) and +2.662 % (generated), all passes −1.236 % and −3.037 % (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*) | open: M3-c keeps every write (only loads read the temporary), so memory is the source's; M3-e, which drops writes, is enabled with threads only given a proof that the remaining writes cover every point another thread or its contracts can observe the block |
| M4a | Forward substitution of single-use temporaries | `Cfg` pass | 6 | planned | medium after M3: larger trees for the tiler | — | none (pure temporaries only) |
| M4b | Dead code elimination | `Cfg` pass | 6 | planned | small to medium after M3: fewer instructions | — | none (pure temporaries only) |
| M5 | Sparse conditional constant propagation, branch folding, unreachable blocks | `Cfg` pass | 7 | planned | small before M3; medium after M3 (M9 is a later interaction, remeasured in its PR) | — | none (it removes unreachable blocks and folds reachable branches to the arm that runs; its effects obligation is the refinement and `docs/design/OPT.md` section 6) |
| B4a | Multiplication by powers of two | optional rules | 8 | planned | small | — | none |
| B4b | 32-bit division and remainder by constants | optional rules | 8 | planned | large on division-heavy code (`collatz`, digit printing), none elsewhere | — | none |
| B4c | 64-bit division and remainder by constants | optional rules, and an `Mx` operation whose emission is proved in `Emit.correct` | 8 | planned | as B4b, for 64-bit code | — | none |
| B5 | Operands in place; redundant zero-extensions dropped | emission | 9 | planned | large: 42 % of the emitted instructions are register-to-register moves and 7 % are 32-bit zero-extensions | — | none |
| M6 | Global value numbering | `Cfg` pass | 10 | planned | medium: repeated pure arithmetic (pointer instructions are outside the first scope) | — | none until it covers loads |
| M7a | Loop-invariant code motion of pure expressions (no loads) | `Cfg` pass | 11 | planned | medium on loops, after M3 | — | none (pure expressions only; hoisting loads would be a separate optimisation with its own obligation) |
| M7b | Induction-variable simplification | `Cfg` pass | 11 | planned | medium on array loops | — | none (no access is moved) |
| B6a | Caller-saved registers for values not live across calls | allocator, emission (inside their existing links) | 12 | planned | medium: fewer saves | — | none |
| B6b | Rematerialisation | allocator (inside its existing link) | 12 | planned | small to medium: fewer spills | — | none |
| B6c | Live-range splitting | allocator (inside its existing link) | 12 | planned | small to medium: fewer spills | — | none |
| M8 | Dead store elimination of stores overwritten before anything can observe them | `Cfg` pass | 13 | planned | small, after M3 | — | open: enabled with threads only given a proof that no other thread or its contracts can observe the removed bytes |
| M9 | Inlining of functions known to bind locally, with a size model | `Cfg` pass | 14 | planned | low on the micro suite; medium on real code | — | re-proof of the inlined body under the C11-fragment model |
| B7 | Tail calls | selection, `Mx` call form, allocation, emission (inside their existing links) | 15 | planned | low | — | open: reusing the frame changes stack addresses a callee can publish to another thread; disabled in the concurrent pipeline until the relation is proved to survive that |
| B9a | Bit-field accesses by wider loads and stores: the bytes that hold a field read and written in the fewest 1-, 2-, 4- and 8-byte accesses, not one byte at a time (`Rules.bfLoadCode`, `bfStoreCode`; docs/design/BITFIELDS.md, BF-2) | selection (the fixed bit-field rules) | — | backlog (after BF-5 admits bit-fields) | small: up to 7 fewer loads and 7 fewer stores per access to a field covering 8 bytes, on bit-field-heavy code only; to be measured first | — | none (the same bytes are accessed) |
| B9b | A bit-field store reads only the covering bytes whose bits it partly overwrites (`C.bfKept`: none, one or two bytes; a single partly covered byte counted once), not every byte that holds the field, as BF-2 does | selection (the fixed bit-field store rule) | — | backlog (after BF-5 admits bit-fields) | small: one load fewer for each byte the field fills completely (no loads at all for a field that fills every byte it covers) | — | none (it reads a subset of the bytes the C store touches) |
