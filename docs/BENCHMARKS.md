# Benchmark measurement protocol

This document pins how performance, code size and compile time are
measured (PLAN.md, *Testing*, item 9). It is fixed at milestone 1, before
`lean-cc` can compile C, so that every later measurement uses the same
machine, compiler, flags, inputs and repetitions. Changing anything below
(a workload, a size, an argument, a statistic) is a protocol change. Record
it here, in the same PR as the change to `bench/`, and re-measure the
baseline.

The scripts are:

| Script | Does |
|---|---|
| `bench/fetch.sh` | fetches every third-party input listed in `tests/MANIFEST` into `.cache/bench/` (ignored by git), verifies every sha256, refuses on mismatch |
| `bench/run.sh --cc <cc> <flags...>` | builds, runs and checks every workload with one compiler and one set of flags; writes a JSON results file |
| `bench/compare.py BASE NEW` | per-workload ratios and geometric means between two results files; `--targets` evaluates the thresholds below |

Python is always run as `python3 -I` (isolated mode), so no file in the
current directory or in a fetched tree can be imported.

## The pinned machine

| | |
|---|---|
| Instance | AWS EC2 `m7a.48xlarge` (KVM guest) |
| CPU | AMD EPYC 9R14 (Zen 4, family 25 model 17 stepping 1, microcode 0xa10115b), 2 sockets x 96 cores, 1 thread per core, 192 CPUs |
| Caches | per core 32 KiB L1d, 32 KiB L1i, 1 MiB L2; 32 MiB L3 per 8-core CCX (24 instances) |
| NUMA | 2 nodes: CPUs 0-95 and 96-191 |
| Frequency | no cpufreq interface in the guest (frequency is controlled by the hypervisor); `/proc/cpuinfo` reports 3194 MHz |
| OS | Amazon Linux 2023 (`Amazon Linux 2023.12.20261204`) |
| Kernel | `6.12.116-143.222.amzn2023.x86_64` |
| C library | glibc 2.34 (`glibc-2.34-231.amzn2023.0.7`) |
| Binutils | GNU as/ld 2.41 (`binutils-2.41-50.amzn2023.0.5`) |
| ASLR | on (`randomize_va_space = 2`), left on |
| THP | `madvise` |

Every results file records the CPU model, kernel, OS, libc, the pinned CPU
and the load average at start and end, so a result from another machine is
recognisable.

## The baseline compiler and flags

- **GCC 11.5.0** (`gcc (GCC) 11.5.0 20240719 (Red Hat 11.5.0-5)`, package
  `gcc-11.5.0-5.amzn2023.0.5`), the system compiler of the pinned machine.
- **Runtime baseline: `gcc -O1`.** Every runtime ratio is against it.
- **Code size:** reported against both `gcc -O1` and `gcc -Os`.
- **Compile time:** against `gcc -O1` on `sqlite3.c`.
- No other flags: no `-march`, no `-fPIC` beyond GCC's own default (on this
  system GCC produces PIE executables by default), no LTO, no
  `-ffast-math`. The compiler under test gets the same flags. `lean-cc`'s
  `-O1` is compared with `gcc -O1`.
- Each workload is built by compiling every source file separately to an
  object with `<cc> <flags> <includes> <defines> -c -x c <src> -o <obj>`,
  then linking with `<cc> <flags> <objects> -o <exe> <libs>`. The compiler
  under test is also the link driver. Sources are passed by path; no
  upstream Makefile, configure script or build tool is run.

## Workloads

Third-party inputs are pinned in `tests/MANIFEST` (revision, files, sha256,
licence and its evidence). The sizes are chosen so that each workload runs
for roughly 0.3-1.5 s at `gcc -O1` on the pinned machine.

| Workload | Source (pinned in `tests/MANIFEST`) | Licence | Build | Run | Output check |
|---|---|---|---|---|---|
| `coremark` | CoreMark, eembc/coremark `1f483d5b` | Apache-2.0 | the 5 core files + `posix/core_portme.c`, `-DPERFORMANCE_RUN=1`, `-DFLAGS_STR="<flags>"`, `-lrt` | `0x0 0x0 0x66 20000 7 1 2000` (performance seeds, 20000 iterations, 2000-byte data) | per-algorithm CRCs validated by CoreMark itself (no `ERROR!` CRC line, no "Cannot validate"), `CoreMark Size : 666`, `crcfinal` equals the recorded value; plus an untimed validation build (`-DVALIDATION_RUN=1`, seeds `0x3415 0x3415 0x66`) |
| `embench-md5sum` | Embench-IoT `09c2ed8c`, `src/md5sum/md5.c` | MIT | + `bench/embench/harness.c` (ours), `-DGLOBAL_SCALE_FACTOR=3000` | (none) | the workload's own `verify_benchmark` |
| `embench-tarfind` | Embench-IoT `09c2ed8c`, `src/tarfind/tarfind.c` | MIT | as above, scale 3000 | (none) | `verify_benchmark` |
| `embench-depthconv` | Embench-IoT `09c2ed8c`, `src/depthconv/depthconv.c` | Apache-2.0 | as above, scale 500 | (none) | `verify_benchmark` |
| `bg-nbody` | Benchmarks Game `40296663`, `nbody/nbody.gcc` | BSD-3-Clause | `-lm` | `7000000` | sha256 of stdout; and stdout at `1000` equals upstream `nbody-output.txt` |
| `bg-fannkuchredux` | `fannkuchredux/fannkuchredux.gcc` | BSD-3-Clause | | `10` | sha256; at `7` equals upstream output |
| `bg-spectralnorm` | `spectralnorm/spectralnorm.gcc-8.gcc` | BSD-3-Clause | `-lm` | `1800` | sha256; at `100` equals upstream output |
| `bg-mandelbrot` | `mandelbrot/mandelbrot.gcc-8.gcc` | BSD-3-Clause | | `2800` | sha256 of the PBM; at `200` equals upstream output |
| `bg-fasta` | `fasta/fasta.gcc` | BSD-3-Clause | | `2500000` | sha256; at `1000` equals upstream output |
| `bg-binarytrees` | `binarytrees/binarytrees.gcc` | BSD-3-Clause | `-lm` | `16` | sha256; at `10` equals upstream output |
| `sqlite-speedtest1` | SQLite 3.55.0 amalgamation + `test/speedtest1.c` from `sqlite-src-3550000` | blessing (public domain) | `sqlite3.c` and `speedtest1.c`, `-DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION`, `-lm` | `--verify --memdb --size 25` (default test set `mix1`, in-memory database) | `Verification Hash:` line equals the recorded value |
| `lua-tables` | Lua 5.4.9 interpreter (`src/*.c` except `luac.c`) running `bench/lua/tables.lua` (ours) | Lua: MIT; script: Apache-2.0 (ours) | `-DLUA_COMPAT_5_3 -DLUA_USE_LINUX`, `-Wl,-E -ldl -lm` (upstream's `linux` target) | `bench/lua/tables.lua 4` | sha256 of stdout |
| `lua-objects` | same interpreter, `bench/lua/objects.lua` (ours) | Lua: MIT; script: Apache-2.0 (ours) | same | `bench/lua/objects.lua 2` | sha256 of stdout (the script also asserts its VM result against a direct computation) |

Notes on the selection:

- **Benchmarks Game:** the scalar, single-threaded C programs: no
  pthreads, OpenMP, `fork`, SIMD intrinsics, vector extensions or
  `__builtin` calls (checked by grep over every `.gcc` program in the
  upstream zip). `spectralnorm.gcc-8` uses VLAs, so `lean-cc` can run it
  only after the VLA slice. The upstream sizes are larger; ours are
  scaled down to keep a full run short.
- **Embench-IoT:** at the pinned revision only three workloads have a
  permissive licence (md5sum, tarfind: MIT; depthconv: Apache-2.0).
  Every other workload, and every Embench support file, is
  GPL-3.0-or-later. The PLAN does not forbid GPL test inputs (they are
  fetched, not redistributed), but none is needed, so none is used. The
  three workloads are linked with this repository's own harness
  (`bench/embench/support.h`, `bench/embench/harness.c`), written from the
  workloads' call interface. Embench's own scoring (relative to its
  reference platform) is not used; the workloads are timed like the others.
  `embench-1.0` was rejected because every workload in it is GPL.
- **SQLite:** the configuration is named by its arguments,
  `--verify --memdb --size 25`; `--verify` makes speedtest1 hash every
  result, which is the correctness check.
- **Lua:** the scripts are this repository's own (Apache-2.0). Their output does
  not depend on `pairs` order or addresses.

### Expected values

`bench/expected.tsv` holds the value each timed run's output must
reproduce: a sha256 of stdout, or the string a check regex extracts. The
values were recorded with `gcc -O0` (`run.sh --update-expected`), and the
`gcc -O1` run reproduces each of them. Independently of GCC, the Benchmarks
Game programs are also checked at small sizes against upstream's reference
outputs, CoreMark validates its own CRCs for known seeds, Embench workloads
check their own results, and speedtest1 and the Lua scripts are checked for
internal consistency (`--verify`; an assertion). A wrong output fails the
workload, and a failed workload cannot drop out of a comparison silently
(see *Ratios*).

## Running

1. `bench/fetch.sh` (needs the network once; afterwards
   `bench/fetch.sh --verify-only` checks the cache without the network).
2. `bench/run.sh --cc gcc -O1 --out <file>` for the baseline, and
   `bench/run.sh --cc <compiler> -O1 --out <file>` for the compiler under
   test. Options: `--reps N` (default 5), `--warmup N` (default 1),
   `--cpu N` (default 8; `-1` disables pinning), `--workloads a,b`,
   `--size-only`, `--compile-reps N` (default 3; 0 skips),
   `--update-expected`, `--list`.
3. `python3 -I bench/compare.py <gcc-O1.json> <new.json> --targets`.

### Repetitions and statistics

- **Pinning.** The runner sets its own CPU affinity to one CPU (default
  CPU 8, on NUMA node 0) before building or running anything, so every
  compile and every run is pinned there; this is what `taskset -c 8` does.
  Memory is then allocated on node 0 by first touch.
- **Repetitions.** Per workload: 1 untimed warm-up run, then **5 timed
  runs**. Every run, warm-up included, is output-checked.
- **Metric.** Wall-clock time of the whole process, from spawn to reap
  (`time.perf_counter_ns` around `fork`/`exec`/`wait4`). Standard output
  goes to a file on tmpfs (`/dev/shm`), so I/O is a memory copy. User plus
  system CPU time (from `wait4`) and peak RSS are recorded too.
- **Statistic.** The **median** of the 5 timed runs.
- **Variance.** Each workload reports min, max, mean, sample standard
  deviation, all samples, and the relative spread `(max - min) / median`.
  `compare.py` marks a workload *noisy* when the spread in either file
  exceeds 5%. A protocol-grade result has no noisy workloads; rerun noisy
  ones.
- **Quiet host.** A protocol-grade measurement needs a machine with no
  other load. `run.sh` records the load average at start and end and warns
  (as does `compare.py`) if either exceeds 1. The sample results committed
  under `bench/results/` were taken on a shared, loaded host, and are not
  protocol-grade.

### Ratios and the geometric mean

For each workload, `ratio = median(new) / median(base)`; above 1 means the
compiler under test is slower. The suite summary is the geometric mean
`exp(mean(ln ratio))` over the workloads whose output was checked in both
files. Every workload counts once: the suite is not weighted by suite or
by runtime. A workload that failed to build, run or check in either file
is listed as excluded, and with `--targets` any exclusion is a failure.

## Targets

From PLAN.md, *Testing* item 9. The base is `gcc -O1`.

- **Runtime:** geometric mean of the ratios **at most 1.15**, and **no
  single workload above 2.0**. Per-workload ratios are always reported.
- **Code size (soft target):** geometric mean of the per-build ratios of
  *total loadable size* **at most 1.25** against `gcc -O1`. Also reported,
  without a target: `.text`, read-only tables, and all of these against
  `gcc -Os`.
- **Compile time:** at most **3.0x** `gcc -O1` on `sqlite3.c`.

`compare.py --targets` exits non-zero when a hard target (runtime, compile
time, no exclusions) fails; the code-size target is reported only.

### The parity reference

PLAN.md says the thresholds were calibrated in December 2026 against a
parity reference that measured 1.14x `gcc -O1` (worst 1.90x, range
0.90-1.90x) on a different 29-workload suite, and asks for the ratio to be
rechecked on this suite. That reference is another verified C compiler.
The PLAN's provenance rules forbid running another verified C compiler or
inspecting its output, so **we cannot re-measure the reference on this
suite.** The thresholds stand as given: 1.15x geometric mean, 2.0x worst
workload. A human may supply a re-measurement made outside this project;
if one is recorded here, the thresholds may be revised.

## Code-size metrics

For every build, `run.sh` parses the ELF files directly (64-bit
little-endian ELF section and program headers):

- **Total loadable size** (`size.exe.load_memsz`): the sum of `MemSiz` of
  the `PT_LOAD` program headers of the linked executable, i.e. the `LOAD`
  rows of `readelf -lW`. `load_filesz` sums `FileSiz` likewise. This is the
  target metric. It includes the C runtime start files and dynamic-linking
  tables, which are the same for every compiler, so ratios on small
  programs are diluted; the object metrics below are not.
- **`.text`** (`size.exe.text`, `size.obj.text`): the sum of the sizes of
  allocated, executable sections (`SHF_ALLOC` and `SHF_EXECINSTR`; in
  `readelf -SW`, flags `AX`), in the executable and summed over the
  workload's own objects.
- **Read-only tables** (`size.*.rodata`): allocated, non-writable,
  non-executable `PROGBITS` sections named `.rodata` or `.rodata.*`:
  constant pools, string literals, jump tables. `.eh_frame` and
  `.eh_frame_hdr` are counted separately (`eh_frame`), and so are writable
  data (`data`) and `.bss` (`bss`).

Code size has one entry per distinct build: `lua-tables` and
`lua-objects` share one interpreter binary and count once.

## Compile time

`run.sh` compiles `sqlite3.c` (SQLite 3.55.0 amalgamation, with the same
defines as the speedtest1 build) to an object with the compiler under test
and its flags, **3 times**, and reports the median wall-clock time and the
peak RSS of the compiler process tree (from `wait4`, which includes
reaped subprocesses such as `cc1` and `as`). The stage timed is
"C source to object file", which is equivalent for `gcc -c` and
`lean-cc -c`. Per-pass time inside `lean-cc` is reported by `lean-cc`
itself once it exists (TODO; see below); the results file has a
placeholder field.

## CoreMark and its run rules

CoreMark is built unmodified, from the pinned sources, exactly as its
`posix` port's Makefile would build it (same files, same defines, same
arguments), but by passing paths to the compiler. The benchmark run uses a
fixed 20000 iterations (about 1.4 s at `gcc -O1`), which is shorter than
the 10 s minimum in CoreMark's run rules, so CoreMark itself prints
"Must execute for at least 10 secs". That is expected, and the timing is
still a valid comparison between compilers. Correctness is checked from
CoreMark's own CRC validation.

**A CoreMark score must not be published from these runs.** Published
CoreMark scores must come from an unmodified copy run under its run and
reporting rules (README.md "Run Rules" at the pinned revision): at least
10 s, both the performance and the validation run succeeding, reported in
the prescribed format. That mode is not implemented (TODO below); this
protocol reports only runtime ratios.

## Nightly runs: pending

PLAN.md requires benchmarks to run nightly on the pinned machine, not on
shared CI runners. That needs a GitHub Actions self-hosted runner on this
machine (or an equivalent quiet machine of the same type, recorded here),
with exclusive use while it runs. **This is not set up.** Registering a
self-hosted runner gives the repository's workflows code execution on the
machine, so it is a decision for the human (which machine, which account,
which workflows may use it, and isolation). Until then the nightly
workflow cannot run benchmarks; they are run by hand.

## Sample results

`bench/results/` holds results files from this machine (our own
measurements, not third-party material):

- `gcc-O1.json`: the baseline, full run.
- `gcc-O0.json`: `gcc -O0`, full run.
- `gcc-Os-size.json`: `gcc -Os`, sizes only (`--size-only`).
- `gcc-O0-vs-O1.txt`, `gcc-Os-vs-O1-size.txt`: `compare.py` output.

They were taken on a shared host under heavy load from other jobs (load
average 80-170 on 192 CPUs), so they show that the harness works but are
**not protocol-grade**; several workloads are marked noisy, and the
`sqlite3.c` compile took about 17-21 s at `-O1` against about 10.5 s on a
lighter load.

Sanity check, `gcc -O0` against `gcc -O1`: every output check passes under
both; the runtime geometric mean is **1.58x** (13 workloads, worst
`embench-depthconv` 2.94x); total loadable size 1.16x, object `.text`
1.53x; and `-O0` compiles `sqlite3.c` in 0.32x the time. Two workloads are
not slower at `-O0`: `embench-tarfind` (0.63x) and `bg-binarytrees`
(0.98x); this is GCC's behaviour on these programs, reproduced across runs.
`gcc -Os` against `gcc -O1`: total loadable size 0.93x, object `.text`
0.76x.

## TODO

- **Self-hosted nightly runner** on the pinned machine (human decision,
  above), and a nightly workflow that runs `fetch.sh`, the `gcc -O1`
  baseline and `lean-cc`, and `compare.py --targets`.
- **Quiet-host baseline.** Re-run the `gcc -O1` baseline on an otherwise
  idle machine, and replace the sample results.
- **CoreMark under its run rules** (`ITERATIONS` giving at least 10 s,
  performance and validation runs, reporting format), as a separate mode,
  if a publishable score is ever wanted.
- **Per-pass compile time and peak memory inside `lean-cc`**, once the
  driver exists (milestone 1, *per-pass compile-time tracking*).
- **CPU isolation.** Pinning uses affinity only; no `isolcpus`, IRQ
  steering or hypervisor-level isolation is configured.
- **More workloads**, if profiling needs them: further permissively
  licensed Embench-IoT workloads as upstream adds them, and more
  Benchmarks Game programs once `lean-cc` handles their features.
