# Benchmark measurement protocol

This document pins how performance, code size and compile time are
measured (PLAN.md, *Testing*, item 9). It is fixed at milestone 1, before
`lean-cc` can compile C, so that every later measurement uses the same
machine, compiler, flags, inputs and repetitions. Changing anything below
(a workload, a size, an argument, a statistic) is a protocol change. Record
it here, in the same PR as the change to `bench/`, and re-measure the
baseline.

Protocol changes:

- **Version 3** (2026-12-14, ledger decisions 14 and 15): the pinned
  machine is a dedicated instance (kernel, OS build and glibc release as
  in the table below), and the idle rule allows an end load of up to 2 for
  the benchmark's own process. The sample results were re-measured.
- **Version 4** (2026-12-18): two workloads, `fib` and `hanoi`, the
  tracker's classics of those names (`scripts/tracker/classics`), which
  `lean-cc` compiles today, so that its runtime and code size can be
  measured under this protocol before it compiles the suite. They are
  measured and reported like every workload, but are outside the suite
  the PLAN's targets are over (see *Targets*). Their sources are
  repository inputs (`protocol.inputs`). The sample results were
  re-measured.
- **Version 5** (2026-12-19, ledger decision 105, option c): the
  baseline GCC is GCC 14 (`gcc14-gcc`, 14.2.1), not the machine's system
  GCC 11.5, and Clang 20 (`clang-20`, 20.1.8) is installed on the pinned
  machine and pinned for the clang baselines (see *The baseline
  compilers and flags*). Installing the `clang20` package added 13
  packages (Clang 20 and LLVM 20's libraries, compiler-rt, libomp, and
  GCC 14: `gcc14`, `gcc14-c++`, `cpp14`, `gcc14-libstdc++-devel`,
  `libatomic`) and changed no installed package: the kernel, the OS
  release, glibc, binutils and the system `gcc` are as before, so the
  machine's other pins stand. Every sample result was re-measured, and
  clang's were measured for the first time.
- **2026-12-21, no version change** (the benchmark-coverage rulings: the
  measurement rules are unchanged): nineteen library workloads (suite
  `Libraries`, see *Libraries*), outside the targets' suite like the
  classics; five more classics as workloads, unsized (`collatz`,
  `isqrt`, `gcdkr`, `listsort`, `bytes`; *Classics*); `bench/run-all.sh`,
  which measures the whole committed set on the shared development host
  (*Re-running the results set*; ledger 198: a one-off run there, no
  recurring one), each file recording that host (`host.note`); and the
  matched-set test of the committed results (`tests/bench-smoke.sh`)
  checks one machine among the files, the host note, and every workload
  of the table, rather than the pinned machine's identity and its quiet
  host. The tracker compares a workload's
  files on the repository inputs that workload reads (its own sources,
  arguments and headers): both files must fingerprint each of them, and
  the fingerprints must agree; the fingerprints of other repository
  inputs are not compared, and a file whose flags add an include or
  library search path (`-I`, `-L`, `-l`, ...) is not compared at all,
  as the files those select are not recorded. What a workload reads is taken from the current
  `bench/run.py` table and its `REPO_INPUTS` (a Lua script's siblings
  included, which it may load); a repository file that neither names is
  not fingerprinted at all, and `run.sh` refuses to run when a header
  (`.h`) or a subdirectory that is not one of `REPO_INPUTS` sits beside a
  repository source, where a quoted `#include` searches first. It marks a runtime ratio that is not
  protocol-grade (a host that was not quiet, or a noisy runtime of any
  workload in the file).
- **2026-12-22, no version change** (#1266; the measurement rules are
  unchanged): 24 more classics as workloads, each a **bench-sized** build
  of the tracker's source (`CLASSIC_SIZED` in `bench/run.py`; see
  *Classics*). 23 of the sources gained a size or repeat parameter
  whose default, or absence, leaves the program the tracker builds and
  proves unchanged (`wc` is sized by its input instead); `bench/run.py` gives a workload's run a repository file,
  repeated, as its standard input (`stdin`, recorded in the results), for
  `wc`.

The scripts are:

| Script | Does |
|---|---|
| `bench/fetch.sh` | fetches every benchmark input (the records of `kind: bench`) listed in `tests/MANIFEST` into `.cache/bench/` (ignored by git); records of `kind: tool` (Cerberus's licence files, verified by the nightly `cerberus` job) only when named, as in `bench/fetch.sh cerberus`; `--kind=bench` (or `tool`) refuses a named record of the other kind ("kind mismatch"), and `--kind=tool` with no records named is refused; it verifies every sha256 and refuses on mismatch, and, in both modes, before it fetches anything or makes the cache, refuses any selected record with a `fetch:` line whose checksum is not 64 lowercase hex digits, whose dest is not a relative path with no empty, `.` or `..` component and no trailing `/`, or is `unpacked` or under it, or that names the same file as another line or one inside another's file (dests are compared as bytes, so the cache's file system must distinguish names by their bytes: case-sensitive, with no Unicode normalisation); a record whose fields cannot be listed is refused before it is processed; re-extracts every archive on every run (also with `--verify-only`) and compares the cached unpacked tree with that extraction: with `--verify-only` a tree that differs or is missing is refused, and otherwise it is replaced by the fresh extraction of the verified archives, so every extracted file a build uses is verified, not only the files with a recorded checksum; a fetch that may write holds a lock per record (`$BENCH_CACHE/.lock.<record>`) exclusively, so fetches sharing a cache do not replace a record's files at once, and `--verify-only` holds it shared where the lock file exists, waiting for a fetch that holds it, so that no fetch replaces an archive or the tree while it is checked (where the lock file is absent, it checks unlocked, making none, and refuses the record, before its `ok` line, if the file appeared meanwhile: a fetch makes it before it writes anything) (a lock path holding anything but a regular file is refused; the cache must be on a local file system with hard links: a fetch takes its exclusive lock through a read-only descriptor, which NFS's emulation of `flock` refuses, and a lock file is published with `ln`); gives Info-ZIP's `unzip` each zip archive through a symbolic link of a fixed name in its scratch directory, since `unzip` reads its archive operand as a wildcard first (`pkg[1].zip` would open `pkg1.zip`, if that is present); and refuses any file in a record's directory that the manifest does not list (these directories are on the compiler's include path, so a stray header could shadow a verified one); and refuses a record directory (`$BENCH_CACHE/<record>`) that is a symlink, since that scan does not follow a symlinked record root (twenty-third review; `$BENCH_CACHE` itself may be a symlink). With `GITHUB_TOKEN` set (the tracker and nightly workflows set it on the fetch steps that fetch such files), a file pinned at a commit on raw.githubusercontent.com (a 40-digit lowercase hex commit, and owner, repository and path names of letters, digits, `_`, `.` and `-`, none `.` or `..`: every pin in `tests/MANIFEST`) is fetched through the GitHub API's contents endpoint, authenticated, as raw's unauthenticated rate limit failed the tracker's fetch; any other URL is fetched as it is, unauthenticated. The Authorization header goes to curl on its standard input (`curl -q`, so no curl configuration file is read), never in its arguments; curl runs without the token in its environment, and shell tracing is off while it is handled. Retries: a file fetched as it is is retried by curl `--retry` (exponential backoff, honouring Retry-After) on what that curl counts as transient (HTTP 408, 429, 500, 502, 503 and 504, more in newer versions, and timeouts); through the API, fetch.sh reads each response first: a 403 or 429 that GitHub marks as a rate limit waits for the latest of 60 s, its Retry-After and (no requests remaining) its x-ratelimit-reset, other HTTP 408, 429, 500, 502, 503 and 504 responses, timeouts and failed connections back off from 1 s to 120 s, and anything else fails at once. Each attempt gives up if it cannot connect within 30 s or stalls (under 1 KB/s for 60 s), and no new attempt starts more than 15 minutes after a file's first |
| `bench/run.sh --cc <cc> <flags...>` | builds, runs and checks every workload with one compiler and one set of flags; writes a JSON results file. Before building anything it verifies exactly the `tests/MANIFEST` records whose cached files the run uses (each workload's `record`, and `[sqlite]` for the compile-time experiment), with `bench/fetch.sh --verify-only --kind=bench <records>`, and refuses (exit 1, no results file) unless each is of `kind: bench` and verifies, so a cached input cannot bypass its checksums by being in a record of another kind. `run.py` also checks that every cached path a workload uses lies in its own record's directory, so these records cover every cached input. It removes from its environment, before any compiler runs, the variables that change a compiler's options behind its command line (Clang's `CCC_OVERRIDE_OPTIONS`, and `CL` and `_CL_`, which Clang reads in its CL mode as `clang-cl`), the variables that name startup code of a workload's run (Lua's `LUA_INIT` and `LUA_INIT_5_4`), and GCC's variables that add to its search paths or make it write dependency files (`CPATH`, `C_INCLUDE_PATH`, `CPLUS_INCLUDE_PATH`, `OBJC_INCLUDE_PATH`, `LIBRARY_PATH`, `GCC_EXEC_PREFIX`, `COMPILER_PATH`, `DEPENDENCIES_OUTPUT`, `SUNPRO_DEPENDENCIES`), and records them as `protocol.unset_env`; the tracker marks † a runtime or size ratio from a file that does not record the last group removed. It also refuses to run when a repository source's `#include "..."` names a repository file beside it (relative to the including file) that the tracker does not compare that workload on (`compared_inputs`). It probes the compiler's version (`cc_version`) with the run's `--no-default-config`, if it has one, since a Clang 16 or later loads its default configuration file for `--version` too. `--help` and `--list` need no inputs |
| `bench/compare.py BASE NEW` | per-workload ratios and geometric means between two results files; `--targets` evaluates the thresholds below, for protocol-grade inputs only |

Python is always run as `python3 -I` (isolated mode), so no file in the
current directory or in a fetched tree can be imported.

## The pinned machine

| | |
|---|---|
| Instance | AWS EC2 `m7a.48xlarge` (KVM guest), dedicated to the benchmarks: instance `i-0267e5889b3fe5443`, `us-west-2c`, AMI `ami-06d408b5739effba2` (`al2023-ami-2023.12.20261211.0-kernel-6.12-x86_64`) |
| CPU | AMD EPYC 9R14 (Zen 4, family 25 model 17 stepping 1, microcode 0xa10115b), 2 sockets x 96 cores, 1 thread per core, 192 CPUs |
| Caches | per core 32 KiB L1d, 32 KiB L1i, 1 MiB L2; 32 MiB L3 per 8-core CCX (24 instances) |
| NUMA | 2 nodes: CPUs 0-95 and 96-191 |
| Frequency | no cpufreq interface in the guest (frequency is controlled by the hypervisor); `/proc/cpuinfo` reports 3194 MHz |
| OS | Amazon Linux 2023 (`Amazon Linux 2023.12.20261211`) |
| Kernel | `6.12.120-145.219.amzn2023.x86_64` |
| C library | glibc 2.34 (`glibc-2.34-231.amzn2023.0.8`) |
| Binutils | GNU as/ld 2.41 (`binutils-2.41-50.amzn2023.0.5`) |
| System compiler | GCC 11.5.0 (`gcc`, package `gcc-11.5.0-5.amzn2023.0.5`): the host toolchain (docs/TOOLCHAIN.md, decision 43), which `lean-cc`'s driver runs; not a baseline |
| Baseline compilers | GCC 14.2.1 (`gcc14-gcc`, package `gcc14-14.2.1-7.amzn2023.0.3`) and Clang 20.1.8 (`clang-20`, package `clang20-20.1.8-4.amzn2023.0.1`); see below |
| ASLR | on (`randomize_va_space = 2`), left on |
| THP | `madvise` |

Every results file records the CPU model, kernel, OS, libc, the pinned CPU
and the load average at start and end, so a result from another machine is
recognisable.

## The baseline compilers and flags

- **GCC 14.2.1** (`gcc14-gcc (GCC) 14.2.1 20250110 (Red Hat 14.2.1-7)`,
  package `gcc14-14.2.1-7.amzn2023.0.3`), run as `gcc14-gcc`
  (`compare.py`'s `PINNED_GCC`). As a label of a protocol-5 baseline (`gcc -O1`,
  the `gcc-O1.json` results, the targets' base) `gcc` names this GCC, so the
  baseline `gcc -O1` is `gcc14-gcc -O1`; a command that runs another GCC
  (the hosted smoke check, *Nightly runs*) or a past measurement says
  which. The machine's plain `gcc` is its system GCC 11.5, the host
  toolchain, which is not a baseline (protocol version 5). Its default
  target is `-march=x86-64-v2`; GCC 14's and Clang 20's is
  `-march=x86-64` (`-Q --help=target`, `-###`), and no `-march` is given,
  so a comparison with protocol 4's GCC 11.5 results also compares the
  two defaults.
- **Clang 20.1.8** (`clang version 20.1.8 (AWS 20.1.8-4.amzn2023.0.1)`,
  package `clang20-20.1.8-4.amzn2023.0.1`), run as `clang-20
  --no-default-config` (`compare.py`'s `PINNED_CLANG`), for the clang
  baselines the tracker compares with. Without `--no-default-config`
  it would load `/etc/clang20/x86_64-amazon-linux-gnu-clang.cfg`
  (`--gcc-triple=x86_64-amazon-linux`), an option its command does not
  show (docs/TRACKER.md). With or without it, Clang selects GCC 14's
  installation (`/usr/lib/gcc/x86_64-amazon-linux/14`: its start files
  and `libgcc`) and links with the system `ld`. The flags below are
  Clang's too, after `--no-default-config`. Clang is not a base of the
  targets.
- **Runtime baseline: `gcc -O1`.** Every runtime target is against it
  (other levels, and clang's, are reported beside it).
- **Code size:** reported against both `gcc -O1` and `gcc -Os`.
- **Compile time:** against `gcc -O1` on `sqlite3.c`.
- No other flags: no `-march`, no `-fPIC` or `-fPIE` beyond the
  compiler's own default (on this system GCC 11, GCC 14 and Clang 20
  all produce non-PIE executables by default, ELF type `EXEC`,
  measured on 2026-12-19), no LTO, no
  `-ffast-math`. The compiler under test gets the same flags. `lean-cc`'s
  `-O1` is compared with `gcc -O1`.
- Each workload is built by compiling every source file separately to an
  object with `<cc> <flags> <includes> <defines> -c -x c <src> -o <obj>`,
  then linking with `<cc> <flags> <objects> -o <exe> <libs>`. The compiler
  under test is also the link driver. Sources are passed by path; no
  upstream Makefile, configure script or build tool is run.

## Workloads

Third-party inputs are pinned in `tests/MANIFEST` (revision, files, sha256,
licence and its evidence). The sizes are chosen so that most workloads run
for roughly 0.3-1.5 s at `gcc -O1` on the pinned machine (in its
protocol-5 sample of 2026-12-19, 0.17 s for `bg-fannkuchredux` to 0.67 s
for `lua-objects`), except CoreMark, whose target-mode run takes about 13.9 s
there: its run rules require at least 10 s (*CoreMark and its run
rules*). The library workloads (*Libraries*) run for about 0.4 s each at
`gcc -O1`.

| Workload | Source (pinned in `tests/MANIFEST`, except the classics: repository files, fingerprinted) | Licence | Build | Run | Output check |
|---|---|---|---|---|---|
| `coremark` | CoreMark, eembc/coremark `1f483d5b` | Apache-2.0 | the 5 core files + `posix/core_portme.c`, `-DPERFORMANCE_RUN=1`, `-DFLAGS_STR="<flags>"`, `-lrt` | target mode: `0x0 0x0 0x66 400000 7 1 2000` (performance seeds, 400000 iterations, 2000-byte data); smoke mode: 20000 iterations (see *CoreMark and its run rules*) | target mode: CoreMark's own verdict "Correct operation validated." and no error of any kind (which includes its at-least-10-s rule), `CoreMark Size : 666`, `crcfinal` equals the recorded value; plus an untimed validation build (`-DVALIDATION_RUN=1`, seeds `0x3415 0x3415 0x66`, same iterations) held to the same checks. Smoke mode: per-algorithm CRCs validated (no `[0]ERROR!` CRC line, no "Cannot validate"); the too-short-run error is accepted |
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
| `fib` | `scripts/tracker/classics/fib.c` (ours; not in the targets) | Apache-2.0 (ours) | `-DFIB_MAX=38` | (none) | sha256 of stdout; and stdout begins `0 1 1 2 3 5` and ends `24157817 39088169` (fib(37), fib(38)), one number per line |
| `hanoi` | `scripts/tracker/classics/hanoi.c` (ours; not in the targets) | Apache-2.0 (ours) | `-DDISCS=27` | (none) | sha256 of stdout; and stdout is one line, `134217727` (2^27 - 1 moves) and the moves' checksum |
| the 24 bench-sized classics (`hello`, `sieve`, ... `trace-va`; *Classics*) | `scripts/tracker/classics/<name>.c` (ours; not in the targets) | Apache-2.0 (ours) | the defines of `CLASSIC_SIZED` (for example `-DSIEVE_N=12000000`) | `strrev`: `hello lean-cc`; `wc`: `wc.input` repeated 90000 times on standard input; the others none | sha256 of stdout |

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
  (`bench/embench/support.h`, `bench/embench/harness.c`, Apache-2.0),
  written from the workloads' call interface. The workloads pass a
  declared `char` array to `init_heap_beebs` and then use the storage
  they allocate through other types (`uint32_t` in md5sum, a struct in
  tarfind), which C's effective-type rules do not allow inside a declared
  array. The harness therefore ignores the array and allocates from its
  own `malloc`ed arena of the requested size, which has no declared type,
  so every access is defined. The recorded check values are unchanged. Embench's own scoring (relative to its
  reference platform) is not used; the workloads are timed like the others.
  `embench-1.0` was rejected because every workload in it is GPL.
- **SQLite:** the configuration is named by its arguments,
  `--verify --memdb --size 25`; `--verify` makes speedtest1 hash every
  result, which is the correctness check.
- **Lua:** the scripts are this repository's own (Apache-2.0). Their output does
  not depend on `pairs` order or addresses.
- **Classics** (`fib`, `hanoi`, `collatz`, `isqrt`, `gcdkr`, `listsort`,
  `bytes`; suite `Classics`): software tracker's small programs
  (docs/TRACKER.md); `fib` and `hanoi` were the first workloads `lean-cc`
  compiled. The other five are timed as they are, with no size parameter:
  they are the tracker's compiling classics whose run takes over 1 ms at
  `gcc -O1` on the tracker's host (`CLASSIC_WORKLOADS` in `bench/run.py`;
  1.3 to 20 ms), where a process's start-up alone takes about 0.43 ms
  (`hello`). The tracker's other compiling classics run for about that
  start-up, so a ratio of theirs would time the loader rather than their
  code, so they are timed as **bench-sized** builds instead (below).
  Small programs of the tracker's: they say nothing about the suite's mix, so they are **not in the
  targets' suite** (`targets=False` in `bench/run.py`): `compare.py`
  reports their ratios but leaves them out of the geometric means, the
  worst ratio and the exclusions that the targets count. Their builds
  (`fib`'s and `hanoi`'s sizes, `FIB_MAX` and `DISCS`) are also what the
  tracker builds, since the tracker takes their build from
  `bench/run.py`. They belong to no `tests/MANIFEST` record (`record` is
  `repo`), so nothing is fetched or verified for them; their sources are
  fingerprinted in
  `protocol.inputs`, like the other repository inputs.
- **Bench-sized classics** (`CLASSIC_SIZED` in `bench/run.py`, #1266):
  the tracker's other compiling classics (`hello`, `sieve`, `wc`,
  `strrev`, `times`, `fizzbuzz`, `roman`, `cells`, `mandel`, `dsum`,
  `dnorm`, `dprint`, `arena`, `heapsort`, `lcg`, `endian`, `digits`,
  `ptrdiff`, `revcast`, `rgb`, `words`, `records`, `crc32`, `trace-va`),
  each built from its source with defines that make one run take 25 to
  45 ms at `gcc -O1` on the tracker's host. A source with a natural size
  has a parameter whose default (`#ifndef`) is the old constant
  (`SIEVE_N`, `FIZZBUZZ_LIMIT`, `CELLS_N`, `MANDEL_WIDTH` and
  `MANDEL_HEIGHT`, `HEAPSORT_N`, `CRC32_BYTES`, `LCG_COUNT`, `ECNT` for
  `endian`, `DIGITS_COUNT`); the others repeat the body of `main` under
  `#ifdef NAME_REPEAT` (`HELLO_REPEAT`, ...), code only the bench-sized
  build has. A repetition is not a fresh run of the program: what it
  repeats is that body, inside one process, so state the body does not
  reset carries over (counters and checksums in `arena`, `rgb` and
  `trace-va`, the text `strrev` and `revcast` reverse in place), and
  what follows the repeated part (`roman`'s checksum) runs once. Without the defines, every source preprocesses to the same
  tokens as before, so the tracker's row (its build, output, `.expected`
  file and theorem) is unchanged; only source positions moved, and the
  twelve theorems' generated `TrackerTheorems/*/Program.lean` were
  regenerated for them (`endian.c`'s change keeps every line and byte
  offset, since its proofs spell its AST out with positions). `strrev`
  runs with its row's arguments and `wc` reads its row's input,
  `wc.input`, repeated (`CLASSIC_STDIN`). The tracker shows each one's
  ratios with its row, labelled with the defines (`bench_sized` in
  `scripts/tracker/programs.toml`, docs/TRACKER.md); the ratios are of
  the bench-sized build, not of the row's own. `vsum` is not one:
  `lean-cc` does not compile it yet (it is the `varargs-defs` demo).

### Libraries

Nineteen workloads (suite `Libraries`) time the tracker's library rows
(docs/TRACKER.md, *Packages*) that `lean-cc` compiles, each named after
its row and built from that row's library sources (pinned in
`tests/MANIFEST`, `kind: bench`) and a driver of ours,
`bench/libs/<workload>.c` (Apache-2.0, written from the libraries'
headers and published test vectors; `bench/libs/bench_lib.h` is what the
drivers share). Like the classics they are **not in the targets' suite**
(`targets=False`): the PLAN's suite is CoreMark, Embench-IoT, the
Benchmarks Game, SQLite and Lua.

Each driver first checks its library against published known answers
(the digests of the empty message and of "abc" for the hashes, FIPS-197
and NIST SP 800-38A examples for AES, Eric Young's vectors for Blowfish,
the common RC4 examples, RFC 4648's nonempty examples for Base64, and so
on), and against consistency checks of its own (a 1000-byte message
hashed a byte at a time and at once, a decryption or inverse giving the
input back); each driver's header lists its own. It exits 1 if one
differs, or if a library call reports failure. It then runs the library
`BENCH_PASSES` times (a define, the workload's size, at least 1) over one
64 KiB buffer filled from a linear congruential generator (the UTF-8
decoder over a text of about 54 KB generated from it), each pass's
input written from the previous pass's output (a digest, a ciphertext
block or a checksum folded into the buffer; for RC4, into the next key;
for the UTF-8 decoder, a character of its text replaced), and prints the
verdict, the pass count, the final value and a hash of the buffer. That
dependency is in the source; it does not by itself stop a compiler that
sees the whole program from computing the same output another way, and
the expected values check only the output. The output check is that whole
output (`LIB_OUTPUT` in `bench/run.py`) and its sha256 (*Expected values*).
The passes give about 0.4 s at `gcc -O1` (measured with `gcc14-gcc -O1`
on a shared host with the pinned machine's CPU model).

| Workload | Library (record) | Sources | `BENCH_PASSES` |
|---|---|---|---|
| `bcon-md5`, `bcon-sha1`, `bcon-sha256`, `bcon-md2` | Brad Conte's crypto-algorithms (`[b-con-crypto]`) | `md5.c`, `sha1.c`, `sha256.c`, `md2.c` | 3000, 1700, 1400, 60 |
| `bcon-arcfour`, `bcon-base64`, `bcon-rot13` | the same | `arcfour.c`, `base64.c`, `rot-13.c` | 2000, 650, 2000 |
| `bcon-aes`, `bcon-blowfish` | the same | `aes.c`, `blowfish.c` | 320, 850 |
| `wjcrypt-aes`, `wjcrypt-aes-modes` | WjCryptLib (`[wjcryptlib]`) | `WjCryptLib_Aes.c`; that and `WjCryptLib_AesCbc.c`, `WjCryptLib_AesCtr.c`, `WjCryptLib_AesOfb.c` | 1800, 600 |
| `wjcrypt-md5`, `wjcrypt-rc4`, `wjcrypt-sha256`, `wjcrypt-sha512` | the same | `WjCryptLib_Md5.c`, `WjCryptLib_Rc4.c`, `WjCryptLib_Sha256.c`, `WjCryptLib_Sha512.c` | 4000, 2000, 1500, 2500 |
| `tiny-aes` | tiny-AES-c (`[tiny-aes]`), its default configuration (AES-128; ECB, CBC, CTR) | `aes.c` | 150 |
| `amosnier-sha256` | sha-2 (`[sha-2]`) | `sha-256.c` | 1500 |
| `branchless-utf8` | branchless-utf8 (`[branchless-utf8]`), header only | (the driver only) | 3000 |
| `zlib-adler32` | zlib 1.3.1 (`[zlib]`), `-DHAVE_UNISTD_H -D_LARGEFILE64_SOURCE=1` | `adler32.c` | 21000 |

### Expected values

`bench/expected.tsv` holds the value each timed run's output must
reproduce: a sha256 of stdout, or the string a check regex extracts. The
values of the workloads before the library workloads were recorded with GCC 11.5 at `-O0` (`run.sh --update-expected`),
before protocol 5, and its `-O1` run reproduced each of them;
`coremark@target` (the target-mode CoreMark run, whose `crcfinal` depends
on the iteration count) was recorded with GCC 11.5 at `-O1` and
reproduced at `-O0`. Every protocol-5 baseline run (GCC 14 and Clang 20,
`-O0` to `-O3`, all in target mode, before the library workloads) reproduces every one of them that
target mode checks (`coremark@target`, not smoke mode's `coremark`). Independently of GCC, the Benchmarks
Game programs are also checked at small sizes against upstream's reference
outputs, CoreMark validates its own CRCs for known seeds, Embench workloads
check their own results, and speedtest1 and the Lua scripts are checked for
internal consistency (`--verify`; an assertion). A wrong output fails the
workload, and a failed workload cannot drop out of a comparison silently
(see *Ratios*).

The library workloads' values (*Libraries*) were recorded with GCC 14
(`gcc14-gcc`) at `-O0` on 2026-12-21, after their drivers' known-answer
checks passed, and reproduced at `-O1` and by `lean-cc -O1`. Each value
is the sha256 of a whole output, pass count and known-answer count
included, so the values of two libraries of one algorithm need not
agree. The values of the five classics timed as they are were recorded
the same way on 2026-12-22, and reproduced at `-O1` and by `lean-cc -O1`;
those of `isqrt`, `gcdkr` and `bytes` are also the sha256 of the
tracker's expected outputs (`scripts/tracker/classics/*.expected`). The
bench-sized classics' values were recorded the same way on 2026-12-22
and reproduced at `gcc -O1`, `clang -O2` and by `lean-cc -O1`; they are of
the bench-sized outputs, so not of the rows' expected outputs.

## Running

1. `bench/fetch.sh` (needs the network once; afterwards
   `bench/fetch.sh --verify-only` checks the cache without the network).
2. `bench/run.sh --cc gcc14-gcc -O1 --out <file>` for the baseline
   (`--cc clang-20 --no-default-config -O1` for the clang one), and
   `bench/run.sh --cc <compiler> -O1 --out <file>` for the compiler under
   test. Options: `--mode target|smoke` (default `target`, the protocol;
   `smoke` only shortens CoreMark, for checking the harness), `--reps N`
   (default 5), `--warmup N` (default 1), `--cpu N` (default 8; `-1`
   disables pinning), `--workloads a,b` (skips the compile-time
   experiment), `--size-only` (sizes from the build only: no workload
   binary is run, not even the reference or validation runs, and no
   compile-time experiment), `--compile-reps N` (default 3; 0 skips),
   `--compile-time-only`, `--update-expected`, `--list` (needs no `--cc` and no inputs), and, for the
   tests only, `--compile-input=ARG` (see *Compile time*), and `--tag NAME`
   (the name of the build directory under `$BENCH_CACHE/build`, which is
   deleted and recreated: one path component of letters, digits and
   `. + _ -`, starting with a letter or digit). A compiler given by a
   relative path, and a relative `BENCH_CACHE`, are resolved against the
   caller's directory. `BENCH_CACHE` is resolved once as the kernel
   resolves it (`os.path.realpath`: a symlinked directory is followed
   before a later `..` is applied, not collapsed lexically), and that one
   path is used for the cached inputs, for the ownership checks of
   *Compile time*, and as the `BENCH_CACHE` of the `fetch.sh
   --verify-only` it runs, so all three name the same directory
   (twenty-third review). `run.py` refuses to start unless
   `bench/embench/`, the repository directory on the include path, holds
   exactly the files it expects.
3. `python3 -I bench/compare.py <gcc-O1.json> <new.json> --targets`.

`tests/bench-smoke.sh` (run by `tests/run.sh`) tests these entry points
offline, invoked as above, against a small local manifest
(`BENCH_MANIFEST`) and a fake cache whose records (`[coremark]`,
`[benchmarksgame]`, `[sqlite]`, and empty `[embench-iot]` and `[lua]`)
pin fake inputs at the real workloads' paths. Among its cases: a used
record changed to `kind: tool` is refused (kind mismatch), a checksum
mismatch in a used record is refused before any build, and the same
mismatch in a record the run does not use is not.

### Re-running the results set

`bench/run-all.sh` measures the whole set the tracker reads
(`bench/results/`, *Sample results*) on the host it runs on, in one
command, from a checkout with no local changes (each file records its
commit and whether the tree was clean):

```
bench/fetch.sh
bench/run-all.sh
git add bench/results && git commit
```

Run it one at a time (the configurations' build directories in
`BENCH_CACHE` are named after them). It refuses to start unless the
checkout has no local changes and `gcc14-gcc` and `clang-20
--no-default-config` print exactly the pinned version banners
(`compare.py` `PINNED_GCC` and `PINNED_CLANG`). It builds this checkout's `lean-cc` (`lake build lean-cc`,
`LEAN_NUM_THREADS` 16 unless set), then runs `run.sh` once per
configuration, one after another: `gcc14-gcc` and `clang-20
--no-default-config` at `-O0` to `-O3`, `lean-cc -O1` (its refusals
recorded as failures) and `gcc14-gcc -Os --size-only`. Each `run.sh`
runs in target mode with its defaults, under a memory cap (`systemd-run
--user --scope -p MemoryMax=32G -p MemorySwapMax=0`), pinned to one CPU
(`--cpu N`, default 8), with `--host-note` recording that the host is the
shared development host, not the pinned machine, which the tracker shows
and marks every ratio of with † (docs/TRACKER.md, *Benchmark results*).
The files are written to a staging directory inside the output
directory (`bench/results`, or `--out DIR`) and checked: every file
records the commit the run started at with no local changes, and the
host note; no baseline records a failure; `lean-cc`'s failures are
compile refusals only (`compile failed (1)`), never a failed run, output
check or link. Then the
three `compare.py` reports are written (the informal two must succeed;
the `--targets` one must give a verdict or, on this host, none), and the
staged set replaces every `.json` and `.txt` file of the output
directory (other files, such as `codegen-baseline.tsv`, stay); an
interrupted or failed replacement is undone from git (`git checkout --
bench/results`). The baselines must be the pinned versions: on the development
host, Amazon Linux 2023, `gcc14-gcc` is from the package `gcc14`
(`gcc14-14.2.1-7.amzn2023.0.3`), and `clang-20` from the package
`clang20-20.1.8-4.amzn2023.0.1`, installed there on 2026-12-22 for the
first run. A run takes about an hour.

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
  other load. `run.sh` records the 1-, 5- and 15-minute load averages at
  the start and at the end. The run is protocol-grade only if each is at
  most 1 at the start and at most 2 at the end; the end allows for the
  benchmark's own pinned process, which by itself is a load of about 1.
  `run.sh` warns, and `compare.py` gives no verdict, otherwise
  (`run.idle_problem`).

### Ratios and the geometric mean

For each workload, `ratio = median(new) / median(base)`; above 1 means the
compiler under test is slower. The suite summary is the geometric mean
`exp(mean(ln ratio))` over the workloads of the targets' suite (all but
the classics and the library workloads) whose output was checked in both files. Every workload of the targets' suite counts once: the suite is not weighted by suite or
by runtime. A workload that failed to build, run or check in either file
is listed as excluded, and with `--targets` any exclusion from the
targets' suite is a failure (a classic's or a library workload's is
listed, and fails nothing).

## Targets

From PLAN.md, *Testing* item 9. The base is `gcc -O1`. The targets are
over the PLAN's suite: CoreMark, Embench-IoT, the Benchmarks Game,
SQLite and Lua. The classics (`fib`, `hanoi`) and the library workloads
(*Libraries*) are not in it; their ratios are reported beside it, and
one of them recorded as failed in one file is listed
(`excluded_reported`) without failing "no excluded workloads". One
missing from a file altogether (neither measured nor recorded as failed)
still means no verdict, like any missing workload (below).

- **Runtime:** geometric mean of the ratios **at most 1.15**, and **no
  single workload above 2.0**. Per-workload ratios are always reported.
- **Code size (soft target):** geometric mean of the per-build ratios of
  *total loadable size* **at most 1.25** against `gcc -O1`. Also reported,
  without a target: `.text`, read-only tables, and all of these against
  `gcc -Os`.
- **Compile time:** at most **3.0x** `gcc -O1` on `sqlite3.c`.

`compare.py --targets` exits 1 when a hard target (runtime, compile
time, no exclusions) fails; the code-size target is reported only.

**A verdict needs protocol-grade inputs.** `--targets` gives PASS or FAIL
only when both results files were measured under this protocol:

- protocol version 5, `--mode target`, 5 timed runs after 1 warm-up, and
  the pinned compile-time experiment (`sqlite3.c`, 3 times);
- every workload of the table, the classics and the library workloads
  too, accounted for (measured, or recorded as a failure, which then
  fails the "no excluded workloads" target unless it is outside the
  targets' suite), no
  unknown workload, and every measured workload run with the canonical
  target-mode arguments and build (for CoreMark, 400000 iterations);
- the same input fingerprints as the checkout running `compare.py`: the
  sha256 of `tests/MANIFEST` (which pins every fetched file) and of each
  repository-owned workload input (`bench/embench/*`, `bench/lua/*.lua`,
  `bench/libs/*`, and the classics' sources in `scripts/tracker/classics/`),
  recorded by `run.py` as `protocol.inputs`;
- the compiler command (`--cc`) a single program, with every flag in the
  checked flag list; BASE the pinned GCC with exactly `-O1` and no link
  flags, NEW with the same flags;
- pinned to CPU 8, on the dedicated pinned instance (its recorded machine
  identity, CPU model, 192 CPUs, kernel, OS build and C library package,
  as in the table above), idle by the *Quiet host* rule (load averages at
  most 1 at the start and at most 2 at the end), and with no noisy
  workload;
- BASE and NEW from the same machine: the same machine identity (a salted
  hash of `/etc/machine-id`), CPU number, CPU model, kernel, OS and libc.

Otherwise it lists every problem, reports the targets as "met"/"NOT MET"
for information only, and exits 2. A workload whose run arguments or build
differ between the files (for example CoreMark in smoke against target
mode) is excluded from the ratios. Without `--targets`, informal ratios
between any two files are always available.

### The parity reference

PLAN.md says the thresholds were calibrated in December 2026 against a
parity reference that measured 1.14x `gcc -O1` (worst 1.90x, range
0.90-1.90x) on a different 29-workload suite (a GCC whose build PLAN.md
does not name, measured before protocol 5: not the GCC 14 baseline
here), and asks for the ratio to be
rechecked on this suite. That reference is another verified C compiler.
The PLAN's provenance rules forbid running another verified C compiler or
inspecting its output, so **we cannot re-measure the reference on this
suite.** The thresholds stand as given: 1.15x geometric mean, 2.0x worst
workload.

**The recheck is waived.** The human waived it (ledger decision 5,
December 2026), so the thresholds above stand as calibrated.

## Code-size metrics

For every build, `run.sh` parses the ELF files directly (64-bit
little-endian ELF section and program headers):

- **Total loadable size** (`size.exe.load_memsz`): the sum of `MemSiz` of
  the `PT_LOAD` program headers of the linked executable, i.e. the `LOAD`
  rows of `readelf -lW`. `load_filesz` sums `FileSiz` likewise. This is the
  target metric. It includes the C runtime start files the link driver
  selects: in the pinned non-PIE baseline (above), glibc's (`crt1.o`,
  `crti.o`, `crtn.o`) and GCC's (`crtbegin.o`, `crtend.o`); a dynamically
  linked PIE takes `Scrt1.o`, `crtbeginS.o` and `crtendS.o` instead
  (and `-static-pie` glibc's `rcrt1.o`); whose GCC installation can differ between compilers (on
  the pinned machine clang links GCC 14's, while `lean-cc` links the
  host's GCC 11's), and the dynamic-linking tables, which are much the same but
  not identical (when inlining a copy removes a build's last call to
  glibc's `memcpy`, it can also remove a dynamic symbol and a relocation).
  The bytes the builds share dilute ratios on small programs, and those
  that differ (start files, dynamic-linking tables) move them either way;
  the object metrics below include neither.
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
peak RSS from `wait4` (`ru_maxrss`): the largest peak resident set of one
process among the compiler and the descendants waited for in its tree
(the driver, or `cc1` or `as` through the driver's own waits), not the sum
of processes resident at once; the result (`max_rss_kib`) is the largest
of the 3 runs' readings. The stage timed is
"C source to object file", which is equivalent for `gcc -c` and
`lean-cc -c`. Per-pass time inside `lean-cc` is reported by `lean-cc`
itself: when the compiler accepts `--time-report=FILE` (probed with
`--time-report=FILE --version`; `lean-cc` does, GCC does not), every
repetition adds that flag, and the results record each repetition's
per-pass records (pass name, nanoseconds) and peak RSS under
`compile_time.<input>.per_pass`, with the median per pass. For other
compilers `per_pass` is `null`. While `sqlite3.c` is outside the first
slice, this is exercised on a fixture source: `--compile-time-only
--compile-input=tests/fixtures/two-unit/a.c` compiles that one argument instead of
`sqlite3.c` (a testing option; such a result is not protocol-grade). An
input that names a file in the bench cache is verified, before anything is built, against the
manifest record owning it (the first path component below
`$BENCH_CACHE`): a modified cached file, or one no record owns, is refused
like any other unverified input. Which file the input names is taken
from the argument the compiler actually receives: an argument that is not
an option names one path, the file itself, always from the caller's
directory, and is never split at `=`, since a filename may contain one
(twenty-first review); only an
option (starting with `-`) is read as `OPTION=VALUE`, and its value is
checked as a path from the caller's directory and from the compile's
directory, which `run.py` creates before the check (twenty-fifth review:
on a fresh `--tag` it did not yet exist, so a value relative to it was
skipped as missing and the compiler then opened it, possibly a cached
file, unverified). A name reached through the compile's directory lies
in the cache's `build/`, which no record owns, so an option value that
exists relative to it is refused. Either is checked as named (nothing resolved) and as the
argument the compiler receives, under every name the kernel passes
through when it opens it, each component as named before a symlink there
is followed, and as finally resolved. Two conservative rules then refuse
an input outright, without trying to resolve which record it might
belong to (twenty-fourth review): (1) any name inside the cache that is a
symlink (a symlinked subdirectory or file inside a real record directory,
or a symlinked record directory) refuses the input, since `fetch.sh`
never creates one (archives hold no symlinks, and record directories
must be real directories), so nothing reached through one is a verified
file; previously the parents were resolved first, so a file named through
a symlinked subdirectory pointing outside the cache went unverified; and
(2) a name inside the resolved target of a manifest record directory that
is a symlink (e.g. `$BENCH_CACHE/sqlite` pointing to another disk) refuses
the input however it is named (twenty-second review), consistent with
`fetch.sh` refusing every symlinked record directory (twenty-third
review: its unlisted-file scan did not follow the link). Only manifest
record names count for (2): another symlinked directory of the cache,
such as `$BENCH_CACHE/results`, is no record and confers no ownership, so
a file in its target named from outside the cache is an ordinary outside
input. Otherwise a name inside the cache belongs to the record of its
first component, which must verify; one the manifest does not have (e.g.
`build/`) is refused, so a file in the cache that is not a listed,
verified file of a record is never compiled. A GCC
response file (`@FILE`, or an option whose value starts with `@`) is
refused (a usage error, exit 2), since the arguments it holds would not
be checked (twenty-second review). An
input outside the cache (a fixture, a repository file) needs no cache. An argument that is not an option
is always passed to the compiler as an absolute path resolved from the
caller's directory, whether or not it exists there (twenty-fifth review),
since the compile runs in its own directory: the compiler opens exactly
the file that was checked, never one relative to the compile's directory. Both the check and that absolute path resolve the name as
the kernel does when it opens the file: each directory component,
symlinks included, is followed before a later `..` is applied
(`fs_path` in `bench/run.py`). A lexical collapse (`os.path.abspath`)
would turn `link/../sqlite3.c`, with `link` a symlink to a directory in
the cache, into a file beside `link`, outside the cache: the cached file
the compiler opens would go unverified (twentieth review;
`tests/bench-smoke.sh` checks both the plain and the `--src=` form, a
symlinked record directory with an unlisted file in its target, a
`BENCH_CACHE` named through a directory symlink and `..`, the refused
response files, and, on a fresh `--tag`, a modified cached file named
relative to the compile's directory, plainly and as `--src=`, never
compiled).

## Code size and compile time on the test corpus

Most workloads of the targets' suite are outside the slices `lean-cc` compiles today, so
milestone 7 (docs/design/SSA.md, section 9) tracks its passes on the test corpus
instead: `scripts/codegen-baseline.sh [--reps N] [--seeds N] [--timeout SECS] [--cc PATH]
[--corpus DIR] [--level L] [--out FILE]` (build the compiler first with `lake build
lean-cc`; the script measures whatever binary is there; `--level`, from
milestone 8's PR 1a, is the level every compile is given, `O0` by
default, named in the `TOTAL` row's status column as the level
requested: a `--cc` wrapper must compile at the level it is given,
adding or overriding no `-O` option, which the script does not check) compiles every C
source under `tests/` (except `tests/out`, `tests/intake/reject`,
`tests/intake/driver-reject` and the build-system fixtures `tests/build-systems`, whose `config.h` the build
systems generate) and the difftest generator's programs at seeds 1 to 50
(`gen_slice.py`, default features, and `+loops,+switch,+goto`) with
`lean-cc -c`, three times each (no `-std` flag, so the driver's
default dialect, GNU17 (as is the pinned machine's GCC 11's and 14's; GCC 15 and later
default to GNU23), not strict C17: trigraphs, for one,
stay off, so `tests/regalloc/c17/trigraph.c` is rejected here and
accepted with `-std=c17`), and writes one row per file: its status,
the object's `.text` bytes (every section of that name, summed), and the medians of the `compileUnit` pass
(`--time-report`: the verified pipeline from the elaborated program to
the object's rendered assembly text. The interval ends when
`CUnit.emitText` returns, so it **includes rendering the text**, and a
pass that changes code size changes rendering time too. The frontend,
the unit record and the external assembler that writes the ELF object
measured for `.text` are outside it) and of the whole invocation's wall time on a monotonic
clock (the mean of the two middle readings for an even `--reps`,
rounded down to a whole nanosecond). The
status is `ok`, `rejected` (every repetition exits 1 with the driver's
rejection, *outside the slice*, *rejected by lean-c-frontend*, a
deliberate refusal *outside the verified subset* or a constraint
violation *violates a constraint (C17 ...)*, as its last diagnostic,
matched by how the driver's message ends, so that a source path
containing that wording cannot make another failure a rejection, no
missing include and no bug or infrastructure diagnostic), or `failed`
(anything else: a crash; a Lean panic (`PANIC at`) or uncaught
exception, but not a rendered diagnostic whose file name, set by
`#line`, merely begins that way; a bug or infrastructure diagnostic
(an error whose identifier is `[cpp.failed]`, `[internal....]` and the
like, or a `lean-cc:` line reporting a bug) or a preprocessor resource
limit (`[cpp.expansion-limit]`, `[cpp.expansion-depth]`,
`[cpp.include-depth]`, `[cpp.if-depth]`, `[cpp.output-limit]`, or the
parser's `[parse.too-deeply-nested]`, the elaborator's
`[init.too-deep]`, or a size limit (`[unsupported.init-size]`,
`[unsupported.json-depth]`, `[decl.array-too-large]`,
`[decl.type-too-large]`, the slice's member-offset bound (a
`[slice.member]` error saying *a member at an offset of 2^62 bytes or
more*; its other refusals stay rejections), the backend's
`[bounds.size]` (which, like the member bound, the
driver reports as *outside the slice*: counting it as a failure is this
benchmark's choice, so that a corpus file at the size limit is looked
at, not filed with the slice's refusals); not
`[decl.array-size-overflow]`, an array
bound whose constant expression has no valid value (it overflows, C17
6.6p4, or its evaluation is undefined, as for `(-1) << 1`, 6.5.7p4),
which is a rejection: the bound is not an integer constant expression,
whatever the size limits): the frontend's
or the target's own limit. C17 5.2.4.1 asks only that an implementation
translate and execute one program reaching all its minima (the
65 535-byte object minimum for hosted implementations only); it sets no
cutoff. A row is `failed` when the compiler actually diagnoses one of the
limits listed here, which is the compiler unable to take the source, not
the slice refusing it. Other bounds the compiler diagnoses are the
slice's and stay rejections: `[bounds.params]`, for one, is the
verified subset's limit of 22 parameters of class INTEGER and eight of
class SSE, counted apart, on every function defined or used and every
called function type (an
unused declaration is not checked; distinct from how the ABI assigns argument
registers, and from C17 5.2.4.1's minimum parameter count)) or an unreadable source
(`[cpp.file-not-found]`), whatever the exit status, and even when a rejection
follows it; the driver's report that it could not write the time
report, whatever follows; a missing include; an object that is not a single ELF64
relocatable object or whose section table or sections extend past
its end, or that `ld -r` refuses (a malformed symbol or relocation
table, say); a time report without a positive integer `compileUnit:`
reading; timing medians that cannot be computed; a compilation still
running after `--timeout` seconds (default 600; `timeout --kill-after`
stops it and the run goes on; the deadline counts from the start of
the runner that times the compiler, a few tens of milliseconds before
the compiler's own); repetitions that disagree). A
missing include fails a file whatever the exit status. A corpus whose
`tests/` is a symbolic link is refused (exit 2), as are an empty corpus
(no source and `--seeds 0`) and an `--out` that is a measured source
or, with `--seeds`, the generator (directly or through a link). The table
is rendered in full before `--out` is written, so a failure while
rendering it leaves an existing table as it was. An object must also have the ELF64 header size, 64. The compiler runs with an empty
standard input, so a compiler wrapper that reads it cannot consume the
corpus list. A
run with a failed file prints its diagnostics and exits 1, so a crash
cannot pass for a smaller, faster table. Without `--out` the table goes
to the inherited standard output. `tests/bench-smoke.sh` tests these
cases with stub compilers and a small corpus (`--corpus`). This is a
development measurement, not protocol-grade: it runs on whatever host it
is run on, with no pinning and no idle rule, so its code sizes are exact
and its times are indicative only.

The status classification has a deliberate scope. The script is
untrusted and outside every proof, and its table is a baseline for
later optimisation PRs, not a check of the compiler. It assumes the
lean-cc built from this tree (or a wrapper that only adds options),
run on the checked-in corpus and the generator's programs, whose paths
and `#line` names do not imitate the driver's messages. It does not try
to classify correctly a compiler or wrapper that misreports its own
outcome, a source crafted so that a diagnostic's text or file name
reads like one of the driver's bug, panic or rejection lines, or a
malformed object that `ld -r` accepts. The cases listed above that go
beyond that assumption are kept, but no more are sought. The script
measures the code size and compile time of the listed sources on the
bench machine (#325); cancellation and hostile or unusual environments
are out of scope. Ctrl-C or SIGTERM stops a run once the compilation in
progress ends (that compilation runs under `timeout`, in a process
group of its own), with no table written; nothing else about stopping a
run is handled. Search-path variables reach the compiler as they are;
`TMPDIR` is set to a directory of the run's own.
Misuse of the script's own arguments is also out of scope: an `--out`
or `--corpus` that aliases the script, a measured source or each other;
an empty or odd corpus; an unwritable or special output path. The
guards already present for some of these are kept, but no more are
sought. A finding
that could make a correct invocation report a wrong number or a wrong
classification is in scope.

The baseline, at the base of the milestone-7 series (origin/main
`8460710b`), is `bench/results/codegen-baseline.tsv`, measured with
this script (generated programs at their stable paths) and that
commit's `lean-cc` on the shared development host (192 CPUs, load
average 70 to 90 during the run):

| Corpus | Files accepted | `.text` bytes | `compileUnit` (sum of medians) |
|---|---|---|---|
| `tests/` sources | 82 (28 rejected) | 339 352 | 0.31 s |
| generated, seeds 1 to 50, two feature sets | 100 | 8 869 999 | 7.90 s |
| total | 182 | 9 209 351 | 8.20 s |

Every PR of the series records its change **on the same inputs**: it
runs the script with `--corpus` pointing at a checkout of this table's
commit (`8460710b`), whose sources and generator are the table's, with
the PR's compiler (`--cc`), and compares file by file; the corpus
itself moves with every PR that adds tests (`tests/fixtures/addr-data`,
say, came after the table), so comparing a later checkout's totals with
this table would attribute new or changed test files to the compiler.
Pinning the corpus does not pin the host headers that `lean-cc` reads.
They depend on the host's GCC and on the include environment
(`CPATH`, `C_INCLUDE_PATH`), and a different header can turn a row
from `ok` to `rejected`. So a comparison reruns **both** compilers, the
base's and the PR's, on the same host in the same environment, from
**one directory** with the same script and corpus, changing only
`--cc`, and compares those two runs. The generated programs are written
at stable paths in the corpus's `build/codegen-baseline/gen/` (outside
`tests/out`, which `tests/run.sh` clears), not in a temporary directory: the driver hashes a source's canonical path
into its symbol names, so the same C at another path renders different
assembly, and the two runs would time different work. This table is the reference for the series'
host, not a substitute for the base run elsewhere. Search-path variables
are passed through unchanged and each compilation runs in its source's
directory, so search-path variables (`CPATH` and the like) need
absolute entries.
Changes in the corpus or in which files are accepted are reported
separately, as rows that appear, disappear or change status.

Recorded changes, each on the `8460710b` corpus, both compilers run from
one directory on the shared development host (M1's on the pinned
machine):

| PR | Base | `.text` bytes, base → PR | `compileUnit`, base → PR | Status changes |
|---|---|---|---|---|
| SSA destruction (SSA.md 10, PR 4) | `58b175cd` | 7 043 287 → 7 036 161 (−7 126, −0.10 %; 117 files smaller, none larger; `tests/` 254 401 → 252 903, generated 6 788 886 → 6 783 258) | 8.26 s → 8.36 s (+1.2 %, within the host's noise) | none (182 ok, 28 rejected in both) |
| Emission with registers (SSA.md 10, PR 3; its `lean-cc` at `67c6f407`) | `0105c58e` | 7 036 161 → 5 877 756 (−1 158 405, −16.46 %; of the 177 files with code, 149 smaller, 26 larger, 2 unchanged, and 5 with no `.text` in either run; `tests/` 252 903 → 214 491, generated 6 783 258 → 5 663 265) | 8.17 s → 7.43 s (−9 %) | none (182 ok, 28 rejected in both) |
| SSA construction (SSA.md 10, PR 5; its `lean-cc` at `c15fedd4`, after a merge of `734782ae`) | `734782ae` | 5 877 756 → 6 051 566 (+173 810, +2.96 %; of the 177 files with code, 119 larger, 58 unchanged, none smaller, and 5 with no `.text` in either run; `tests/` 214 491 → 217 243, generated 5 663 265 → 5 834 323) | 7.34 s → 7.81 s (+6 %, host load average 45 to 70) | none (182 ok, 28 rejected in both) |
| Entry zeroing of the live temporaries only (SSA.md 10, PR 6b; its `lean-cc` at `6c804b3a`, after a merge of `f82be9aa`) | `f82be9aa` | 6 051 566 → 4 156 676 (−1 894 890, −31.31 %; of the 177 files with code, 167 smaller, 10 unchanged, none larger, and 5 with no `.text` in either run; `tests/` 217 243 → 172 942, generated 5 834 323 → 3 983 734) | 8.58 s → 6.85 s (−20 %) | none (182 ok, 28 rejected in both) |
| Per-function scratch registers (SSA.md 10, PR 7a; its `lean-cc` at `f5237a62`) | `e55aa1a0` | 4 156 734 → 4 091 951 (−64 783, −1.56 %; of the 178 files with code, 118 smaller, 60 unchanged, none larger, and 7 with no `.text` in either run; `tests/` 173 000 → 167 278, generated 3 983 734 → 3 924 673) | 6.46 s → 6.44 s (−0.2 %, within the host's noise) | none (185 ok, 25 rejected in both) |
| Dominance-order colouring (SSA.md 10, PR 7b; its `lean-cc` at `931cc717`) | `474f5313` | 4 091 951 → 4 090 549 (−1 402, −0.03 %; of the 178 files with code, 87 smaller, 1 larger (+4 bytes), 90 unchanged, and 7 with no `.text` in either run; `tests/` 167 278 → 167 194, generated 3 924 673 → 3 923 355) | 6.11 s → 6.27 s (+2.7 %, within the host's noise; load average about 85) | none (185 ok, 25 rejected in both) |
| `construct_ssa`, proofs only (SSA.md 10, PR 7c; its `lean-cc` at `f84e469f`) | `2e8c5696` | 4 091 951 → 4 091 951 (unchanged: every file's `.text` identical; measured on a base before PR 7b, and since the change is proofs only, PR 7b's figures above carry over) | 6.23 s → 6.05 s (−2.8 %, within the host's noise; load average about 60) | none (185 ok, 25 rejected in both) |
| The first optional rules (SSA.md 10, PR 6c; its `lean-cc` at `add90634`) | `786efb64` | 4 090 549 → 3 926 842 (−163 707, −4.00 %; of the 178 files with code, 124 smaller, none larger, 54 unchanged, and 7 with no `.text` in either run; `tests/` 167 194 → 162 606, generated 3 923 355 → 3 764 236) | 6.04 s → 6.28 s (+3.9 %; load average about 85, so not separable from the host's noise; the 90 optional rules are tried at each node eligible for optional matching: straight-line instructions and tiled expressions other than temporaries, `?c` constants and direct addresses, not call or terminator roots; SSA.md 6.3, *As implemented (PR 6c)*) | none (185 ok, 25 rejected in both) |
| `Rules.opt` off at `-O0` (OPT.md F3, milestone 8 PR 1a; its `lean-cc` at `dce4b4aa9`; `--level O0`) | `8a10ad341` (the merge base of `dce4b4aa9`) | 3 926 842 → 4 090 549 (+163 707, +4.17 %; of the 178 files with code, 124 larger, none smaller, 54 unchanged, and 7 with no `.text` in either run; `tests/` 162 606 → 167 194, generated 3 764 236 → 3 923 355: the first optional rules' row, reversed) | 6.18 s → 6.07 s (−1.9 %, within the host's noise; load average about 45 to 70); whole invocations' `wall_ns` 63.19 s → 64.59 s (+2.2 %; by set, `tests/` 25.19 s → 26.00 s, +3.2 %, generated 38.01 s → 38.59 s, +1.5 %); peak RSS (`/usr/bin/time %M`), each of the 185 files compiled once by each: the maximum 103.0 → 101.3 MB over `tests/` and 105.3 → 105.3 MB over the generated programs, per file within −3.4 % to +6.2 % | none (185 ok, 25 rejected in both) |
| Constant folding (M1, OPT.md section 3.3, milestone 8 PR 1c, #863; its `lean-cc` at `0dcdfdb3d`; `--level O1`; on the pinned machine, `vcc-bench-ec2`, under protocol 3's idle rule: each run started at every load average at most 0.9 with no runner job, and ended at a one-minute load average at most 2, a run ending above it repeated) | `ed9d15a88` (the merge base of `0dcdfdb3d`) | 4 060 559 → 3 907 904 (−152 655, −3.76 %; of the 187 files with code, 144 smaller, none larger, 43 unchanged, and 7 with no `.text` in either run; `tests/` 167 646 → 154 615, generated 3 892 913 → 3 753 289) | 7.76 s → 7.58 s (−2.3 %); whole invocations' `wall_ns` 26.20 s → 26.24 s (+0.1 %; by set, `tests/` 7.30 s → 7.34 s, generated 18.90 s → 18.89 s); `P_0` (the PR at `--level O0`) 26.29 s; compile-time caps (`scripts/compile_caps.py --p0 PR-O0 --pr O1,O2,O3,Os,Og PR-O1 --base O1,O2,O3,Os,Og BASE-O1`, the five nonzero levels sharing one pipeline in each build): per pass +0.564 % (`tests/`) and −0.044 % (generated), all passes −0.129 % and −0.246 %: both caps hold (exit 0) | none (194 ok, 16 rejected in all three runs) |
| 32-bit values set by a 64-bit copy (B1, OPT.md section 3.3, milestone 8 PR 2a, #895; its `lean-cc` at `732a57969`; `--level O1`; on the pinned machine, `vcc-bench-ec2`, under protocol 3's idle rule: each run started at every load average at most 0.9 with no runner job, and ended at a one-minute load average at most 2, a run ending above it repeated) | `3d5e9b36b` (the merge base of `732a57969`) | 3 908 313 → 3 546 729 (−361 584, −9.25 %; of the 188 files with code, 157 smaller, none larger, 31 unchanged, and 7 with no `.text` in either run; `tests/` 155 024 → 146 564, generated 3 753 289 → 3 400 165) | 7.57 s → 7.04 s (−7.0 %); whole invocations' `wall_ns` 26.17 s → 25.59 s (−2.2 %; by set, `tests/` 7.38 s → 7.33 s, generated 18.79 s → 18.25 s); `P_0` (the PR at `--level O0`) 26.50 s; compile-time caps (`scripts/compile_caps.py --p0 PR-O0 --pr O1,O2,O3,Os,Og PR-O1 --base O1,O2,O3,Os,Og BASE-O1`): per pass −0.641 % (`tests/`) and −2.797 % (generated), all passes −1.024 % and −4.397 %: both caps hold (exit 0) | none (195 ok, 15 rejected in all three runs) |
| Slot promotion (M3-c, OPT.md section 3.3, milestone 8 PR 5, M3-c-3b; its `lean-cc` at the PR's head; `--level O1`; on the shared development host, unpinned, not protocol 3; measured on the PR's own `tests/` and the generator's 100 programs, not on the `8460710b` corpus) | `f3f7616e9` (its base on main) | 3 977 397 → 3 945 382 (−32 015, −0.80 %; of the 498 files with code, 228 smaller, 30 larger, 240 unchanged, and 16 with no `.text` in either run; `tests/` 658 895 → 649 845 (−1.37 %), generated 3 318 502 → 3 295 537 (−0.69 %)) | 8.89 s → 9.98 s (+12.4 %; the search runs on every function with a candidate); whole invocations' `wall_ns` 75.55 s → 76.69 s (+1.5 %; by set, `tests/` 51.79 s → 52.26 s, generated 23.75 s → 24.43 s); `P_0` (the PR at `--level O0`) 78.11 s; compile-time caps (`scripts/compile_caps.py`): per pass +0.886 % (`tests/`) and +2.662 % (generated), all passes −1.236 % and −3.037 %: both caps hold on the figures (exit 3, inconclusive only because each run exits 1 on the same 21 files that need include paths the script does not pass, #1547) | none (514 ok, 42 rejected, 21 failed in all three runs) |

Destruction's saving is the 64-bit self-moves the coalescing leaves,
which it drops; `Linearise` produces no block parameters yet, so no
corpus file has an edge copy.

Emission with registers puts each function's six heaviest colours in
the allocatable callee-saved registers (`place`), so their accesses are
register moves rather than stack accesses. The files that grow are all
small: by at most 12 bytes and at most 12.5 % (48 bytes to 54), where a
register's save and restore cost more than the spill-slot accesses it
replaces.

SSA construction gives each definition of a temporary its own
temporary, so a function has more of them, and selection still zeroes
every temporary at the function's entry (SSA.md 5.4; PR 6b, the next
row, zeroes only the live ones). The growth is those zeroing moves: on `gen/ctl-18.c`
(+3 504 bytes) the PR's assembly has 296 more `movq $0` / `movl` / `movq`
triples of 12 bytes and no other material change. Edge copies cost
nothing measurable: the allocator coalesces them.

Zeroing only the temporaries live at the entry (`Cfg.liveIn` of the
entry block, the least solution) removes almost all of the entry
block's zeroing moves, those SSA construction added and those before
it. These moves set `Cfg` temporaries, which the compiler generates, not
C objects (whose initialization, explicit or the zero of 6.7.9p10, is
lowering's and unchanged). In the measured corpus almost every
temporary is defined on every path before its first use, so few are
live at the entry. Later commits of the PR change only documentation,
docstrings and tests, not the code `lean-cc` emits. The host was
heavily loaded during both runs (load average about 190 to 340 on 192
cores), so the compile times are less precise than the sizes.

Numbering scratch registers per function, rather than from 0 in every
tile, gives each scratch value its own virtual register, so the
allocator no longer sees one register reused, with interference, across
unrelated tiles; the code is smaller where that had cost a spill slot or
a move. The base is `e55aa1a0`, the branch point; later commits of the
PR change the compiled traversal (tail-recursive, the same result),
documentation and tests, not the code `lean-cc` emits. The host's load
average was about 100 on 192 cores.

The cost of fresh scratch registers is in the interference graph: each
has its own edges to the virtual registers live across it, where a
reused one shared them, so the graph grows with the live registers times
the function's scratch registers (SSA.md 6.3). The corpus does not show
it; an adversarial probe does. `unsigned long f(void)` returns
`val() + (val() + ... (64 calls) ... + (__builtin_memcpy(&g[0], &h[0],
4096), (... (__builtin_memcpy(&g[127], &h[127], 4096), 0UL))))`, with
`struct B { char c[4096]; } g[128], h[128];` and `val` external, so 64
call results (temporaries) stay live across 65 536 copy chunks.
`compileUnit` goes from 2.5 s to 8.4 s and peak memory from 374 MB to
638 MB, with the same `.text`. Local colouring of registers live over a
single instruction would remove those edges; it is a follow-up (#262),
for when real code hits this cost.

Colouring in dominance order (each block's definitions after those of
the blocks that dominate it, a reverse postorder of the walk from the
entry) changes few choices. The row above is this table's corpus (the
baseline's, pinned at `8460710b`): `.text` shrinks by 0.03 %. The
colour count is measured on another corpus, `tests/regalloc-corpus.sh`'s
(the intake and regalloc sources), where the total is unchanged: 281
colours over 122 functions before and after (the script reports the
total, not per-function counts).

## CoreMark and its run rules

CoreMark is built unmodified, from the pinned sources, exactly as its
`posix` port's Makefile would build it (same files, same defines, same
arguments), but by passing paths to the compiler. Its run rules (README.md
"Run Rules" at the pinned revision) require at least 10 s of run time and
successful validation for both the performance seeds (`0,0,0x66`) and the
validation seeds (`0x3415,0x3415,0x66`), with a 2000-byte buffer. There are
two modes:

- **Target mode** (`--mode target`, the default, and the only mode
  `compare.py --targets` accepts): 400000 iterations, about 13.9 s at
  `gcc -O1` on the pinned machine (about 28700 iterations/s), so a
  compiler up to about 1.39x faster than `gcc -O1`'s median on CoreMark
  should still meet the 10 s minimum (an estimate: every run must) (the fastest baseline, `gcc -O2`, takes 12.3 s). Both the timed performance runs and the untimed
  validation run (same iteration count) must print CoreMark's
  "Correct operation validated." with no `ERROR!` and no "Errors
  detected"; CoreMark itself counts a run shorter than 10 s as an error, so
  a too-short run fails the workload rather than being accepted. If a
  compiler ever makes CoreMark run under 10 s, raise the iteration count
  (a protocol change).
- **Smoke mode** (`--mode smoke`): 20000 iterations (about 1 s). CoreMark
  prints "Must execute for at least 10 secs" and this is accepted; only
  its CRC validation is checked. For checking the harness (the hosted
  nightly job), never for targets.

**A CoreMark score must not be published from these runs.** The protocol
reports runtime ratios only; a published score must also follow
CoreMark's reporting rules.

## Nightly runs

PLAN.md requires benchmarks to run nightly on the pinned machine, not on
shared CI runners. The pinned machine is an EC2 instance that runs nothing
else (ledger decision 14), with a GitHub Actions self-hosted runner
(`vcc-bench-ec2`; ledger decision 3), with these restrictions:

- it carries only the label `bench-pinned`, and only the `pinned` job of
  `.github/workflows/nightly.yml` uses it;
- that workflow has no `push` or `pull_request` trigger (only `schedule`
  and `workflow_dispatch`), the job runs only for `main` of this
  repository, and its token is read-only;
- the repository requires approval for workflows from every outside
  contributor;
- the runner runs as a separate unprivileged local user (`runner`) with
  no cloud credentials, as a systemd service. The instance's role grants
  only the AWS Systems Manager agent's permissions, and a firewall rule
  (the systemd unit `runner-imds-block`) stops the `runner` user from
  reaching the instance metadata service, so jobs cannot obtain even
  those;
- the instance accepts no inbound connections (a security group with no
  inbound rules, no public address); it reaches GitHub through a NAT
  gateway, and is administered only through Systems Manager.

The `pinned` job runs `bench/fetch.sh`, the `gcc -O1` baseline (`gcc14-gcc`) in target
mode pinned to CPU 8, and the `-Os` sizes, and uploads the result files as
an artifact. A result that breaks the *Quiet host* rule gets no verdict
from `compare.py --targets`; the job still records it.

The hosted nightly job (`.github/workflows/nightly.yml`) runs a smoke
check only: `bench/fetch.sh`, then `bench/run.sh --cc gcc -O1 --mode smoke
--cpu -1` with the container's plain `gcc`, GCC 11 (no pinning: hosted runners have fewer than 9 CPUs). It caches
the downloads with `actions/cache`, keyed on `tests/MANIFEST` and
`bench/fetch.sh`; `fetch.sh` verifies every checksum and every unpacked
tree on a cache hit just as after a download.

## Sample results

`bench/results/` holds one matched set of results files (our own
measurements, not third-party material), written by `bench/run-all.sh`
(*Re-running the results set*) on the shared development host, not the
pinned machine. It was taken on 2026-12-22 between 17:28 and 18:29 AEDT,
under protocol version 5, at commit `29d2c3a78` (clean). The host is an
AMD EPYC 9R14 with 192 CPUs, Amazon Linux 2023.12.20261219 and kernel
`6.12.120-145.220`. Every run was pinned to CPU 8 under the memory cap.
The host was shared with other work: the one-minute load average was
between 45 and 135 at each configuration's start and end. Each file
records the host (`host.note`), so the tracker marks every ratio from
the set † and says where it was measured, and `compare.py --targets`
gives no verdict on it. The numbers are indicative only: in each timed
file between 10 and 19 of the 63 workloads are noisy (spread over 5%).
The set is one protocol version, with the same input fingerprints,
commit and machine (`tests/bench-smoke.sh` checks it; a later edit of
`tests/MANIFEST` leaves the set matched, but makes `compare.py --targets`
report stale fingerprints).

- `gcc-O0.json` to `gcc-O3.json`: `gcc14-gcc` at each level, full runs.
  `gcc-O1.json` is the base of the comparisons.
- `gcc-Os-size.json`: `gcc14-gcc -Os`, sizes only (`--size-only`).
- `clang-O0.json` to `clang-O3.json`: `clang-20 --no-default-config` at
  each level, full runs.
- `lean-cc-O1.json`: this commit's `lean-cc -O1`. It builds, runs and
  checks 56 of the 63 workloads: `embench-md5sum` and `embench-tarfind`;
  `bg-nbody`, `bg-mandelbrot`, `bg-fasta` and `bg-binarytrees`; the seven
  classics timed as they are and the 24 bench-sized ones; and the
  nineteen library workloads. It refuses the other seven workloads
  (CoreMark, `embench-depthconv`, `bg-fannkuchredux`, `bg-spectralnorm`,
  SQLite and the two Lua workloads) and the compile-time experiment, and
  these are recorded as failures.
- `gcc-O0-vs-O1.txt`, `gcc-Os-vs-O1-size.txt` and
  `lean-cc-O1-vs-gcc-O1.txt`: `compare.py` output. The last is run with
  `--targets`, which gives no verdict, as it must for this host.

Against `gcc -O1`, `lean-cc -O1`'s runtime geometric mean over the six
target workloads it compiles is 3.96x, the worst `bg-nbody` at 9.92x. On
the classics timed as they are it runs at 1.71x (`gcdkr`) to 7.77x
(`collatz`), on the bench-sized classics at 1.00x (`times`) to 9.54x
(`digits`; geometric mean 3.19x), and on the libraries at 3.21x
(`bcon-md2`) to 21.4x (`tiny-aes`). The sanity check, `gcc -O0` against
`gcc -O1`: every output check passes under both, the runtime geometric
mean over the targets' suite is 1.79x (13 workloads, worst 3.38x), and
`-O0` compiles `sqlite3.c` in 0.38x the time. `gcc -Os` against `gcc
-O1`: total loadable size 0.92x, object `.text` 0.72x.

The previous set (commit `db0f5e252`, before the bench-sized classics)
and the pinned machine's protocol-5 sample of 2026-12-19 remain in the
repository's history.

## TODO

- **The pinned-machine nightly gate** (PLAN.md, *CI*): the `pinned` job
  (see *Nightly runs*). Once `lean-cc` compiles the workloads, add its
  target-mode run and `compare.py --targets` against the baseline.
- **Per-pass compile time on `sqlite3.c`**, once `sqlite3.c` is inside
  the slices `lean-cc` compiles (collection from `--time-report` is in
  place and tested on a fixture source).
- **CPU isolation.** Pinning uses affinity only; no `isolcpus`, IRQ
  steering or hypervisor-level isolation is configured.
- **More workloads**, if profiling needs them: further permissively
  licensed Embench-IoT workloads as upstream adds them, and more
  Benchmarks Game programs once `lean-cc` handles their features.
