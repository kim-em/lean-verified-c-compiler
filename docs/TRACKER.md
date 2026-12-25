# The software tracker

The software tracker is a public static page on GitHub Pages (ledger
decisions 47 and 48). It shows which standard programs and benchmarks
`lean-cc` compiles, how its compile times compare with gcc's and clang's,
and, from the benchmark protocol's results, how runtime and code size
compare. For everything `lean-cc` refuses, it shows why and what will
unblock it. `lean-cc` has only verified compilation: a program outside the
intake is refused with its reasons (the `[slice.*]`, `[bounds.*]` and
`[names.*]` codes of this repository's intake, and lean-c-frontend's codes
such as `[profile.*]`), and nothing falls back to another compiler.

No other verified C compiler is run, read or shown (decision 47).

The index lists the programs in two tables (Kim, 2026-12-19). *Compiles*
holds those lean-cc `-O1` compiles, with their sample theorems (*Theorems*),
their compile-time ratios and their runtime ratios (*Runtime and code
size*); it has no *Blocked by* column. *Refused* holds the rest, those
refused, ordered by their observed blockers, then those not collected or
failed otherwise (a failed link, an error; a lean-cc link whose last line is a coded driver refusal, the non-PIE guard's `[driver.fn-addr-nopie]`, is a refusal, credited by its code), with the observed refusal
blockers of each (*Unblockers*; a program that failed otherwise has none
there, and its page says what failed); it has no *Theorem*, compile-time or runtime column, so a
program not collected shows no benchmark ratio on the index, only on its
own page.

## Files

| File | Does |
|---|---|
| `scripts/tracker/programs.toml` | the programs: every `bench/run.py` workload (sources, include directories, defines and libraries are taken from `bench/run.py`'s `WORKLOADS`, so the two cannot disagree; the two Lua workloads are one interpreter build; the classics `fib`, `hanoi`, `collatz`, `isqrt`, `gcdkr`, `listsort` and `bytes` are workloads too), the pinned software of milestone 5 (zlib, expat, inih; library sources only, each compiled with `-c`, configured as their own build systems configure them on x86-64 Linux with glibc 2.34: zlib with `-DHAVE_UNISTD_H -D_LARGEFILE64_SOURCE=1`, expat with `scripts/tracker/config/expat/expat_config.h` instead of the release tarball's), the package rows, Lean-emitted C included (*Packages*), and some small classics |
| `scripts/tracker/packages/` | what the package rows need of ours (see *Packages*): stand-in headers, drivers, generation steps, the sqlite3 shell's SQL input and dreadnaut's two scripts, each with the script that writes it (Apache-2.0) |
| `scripts/tracker/classics/*.c` | the classics: hello world and a few small programs of our own (Apache-2.0), among them the only-blocker demos (see *Unblockers*); `NAME.expected` is a demo's expected output, and `wc.input` the word count's standard input |
| `scripts/tracker/tomlsubset.py` | reads the subset of TOML the tables use (Python 3.9 and later; `tomllib` needs 3.11) |
| `scripts/tracker/procgroup.py` | runs a command bounded, in a process group of its own, and kills the whole group and reaps it (the leader, then attempts the rest for up to 60 s) when it is done, times out or is interrupted (Linux): `collect.py`'s generation steps and `tests/tracker_test.py`'s compiler and demo checks |
| `scripts/tracker/unblockers.toml` | what unblocks each refusal reason: a table of *unblockers* (a title, a rough order, a PLAN.md section and milestone, open PRs and issues) and *rules* that map a diagnostic (its code, optionally a regex on its message) to one. The first rule without `also` that fits wins; unless it is marked `alone`, each `also` rule that fits adds its unblocker too, when it is not one already credited, so a diagnostic naming two restricted features with different unblockers needs both (the file's header gives the fields). Update the `prs` and `issues` when PRs open or merge |
| `scripts/tracker/stale_prs.py` | flags each `prs` entry of `unblockers.toml` that is no longer an open PR (merged, closed, or unreadable through `gh pr view`); the tracker workflow runs it in a job of its own (`stale-prs`), which no publishing job needs, as a warning annotation that never stops the page from publishing |
| `scripts/tracker/collect.py` | compiles every program with `lean-cc`, gcc and clang at `-O0`, `-O1`, `-O2`, `-O3` and `-Os` and writes a results file (schema `lvcc-tracker-results/3`; it records, for each of lean-cc's units, whether one of its reasons has a code, and, since version 3, in each row that reached its build, its build and run, `build`, and at the top level `run_reps`, `programs_file`, `inputs_checked`, `inputs`, `verified`, `workloads` and `repo_inputs` (*What the runtimes measure*); the generator reads no other version) |
| `scripts/tracker/generate.py` | writes the static pages from that results file, the benchmark results files and the unblocker table |
| `scripts/tracker/static/` | the stylesheets (see *Look*) |
| `.github/workflows/tracker.yml` | collects, generates and deploys |
| `scripts/tracker/theorems.toml` | the sample theorems (see *Theorems*): for each program with one, its Lean namespace, program module, statement file, statements, the fact in words (`summary`) and proofs |
| `scripts/tracker/theorem-ast.py` | writes each sample theorem's program module (`TrackerTheorems/*/Program.lean`) from lean-cc's AST record, or with `--check` compares it (see *Theorems*) |
| `scripts/tracker/theorem-proofs.py` | checks each statement's shape, world and fact, the math module's purity, and that each proof `theorems.toml` names proves its statement through the fact, with the standard axioms only (see *Theorems*) |
| `scripts/tracker/childenv.py` | the environment each program the tracker's checks launch gets (built from nothing: `PATH`, `HOME`, `LC_ALL=C` and what that program needs), and `bench/fetch.sh --verify-only` run in it, accepted only with its success output for the records named (`collect.py`'s verifications, `theorem-ast.py`'s) |
| `scripts/tracker/theoremrows.py` | the rows of `theorems.toml`, validated once for its three readers (`theorem-ast.py`, `theorem-proofs.py`, `generate.py`) |
| `scripts/tracker/externals.toml` | the external theorems: this repository's statements proved in other repositories, each shown on its programs' pages with a status, current, stale, failed or unchecked (docs/design/EXTERNAL-PROOFS.md) |
| `scripts/tracker/externals-results.json` | at most one check record per external theorem, written by `external-check.py` |
| `scripts/tracker/externalrows.py` | the rows of `externals.toml` and their records, validated once for `scripts/check-axioms.sh`, `external-check.py` and `generate.py`, and the status the page shows |
| `scripts/tracker/external-check.py` | checks one external theorem: that the other repository's lvcc pin is on main and its toolchain the pin's, then builds it at its commit and checks the theorem's exact type, its declarations again in the kernel, and its axioms (`scripts/ExternalProbe.lean`), and the statement's listing (local or opt-in, never on the merge path) |
| `tests/tracker_test.py` | unit tests (run by `tests/run.sh`; the deployment-check tests need `jq`, which CI installs) |
| `tests/externals_test.py` | the external theorems' unit tests, the checker's against local fixture repositories (run by `tests/run.sh`, tracker area) |

## Collecting

```sh
bench/fetch.sh coremark embench-iot benchmarksgame sqlite lua expat zlib inih \
  nauty quake glibc-libm linux-lib lean4-compile-bench b-con-crypto wjcryptlib \
  siphash blake2 monocypher tiny-aes tiny-regex heatshrink jsmn branchless-utf8 sha-2
python3 -I scripts/tracker/collect.py --lean-cc .lake/build/bin/lean-cc --out results.json
python3 -I scripts/tracker/generate.py --results results.json --bench bench/results/*.json --out site
```

`collect.py` first verifies the cached inputs it uses (`bench/fetch.sh
--verify-only`), and removes from its environment the variables that
change a compiler's options behind its command line, as `bench/run.py`
does (`UNSET_ENV`: Clang's `CCC_OVERRIDE_OPTIONS`, and `CL` and `_CL_`,
which Clang reads in its CL mode, as `clang-cl`). Clang is run so
that no configuration file its command does not name can change the
level or dialect: Clang 16 and later with `--no-default-config`, Clang 15
and earlier only under a plain driver name (`clang`, `clang-N`). Its
version is probed the same way (`--no-default-config --version` first,
since a configuration file can change what `--version` prints; the plain
`--version` for a Clang 15 or earlier, which rejects that option), as
`bench/run.py` probes a run's compiler with the run's
`--no-default-config`. A Clang
that cannot be run so (a target-prefixed Clang 15, an unreadable version)
is not used, and the page says why; nor is a Clang whose driver name
selects another of its modes (`clang-cl`, whose CL mode ignores `-std=`
and `-O3` and reads `-O1` as CL's optimise-for-size, `clang++`,
`clang-cpp`): the name must be `clang`,
maybe target-prefixed and versioned (`CLANG_GCC_MODE_NAME`). Then it compiles each source of each program separately
with `-c`, with each compiler at each level, and times it (`--reps N`
keeps the fastest of N; the default is 1). A program *compiles* with
`lean-cc` when every unit compiles and, for programs that link (the
benchmarks, the classics and the package rows with `link`), the link succeeds: it exits 0, writes
the executable and, for `lean-cc`, reports no failure (a panic) on the way. A classic, or a package row with `run`, is also run (with
its `args` and `stdin` file, if any) at every level, and its standard output and exit
status are compared with gcc `-O1`'s (gcc `-O1` runs first; a run's own
failure comes first: one that times out is `timeout`, one killed
by a signal `crashed`, and one whose executable cannot be started
`not started`, whatever gcc's run did: none is ever a reference or a match, or timed; and
only a gcc `-O1` run that exits 0 is a reference, every row that runs
exiting 0 on success: one that exits with another status is shown as `exit
status N`, and the other runs that complete then have `no reference`). A run whose output
and exit status both match is then
timed `--run-reps` more times (default 5; the checked run is the
warm-up), each timed run's output and status checked again, and the
median wall-clock time is recorded with the samples (none, and why, if a
timed run differs, crashes, times out or cannot be started; if that happens to gcc `-O1`'s timed
runs, its output is `unstable` and is no reference). The program page shows each level's
verdict where there is no time.
These *host runtimes* are measured on the collection host (a GitHub
runner, or a local machine), not under the benchmark protocol: they are
indicative only, and the page labels them so. The index shows lean-cc
`-O1`'s against gcc `-O1` and clang `-O1`, and each program page all
levels. Two classics, `fib` and `hanoi`, are also `bench/run.py`
workloads (`docs/BENCHMARKS.md`; outside the targets' suite), so their
rows name the workload (`bench`) and take its build, `FIB_MAX` and
`DISCS` included, from `bench/run.py`, and are still run and checked as
classics (`run`); their inputs are sized for runs of about 0.5 s at gcc
`-O1` on the pinned machine, so they also get protocol runtimes and code
sizes (*Runtime and code size*). Five more, `collatz`, `isqrt`, `gcdkr`,
`listsort` and `bytes`, are workloads as they are, unsized (the
compiling classics whose run takes over 1 ms at gcc `-O1`; the others
run for about a process's start-up, docs/BENCHMARKS.md, *Classics*).
The other compiling classics (`trace-va` and 23 more) keep their own
build, output and theorem, and name a **bench-sized** workload
(`bench_sized` in `programs.toml`): a build of the same source with the
defines of its size or repeat parameter (or, for `wc`, its input
repeated), docs/BENCHMARKS.md, *Classics*. The index shows that
workload's runtime ratios with the row, and the program page its runtime
and size ratios, labelled with what sizes it (for example
`bench-sized: -DSIEVE_N=12000000`), since they are of that build, not of
the row's; a ratio from files that record another build (or, for a
runtime, other arguments) than the current table's is labelled as such,
without the table's sizing, and a runtime of another standard input
than the table's is not compared. The workload is shown only with a
collected row of its own source (the row's recorded unit). The theorem,
if any, is the row's own build's. It is a data error (`generate.py`
exits 1 and writes no page) when a `bench_sized` name is one
`bench/run.py` does not have, is named twice or by two rows, is a
workload of another source, or is the row's own build and run; or when
the row also has the key `bench`, or its build is not its one source
alone.
Each of `fib` and `hanoi` rejects a value outside its range with `_Static_assert`: the override is
macro-replaced once (as a macro argument, C17 6.10.3.1), checked as a C
constant expression in its own type (not with `#if`, whose signed and
unsigned integers act as `intmax_t` and `uintmax_t`, C17 6.10.1p4), and
only then made the `int` enumerator the program uses. An override must
itself be a C17 integer constant expression (6.6p6): GCC and Clang also
accept some that are not, such as `((1.0 + 2.0) == 3.0 ? 1 : 0)`, which
lean-cc rightly rejects, so such an override would show as a lean-cc
refusal of the classic.
Every compiler gets `-std=gnu17`, lean-cc's default dialect, which pins
the language whatever a compiler's own default is (GCC 15 and later
default to GNU C23); so does the host compiler that builds the
`linux-lib` row's CRC table generator (`gen-crc32table.sh`).
Options: `--gcc` (default `gcc`; CI uses Ubuntu's `gcc-11` package, a GCC
11 reference for compile times, not the protocol's pinned baseline GCC 14.2.1;
a compiler given by a path is resolved against the caller's directory),
`--clang auto|none|PATH` (`auto`, the default, uses `clang` on `PATH` if
any; without one the collection has no clang measurements, and the page says that clang was
unavailable during collection; the benchmark ratios against clang come from the `--bench` files
(*Benchmark results*), not from the collector),
`--levels`, `--only a,b`.

A unit is *refused* when lean-cc exits with status 1, the last line of
its output is one of the driver's rejections (a summary such as
`outside the slice (N reasons above)`, or one of its own rejection
lines; one that a newline in a `#line` name splits over lines is put
back together first, from the lines as written (over any number of
lines, blank ones too), if no line in between starts another `lean-cc: `
line or shows a failure, except after the opening of the folded
constant's refusal (`a constant expression overflows (C11 6.6p4) at `,
which names its position after its known text): there every line up to
its ending is the name's, whatever it holds; and except after a
`lean-cc: ` line that is incomplete (no rejection, diagnostic or failure:
perhaps the start of a name, `lean-cc: chapter` of
`chapter\nlean-cc: part.c`), which runs on across `lean-cc: ` lines to
one of the driver's located refusals (whose name is the presumed one),
but not to a summary or a file-only refusal (which name the unit as
given), so that a separate message such as
`lean-cc: DEPENDENCIES_OUTPUT is set` stays separate. When that
refusal's last line does not begin `lean-cc: ` (the driver begins every
line it writes so, so the line can only continue a name), the lines
after the record's last `lean-cc: ` line are the name's even if they look
like a failure (`chapter\nPANIC: filename\nexample.c`); a failure
before that line, such as a real panic, is not. So a name with a
failure-shaped line before a line that begins `lean-cc: `
(`chapter\nPANIC: filename\nlean-cc: part.c`) makes the unit an error:
its output is exactly that of a real panic between two of the driver's
messages, and the tracker reads it as the failure, not as a refusal. A
`lean-cc: ` line that ends like one of the located refusals (`(as of
sizeof), which is discarded [driver.folded-rem]`, `as another integer
object's) [driver.bool-init]`) but has no located start is not a refusal of
its own but the start of a name (`part (as of sizeof), which is discarded
[driver.folded-rem]\nlean-cc: other.c`), and is
read as an incomplete line. Nor is a rejection with no located start
that does not name the unit as `lean-cc` was given it: the driver's
summaries and file-only refusals all begin `lean-cc: UNIT: ` on one line,
so `lean-cc: chapter: rejected by lean-c-frontend` before a located
refusal is the start of that refusal's name. And a rendered diagnostic's line may be a name's first part too: when
the located refusal's last line does not begin `lean-cc: `, the record
runs on from it as from an incomplete line
(`report.c:2:3: note: section\nPANIC: label\nfile.c`). A line that looks like a coded failure (`a: error: b [cpp.failed]`) is
a name's fragment, too, before a located refusal: lean-cc makes those
refusals only once the frontend has accepted the unit, and a frontend or
intake error ends its output, so a real one cannot come before them. A
panic or a driver bug message stays a failure (settled ruling 11). Every record's end
is found in constant time from tables of the lines, so the joining is
linear in the output. Here `collect.py` is more
lenient than `scripts/codegen-baseline.sh`, which reads lines one at a
time), and no line shows a failure. Failures are looked for in the
lines so put back together, so a fragment of a name in a refusal is not
one. The two are told apart as
`scripts/codegen-baseline.sh` tells them apart (its `bug` and `rejected`
patterns, which `collect.py`'s `BUG` and `REJECTED` follow, and its
check that a missing include, `[cpp.include-not-found]`, is a failure,
which `BUG` includes): a bug
report, a failure of the host preprocessor or a probe, a missing include,
an implementation limit (C17 5.2.4.1), or a Lean panic or uncaught
exception (Lean's formats in full, `PANIC at [DECL ]MODULE:LINE:COL: ` and
`uncaught exception: `, and the runtime's own, `INTERNAL PANIC: `,
`PANIC: ` and its bounds checks' whole lines `Error: index out of bounds`
and ``Error: invalid `String.Pos` at `String.get!` ``, after which it
returns a default value and lean-cc may still exit 0: these
`scripts/codegen-baseline.sh` does not yet recognise; a rendered
diagnostic whose file name begins so,
or a fragment of one split over lines by a newline in a `#line` name, is
not one, unless the fragment itself has the full format, as
`uncaught exception: x.c` does: such a line cannot be told from a real
exception, and is counted as one),
in any of the `--reps` attempts and whatever lean-cc's exit status, makes
the unit an *error*, and so does any other failure. Uncoded failure lines
are kept ahead of the cap on other messages (20). Messages are kept
for `lean-cc -O1` only (the diagnostic level): an error's coded
diagnostics at `-O1` are listed on its page, under *Diagnostics*, the
failures first and marked, so the display limit (50) never hides the
cause; an error at another level shows its status only. An error is shown as
such on the page, with its messages, and adds nothing to the refusal and
unblocker tables. The driver's own refusals that say the unit is
outside the verified subset end in their code (`[driver.overflow]`,
`[driver.folded-rem]`, `[driver.visibility]` and the like:
`Driver/Refusal.lean`, `DRIVER_REFUSAL_CODES` in collect.py), and a refused option
(`-fwrapv`, say) is recorded as `driver.option`. The driver's summary
lines (`outside the slice (1 reason above)`, `rejected by
lean-c-frontend`) follow the reasons they sum up and are not recorded.
Any other `lean-cc: ` line is an other error; a unit that fails with one
as its last line (a refusal without a code, such as a C99 unit's
`<threads.h>`) makes its row an error (`driver.refusal`, the
collector's code for a rejection line without one, is a fallback that
none reaches). A classic whose run times out is `timeout`, never `same`.

The refusal reasons are `lean-cc`'s diagnostics at `-O1` (lines
`FILE:LINE:COL: error: MESSAGE [CODE]`, or without a location `error:
MESSAGE [CODE]` and the frontend's `lean-cfront: error: MESSAGE [CODE]`),
and the driver's own coded refusals (`lean-cc: FILE[:LINE:COL]: MESSAGE
[driver.CODE]`), and a refused option as `driver.option` (`-fwrapv`,
say).
A diagnostic that recurs (a header's, in every unit that includes it) is
listed once and counted once per distinct unit. Locations are shown
relative to the program's `tests/MANIFEST` record (to its configured
source root within the record, so `glibc-libm/s_floor.c`), to this
repository, or, for any file under the row's generation directory (a
Lean row's emitted C, Linux's generated `crc32table.h`), as
`generated/FILE`;
system paths (`/usr/include/`, `/usr/lib/gcc/`) keep their path, and any other path, also inside a
message (quoted paths with spaces too, and a missing include's unquoted
path with spaces or colons, up to its `: No such file or directory`), is reduced to its file name, so no host path is published. The
driver's summary lines (`outside the slice (N reasons above)`, `rejected
by lean-c-frontend`, and the C17 6.8.5p3 one) are dropped; up to 20 other messages without a code are kept, failures first. The frontend and the intake check each
translation unit in stages, so each unit shows only the reasons of its
own first refusing stage; a program's reasons are its units' (one unit's
frontend reasons and another's intake reasons together).

Compile times are measured where the workflow runs (a hosted runner),
not on the pinned machine. They are indicative only, unlike the
protocol's compile-time measurement (`docs/BENCHMARKS.md`, *Compile
time*).

## Runtime and code size

These come from `bench/run.py` results files (`docs/BENCHMARKS.md`), given
with `--bench`. Each file is keyed by its compiler (`lean-cc`, `gcc`,
`clang`: from the version banner `cc_version` when it names one, else
from the driver's name `cc`, if that names exactly one) and its `-O` level. A timed file
gives runtimes and sizes, and a `--size-only` file gives sizes only. The
program page shows `lean-cc -O1`'s median against each baseline level
from `-O0` to `-O3` (a timed `-Os` baseline's median is shown, but not
compared: the committed `-Os` baseline is size-only), and its total loadable size (`exe.load_memsz`) against gcc `-O1` and
`-Os`; the index shows only its median against gcc `-O1` and clang `-O1`,
so that the programs table fits the page without sideways scrolling at
1280 px and wider (settled ruling 12). A
ratio is shown only between two files of the same protocol version, the
same inputs (`protocol.inputs`), the same flags apart from the `-O` level,
and the same build of the workload (`build_id`), with the same recorded OS
and C library release; a runtime ratio also needs both files in target
mode, the workload's same arguments, and the same recorded host (machine
identity, CPU, kernel, pinned CPU). A field that is not recorded matches
nothing. A file whose optimisation mode is not one of the page's levels
(`-Og`, `-Oz`, `-Ofast`) is ignored; the mode is the last `-O` option of
`cflags` (none is `-O0`, and `-O` is `-O1`). A file gets a level only if
its flags pass the allowlist below (see "Optimisation levels").
Each workload's metric is read from the last file given that attempted it, chosen separately for each metric: for
a runtime, the last timed file; for a size, the last file of either kind
(a `--size-only` file has no runtimes, so it never replaces a timed
file's runtime). So partial runs (`bench/run.py --workloads`) combine;
when the chosen file records the workload as failed, that metric has no
measurement (an older success does not stand in for it). A file whose
compiler command has arguments (`cc_argv`, from `--cc 'gcc -f...'`) is
ignored entirely, since those flags are not in `cflags` (stricter than
`compare.py`, which still compares such a file informally and only
withholds the protocol verdict of `--targets`). Both files must
record `cflags` and `ldflags` (a missing list is not an empty one).

### Optimisation levels

The level is read from the recorded flags only, and fails closed: a file
gets an `-O` label only if every argument of its `cflags` and `ldflags`
is on this allowlist, each a single argument (no option takes the next
as an operand, except `-o`):

- the plain levels `-O`, `-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz`, `-Og`,
  `-Ofast` (in `cflags` only; an `-O` in `ldflags` means no label);
- `-I`, `-D`, `-U`, `-L` and `-l`, joined to their value (`-Iinc`,
  `-DN=10`, `-lm`; not `-lazy_...`, which Clang reads as `-lazy_library`
  or `-lazy_framework`, options that take the next argument), and `-std=`;
- warning options: `-W` and `-W` followed by a name (`-Wall`,
  `-Werror=format`), which has no `,` (so not `-Wp,`, `-Wa,`, `-Wl,`),
  and `-w`, `-pedantic`, `-pedantic-errors`;
- `-o FILE`, `-c`, `-g`, `-g0` to `-g3`;
- `-march=`, `-mtune=`, `-mcpu=`;
- `-static`, `-pie`, `-no-pie`, `-pipe`;
- `--no-default-config`, which a Clang 16 or later file must have to get
  a label at all: without it, Clang may load a configuration file the
  command does not name (`clang.cfg`, `<triple>-clang.cfg`), whose
  options, an `-O` among them, are not recorded. Clang 15 and earlier
  reject the option, and load such a file only for a target-prefixed
  driver name, so a Clang 15 file is labelled only if its driver is
  plain `clang` or `clang-N` (the driver it ran, `cc_argv`, not the
  shell-quoted `--cc` string); a Clang file whose `cc_version` gives no
  version is not labelled, nor is one whose driver name selects another
  of Clang's modes (`clang-cl`, `clang++`: `CLANG_GCC_MODE_NAME`, as in
  `collect.py`). A file that does not record its `cflags` and `ldflags`
  (lists, possibly empty) is not labelled. A Clang file is labelled only if `bench/run.py`
  cleared every variable of its `UNSET_ENV` before running it
  (`protocol.unset_env`): `CCC_OVERRIDE_OPTIONS`, which can rewrite the
  recorded flags (`-O0` to `-O3`), and CL mode's `CL` and `_CL_`, which
  add options before and after them (and may select another driver mode
  and level). A file from before `CL` and `_CL_` were cleared is not
  labelled. The option is not counted as a flag
  difference between Clang and the other compilers, in `cflags` or
  `ldflags`. (GCC's installed specs are taken
  as they are: a specs file that adds an `-O` would go unnoticed.)

A value (of `-I`, `-D`, `-U`, `-L`, `-l`, `-std=`, `-m...=`, or `-o`'s
FILE) is letters, digits and `_./+=-`, and does not begin with `-`. Any
other argument means no label, whatever a compiler would make of it:
every forwarding option (`-Wp,`, `-Wa,`, `-Wl,`, `-Xpreprocessor`,
`-Xassembler`, `-Xlinker`, `-Xclang`, `-Xarch_*`), every response or
option file (`@FILE`, `--config`), long spellings (`--optimize`), options
given with a separate operand (`-I inc`), and any option the list does
not name. Such a file is not read at all
(`scripts/tracker/generate.py`, `ALLOWED_FLAGS`).

`protocol.inputs` includes the sha256 of `tests/MANIFEST`, and of each
repository-owned workload input (`bench/run.py`, `REPO_INPUTS`); a pair
is compared only if both files record both as SHA-256 digests (64 hex
digits; a placeholder such as `unknown` is no fingerprint), with a
fingerprint of every repository input the workload reads (its repository
sources and arguments, the inputs in its repository include directories
and the headers beside its repository sources; every input
`bench/run.py` lists for a workload it does not have; else "inputs not
recorded"; a file whose flags add an include or library search path is
not compared at all), with the same manifest and the same
fingerprints of those inputs (the page names those that differ); the
fingerprints of repository inputs the workload does not read are not
compared. So any change
to the manifest separates new results from the baselines measured before
it: the baselines (`bench/results/`) and the `lean-cc` results must be
measured as a matched set, with the same manifest. Program pages list the
pairs that were not compared, and why (including which side has no
measurement, or whose latest attempt failed). A pair that does
not match shows no ratio, and each program page lists the files it read
(by file name), with their mode and host, and with where they come from
(*Benchmark results*). A target-mode median is a
protocol measurement, valid as far as its run met the protocol's
conditions (`docs/BENCHMARKS.md`; the page checks only the idle rule's
recorded load averages, a host recorded as not the pinned machine, and
each workload's spread, *Benchmark results*); a median
from a smoke-mode (or unrecorded-mode) file is labelled so next to its
value, and the index never uses it in a ratio. The host runtimes above are not a substitute for either. The index's runtime columns, and the
program pages' ratios, appear once a `lean-cc` results file is given;
until then the index says so and the program pages show the baselines.

### Benchmark results

The `--bench` files are the committed results (`bench/results/*.json`,
docs/BENCHMARKS.md, *Sample results*), measured by `bench/run-all.sh`
(docs/BENCHMARKS.md, *Re-running the results set*); a workload is read
from the last file given that has it (a row's own workload, `bench`, or
else its bench-sized one, `bench_sized`). A results file records its commit
(`source`, bench/run.py), and the page shows it beside every file it
compares, with the file's date: the index lists the files its runtime
columns read. A file whose recorded load averages break the protocol's
idle rule (docs/BENCHMARKS.md, *Quiet host*), or that records its host
as not the pinned machine (`host.note`, which `bench/run-all.sh` sets on
the shared development host), is said to be not protocol-grade there,
and each runtime ratio it gives, on the index and on the program page,
is marked † (and, for a host note, each size ratio too: a size does not
depend on the host's load, but is not a pinned-machine measurement), as is every runtime ratio from a file with a noisy workload
(a spread over 5%; a protocol-grade result has none, docs/BENCHMARKS.md,
*Variance*), the noisy workloads named in the mark's title (a workload
whose spread is not recorded is named too), and every runtime or size
ratio from a file that does not record GCC's search-path variables
removed (`protocol.unset_env`, docs/BENCHMARKS.md). These are the only
conditions of the protocol the tracker checks (`bench/compare.py
--targets` checks the rest); a file given to `generate.py --bench` by
hand is graded on them alone. A Lua runtime is compared only when both
files record Lua's startup variables removed (below).

## What the runtimes measure

Every runtime number on the page leads to an account of what was timed.
Each runtime ratio on the index (the *host runtime* and the benchmark
protocol's *runtime* columns) links to its program page's section on it,
and both column headings link to the index's section *What the runtimes
measure*, which says in a few sentences what each column times and links
`collect.py`, the programs file, `bench/run.py`, `docs/BENCHMARKS.md` and
the repository's own benchmark inputs (`bench/embench/`, `bench/lua/`,
`bench/libs/`, the classics), at the revision the results were collected at (the
results' `commit`), where the collection checked them (see below).

On a program page, *What the host runtimes measure* (for a row that runs)
gives the sources, each linked at the revision measured (see below); the include
directories; the generation step, if any, with the record files it reads
(`gen_inputs`), its working directory (the repository's), its `ROOT`
argument (the row's `root`, `gen_root`) and its `CC` (the collection's
gcc); the defines (`fib`'s `-DFIB_MAX=...`, from `bench/run.py`,
and the like); the compile and link commands and each compiler's version;
the run's arguments, standard input file, other data files (`inputs`) and
the variables it unsets; and what is timed: the whole process, from its
launch to its exit (wall clock around Python's `subprocess.run`, its
standard output and error read through pipes), as one checked run (the warm-up), then up to `run_reps`
timed runs, each checked again, and the median of all of them (timing stops at the first that
fails, and then no time is shown; with `--run-reps 0`,
that nothing was timed). Commands are shown as a shell would need them:
each real argument quoted where it has to be, placeholders (`CC`,
`LEVEL`, `UNIT`, `-IDIR` for each include directory, ...) as they are. A library with no
`main` is run through a driver of ours: a library workload's
(`bench`, `bench/libs/`), whose calls `generate.py` describes, or one in
`repo_srcs`, whose row says what it calls and how many times
(`driver_calls`, which every such row must have; `collect.py` refuses
one without it). The page links the driver and says what it calls. These
come from the results file: `collect.py` records the build and run of
each row that reached its build (`build`; a row with missing inputs or a
failed generation step has none) with no host path (files as this
repository's paths, a record's paths or `generated/` names; arguments,
the generation step's link arguments included, redacted as a refused
option's are, a toolchain file by its base name), the timed runs per row
(`run_reps`), the programs file's path in the repository
(`programs_file`; null for a `--programs` file elsewhere, which is not
linked), whether `bench/fetch.sh` checked the rows' cached inputs
(`inputs_checked`: false with `--no-verify`, when no row has a record's
files, or when they no longer verify against the same manifest after the
builds; the page then says the files linked are the pinned ones, not
confirmed to be the ones built), `bench/run.py`'s input fingerprints (null for a file that could
not be read; the collection stops if the manifest changed while the
cache was checked against it), workload table and
repository inputs at the revision (`inputs`, `workloads`, `repo_inputs`),
and the repository paths the collection checked its checkout had as at
the revision, as `git status` compares them (`verified`): each is in the commit and `git status` shows
nothing under it (modified, staged, untracked or ignored), with `HEAD`
still the commit. A row's own paths (its build's `verified`: its files,
`collect.py`, the programs file, and `bench/run.py` for a workload's
build) are checked before its generation step and builds and again after
them, and the programs file (by its real path, the one read) and
`bench/run.py` also before they are read (and `collect.py` at its
start); the paths every page links (`collect.py`, the programs file,
`bench/run.py`, `docs/BENCHMARKS.md`, `bench/expected.tsv`, the workload
table's repository files and directories) at the start and the end of the
collection. Arguments, defines and link arguments are published as
given, except an absolute path operand whose first component is a
directory of the host (a generated archive in a generation step's link
arguments, or a host path given in a row; a slash in literal text such as
`-DN=(100 /20)` is kept; the build lists the arguments so shortened,
`redacted`, and the page says they are not runnable as shown), shown
as its `generated/`, record or repository path, or its base name (a
system path, such as a toolchain archive or `/usr/include/...`, by its
base name too). An include directory of a record is shown with the
headers the record fetches under it, each linked; one of a GitHub archive
as its tree page; one of another archive by its path in the archive (its
headers not listed). An external generation script is shown as `SCRIPT`,
named beside the command. Only a checked path is linked at the revision; any other
repository path is named, with why it is not linked. Third-party files
are linked by the manifest instead (below). A row with host
runtimes but no `build`, or results with host runtimes but no `run_reps`
or `inputs`, is a data error. The program page's own runtime numbers
(each host median, each protocol median and runtime ratio) link to these
sections too.

For a benchmark workload, *What the protocol runtimes measure* gives
the `bench/run.py` recipe the collection loaded for it (from
`workloads`; attributed to the revision only when the collection checked
`bench/run.py`), in the modes of the results files shown (both modes for a
file whose mode is not recorded; a mode's build and run once, or once
per mode where the modes differ): the build (sources, include
directories and the repository files in them, defines, libraries) and
the run (arguments, files given as arguments, such as the Lua scripts,
the untimed reference run and its reference file, and the validation run,
whose defines the results files do not record); what a harness of ours
that is the workload's `main` calls (`bench/embench/harness.c`); and, for each results
file shown, the compiler, `CFLAGS` and `LDFLAGS`, the metric, the median
of how many timed runs after how many warm-ups, the mode, the protocol
version and the pinned CPU (or that it was not pinned, or that the file
does not say), with links to `docs/BENCHMARKS.md` and `bench/run.py`.
The results files record no revision, so the page checks them against
the collection's: when every file's `build_id` (which covers the
sources, include directories, defines and libraries, but not whether
CoreMark's `FLAGS_STR` is given), arguments, untimed runs' arguments and
reference files, and SHA-256 fingerprints of the workload's repository
inputs (its mode's own) are those of its mode's recipe, and the
collection checked those inputs and `bench/run.py` (`verified`), it says
so, and that those fingerprinted repository files (named; none for a
workload with only third-party sources) are the ones measured, and
otherwise names each discrepancy, with what the file recorded (a file
of unrecorded mode is checked against no recipe). The protocol times
from a run's launch to its `wait4`, its standard output and error going
to files. Evidence a results file does not record (a build id,
arguments, a fingerprint, the manifest's) is said to be missing, not
taken for a difference; the median is of the file's recorded samples
(the value shown is the recorded median, whatever `statistic` says; the
number of runs given by the samples, and any disagreement with, or
absence of, its recorded `reps`; a
missing or negative `warmup` is said to be so); for a workload whose
expected value it recorded (`check: recorded`), that the value was taken
from the first run of the measured recipe, which passed the other output checks, and
the later runs had to match it; for the Lua workloads, that bench/run.py
removes the startup code variables `LUA_INIT_5_4` and `LUA_INIT` and
records that (`protocol.unset_env`), a file that does not record it may
have run such code, and its Lua runtimes are not compared; a fingerprint
that is not a SHA-256 counts as missing; and include directories or headers its
CFLAGS add are named, as the fingerprints do not cover them. `bench/expected.tsv`, which the runs' outputs are checked
against for the warm-up and timed runs (all but a first run of the
measured recipe that supplied a missing value; an untimed reference or
validation run is checked as its page says), is not fingerprinted, so the page links the collection
revision's and says so. The third-party files are pinned by
`tests/MANIFEST`, which the results files fingerprint whole: the page
says they are the ones measured only when every file's manifest
fingerprint is the collection's and nothing else differs; that a file was
measured with another manifest, whose pins may differ, when its
fingerprint differs from the collection's; and that its pins are not known
when it records none. When the collection itself recorded no manifest
fingerprint, the page says this checkout's manifest cannot be matched to
it, rather than that it differs.

A repository file is linked as its GitHub page at the results' revision.
A record's file is linked from its `tests/MANIFEST` record: a fetched
file at its URL (a GitHub or GitLab raw URL as its page at the pinned
commit), a file of a GitHub archive as its page at the archive's commit
or tag, and a file of another archive as its path in the archive, linked
to the archive's URL (each path URL-encoded). The manifest is read, as
`bench/fetch.sh` reads it, from the checkout
`generate.py` runs in, and only when its SHA-256 is the one the
collection recorded (`inputs`); otherwise the record files are named but
not linked.

## Packages

Besides the benchmarks, the milestone 5 software and the classics, the
tracker compiles some packages:

| Row | Record | What |
|---|---|---|
| `nauty-geng` | `[nauty]` | nauty's graph generator, run as `geng -cq 9`; every unit is compiled with `-DMAXN=WORDSIZE -DWORDSIZE=32`, which the release's `makefile.basic` (and `makefile.in`, its configure template) gives all but `gtools.c` and `schreier.c` (built with `-DWORDSIZE=32` alone) and `naurng.c` (built with neither) (a deliberate difference: one set of flags per row) |
| `nauty-dreadnaut` | `[nauty]` | nauty's sparse graph isomorphism: the release's `dreadnaut`, its units those the link command of `makefile.basic` and `makefile.in` names (`dreadnaut.c` with `traces.c`, `naututil.c`, `nautinv.c`, `gtools.c` and the nauty objects `nauty.c`, `nautil.c`, `nausparse.c`, `naugraph.c`, `schreier.c` and `naurng.c`), each built with no defines, as there. It reads `scripts/tracker/packages/nauty/dreadnaut-sparse.dre`, written by `dreadnaut-sparse.py` beside it, which tests isomorphism of 6-regular graphs on 512 vertices (the 8 × 8 × 8 torus, the same torus relabelled, and a twisted torus, which is not isomorphic to it) twice: in dreadnaut's sparse mode (`As`: nauty on the sparse representation, `nausparse.c`) and with Traces (`At`, `traces.c`). Each canonical labelling is computed 200 times (`M=200`, so that the run is long enough to time), and its statistics, which include the CPU time, go to `/dev/null`; what is printed (the orbits, the canonical graph's hash and the comparisons) is fixed by the graphs, though dreadnaut seeds its random numbers (which Traces uses) from the clock |
| `nauty-dreadnaut-dense` | `[nauty]` | nauty's dense graph isomorphism: the same build of `dreadnaut` as `nauty-dreadnaut` (the release builds one `dreadnaut` for all its modes), reading `scripts/tracker/packages/nauty/dreadnaut-dense.dre`, written by `dreadnaut-dense.py` beside it, in dreadnaut's dense mode (`An`: nauty on packed-set graphs, `nauty.c` with `naugraph.c`). It tests isomorphism of strongly regular graphs, read as graph6, in two families of three with equal parameters: the Paley graph on GF(121), the same graph relabelled, and the Peisert graph on GF(121), which is not isomorphic to it (all (121, 60, 29, 30)); and the 4 × 4 rook's graph, the same graph relabelled, and the Shrikhande graph, which is not isomorphic to it (all (16, 6, 2, 2)). The graphs are within the default build's limits (no defines: `MAXN` 0, so its arrays are allocated to fit, and 121 vertices is a few setwords). Each canonical labelling is computed 400 times (`M=400`), and its statistics, which include the CPU time, go to `/dev/null`; what is printed (the orbits, the canonical graph's hash and the comparisons) is fixed by the graphs |
| `nauty-dreadnaut-dense-w64` | `[nauty]` | `nauty-dreadnaut-dense`'s units and script, every unit compiled with `-DWORDSIZE=64 -DHAVE_HWLZCNT=0 -DHAVE_HWPOPCNT=0` (the release's configured `nauty.h` defaults to `WORDSIZE` 32; the two `HAVE_` defines only repeat its own defaults) and no `MAXN`, so `MAXN` is 0 and the arrays are allocated to fit. At `WORDSIZE` 64 a row of the 121-vertex graphs is two setwords (m = 2), so nauty refines them with `refine`, not `refine1` (m = 1 only): the build of nauty's dense canonical labelling on graphs of more than 64 vertices |
| `quake` | `[quake]` | WinQuake with its null drivers, compiled with `-fcommon` and linked, not run (there is no game data, so it would stop at startup). Its headers make tentative definitions (C17 6.9.2) of variables in several units, more than the one external definition C17 6.9p5 allows, so it links only with `-fcommon`, which merges them as common symbols (the extension of C17 J.5.11): gcc and clang, the reference compilers, link it so. lean-cc accepts the option since Q7 PR 5 (`docs/DRIVER.md`; docs/C-SEMANTICS.md, *Common symbols*), which removed its refusal, the row's former blocker, so its units now reach the frontend and the intake, whose refusals the row shows; the `common` unblocker now covers only a common definition of a `const` type (`slice.const-common`). The driver's refusal of an option (`lean-cc: '-fwrapv' is not supported: ...`) as a unit's last line counts as a refusal, with the code `driver.option`, when it names one of the unit's arguments as written; a row of `programs.toml` therefore gives each option in the spelling lean-cc quotes (joined, `-DN`, `--sysroot=V`, `-Wp,X`), and the collector refuses an alias or an option with a separate operand, which the driver rewrites before quoting (`collect.py`, `REWRITTEN_OPTIONS`). The row also goes beyond C17's portable hosted programs apart from `-fcommon`: `WinQuake/sys_null.c` defines `void main (int argc, char **argv)`, which is not one of the forms of C17 5.1.2.2.1p1, only possibly "some other implementation-defined manner", which gcc and clang do not document it as; they accept it in the GNU C17 mode the row is built in (as an extension, which a strict, pedantic build diagnoses), and the row is linked, not run. `WinQuake/view.c` also declares `extern int in_forward, in_forward2, in_back;`, which it never uses, while `cl_input.c` defines `in_forward` and `in_back` as `kbutton_t`, a structure: two declarations of one object with incompatible types, undefined by C17 6.2.7p2 and refused by lean-cc's linked-image check, so the row compiles `view.c` through `scripts/tracker/packages/quake/view-unit.c`, which renames the three by macros. Its startup would also go beyond C17 before it looked for game data: `COM_Init` (`WinQuake/common.c`) tests the byte order by reading a declared `byte swaptest[2]` through a `short` lvalue (`*(short *)swaptest`), which C17 6.5p7 leaves undefined, and the conversion assumes the array is suitably aligned for `short` (6.3.2.3p7); the row does not run, so this is not exercised. `WinQuake/net_main.c` also calls its poll procedures through `void (*procedure)()` as `pp->procedure(pp->arg)`, passing one argument to the ones defined `(void)`, which C17 6.5.2.2p6 leaves undefined. In this build those are `Slist_Send` and `Slist_Poll` (the `slist` command); under the drivers the row does not compile, they are also `Test_Poll` and `Test2_Poll` (`net_dgrm.c`, the `test` and `test2` commands) and `IPX_PollProcedure` (`net_ipx.c`). The compiler's guarantee for a safe source program (`Correctness.lean`'s safe-program corollary) therefore does not cover a run reaching such a call |
| `glibc-libm` | `[glibc-libm]` | glibc's double-precision floor, ceil, trunc, round, rint, fabs and copysign, with stand-ins for two of glibc's internal headers and a driver that prints every result's bits. The row is for an x86-64 glibc host: its `double` is IEEE 754 binary64 (C17 Annex F, which C17 does not require) with the size and byte order of `uint64_t` (both are 8 bytes: the driver's `bits` copies `sizeof (uint64_t)` bytes out of a `double` and its `from_bits` `sizeof (double)` bytes out of a `uint64_t`, and the stand-in `math_private.h` copies 8 each way; with a larger `double`, `from_bits` would read past the `uint64_t` and the other copies would see part of the `double`, and on another layout the bit patterns would not encode the values the driver names), and its `<math.h>` is glibc's, which declares the `__floor`, `__rint` and like entry points the driver calls. `rint` is checked in the default floating-point environment only (round to nearest; nothing changes the rounding mode), and the inputs include signed zeros, subnormals, the infinities and a quiet NaN, for `copysign` too |
| `sqlite3-shell` | `[sqlite]` | the sqlite3 shell (`shell.c` with `sqlite3.c`, `-DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION`), run as `sqlite3 -noinit :memory:` (no startup file) reading `scripts/tracker/packages/sqlite3-shell.sql` |
| `linux-lib` | `[linux-lib]` | Linux's `lib/sort.c`, `lib/list_sort.c`, `lib/crc32.c` and `lib/zlib_inflate/`, freestanding of the kernel, with stand-ins for the kernel headers they include and a driver, compiled with `-fno-strict-aliasing` as the kernel is (`inffast.c` copies within its byte output buffer through `unsigned short` lvalues; `crc32.c`'s word loads read the driver's CRC inputs, byte views of declared `u32` arrays, through `u32` lvalues, which C17 6.5p7 allows). The row goes beyond C17 where the kernel's code assumes its targets allow it: `inffast.c` converts an odd address to `unsigned short *` (undefined by C17 6.3.2.3p7) before taking its bytewise path, and `crc32.c`'s tail loop converts a pointer to the next `u32` to `u8 *`, steps one byte back from it (`(u8 *)(b + 1) - 1`) and then walks forward through up to seven tail bytes (this build's 64-bit table loop, `CRC_LE_BITS` 64, takes eight bytes a step, so the driver's aligned 10,007-byte input leaves seven), past the bytes of the `u32` the pointer came from. That is undefined only on the narrow reading of C17 6.3.2.3p7 and 6.5.6p8 that bounds a converted element pointer by that element; this repository's semantics bounds it by the whole object (`docs/C-SEMANTICS.md`, `char_view_whole_array`), and every such address is inside the driver's declared `u32` array, so the tail is defined there (the driver's guard words keep the `u32` pointers in bounds too). On both sides of that copy, `inffast.c` advances an `unsigned short *` over a byte buffer, here a byte view of the driver's `u32` array: the destination (`*sout++`) and, in the bytewise-read branch this build takes, the source (`get_unaligned16(sfrom++)`, whose loads inside the helper are bytewise but whose increment is the caller's). Even aligned, neither pointer steps through an array of `unsigned short`, as C17 6.5.6p8 requires, and `-fno-strict-aliasing` does not change that. Both inflate streams use dynamic Huffman blocks, so `inftrees.c` also takes its `LENS` branch, which subtracts 257 from pointers to the starts of its `lbase` and `lext` arrays (`base -= 257`), before them, which C17 6.5.6p8 leaves undefined even though the later indexing returns into the arrays; `-fno-strict-aliasing` does not address that either. `lib/sort.c` also uses two GNU C extensions, which gcc and clang accept in GNU C17 mode: `sort_r` does arithmetic on `void *` (outside C17 6.5.6p2), and the `void` function `sort` returns `sort_r(...)`, a `void` expression (outside 6.8.6.4p1; since lean-c-frontend f8a2f9da the frontend elaborates it in GNU C17 mode to the call then `return;`, lean-c-frontend#231, and refuses it only in an ISO mode, `stmt.return-value`, which is not a gap in strict C17 support). It also tells its three built-in swaps (0 to 2) and its wrapper of the caller's swap callback (3) apart by function-pointer sentinels made from those integers: `(swap_r_func_t)0` is a null pointer (C17 6.3.2.3p3), but the casts of 1, 2 and 3 are conversions 6.3.2.3p5 leaves implementation-defined; its 64-bit swap reads the elements through `u64` lvalues, which is why the driver's 8-byte keys are `u64`. The reference, gcc's x86-64 build, is checked by the driver itself (known CRC values, the inflated length and CRC, the chunked inflate's cursors and its consumption of the whole stream, the sort orders, and the sorted list's links, each followed only once it is known to be the head or an original node, and each original node once, by its address, with its own key), which exits 1 if a check fails; its checksums of sorted data are fingerprints, which most corruptions change, not proofs; `crc32table.h` is generated by the kernel's own `gen_crc32table.c`, built by the host gcc. The stand-in headers are for a little-endian host (x86-64): `cpu_to_le32` and `le32_to_cpu` are the identity, so the known CRC values hold only there |
| `lean-binarytrees`, `lean-deriv`, `lean-rbmap` | `[lean4-compile-bench]` | C emitted by `lean -c` (the toolchain `lean-toolchain` names) from three programs of lean4's `tests/compile_bench`, compiled against that toolchain's `lean.h` and linked with its runtime |

Each is a `tests/MANIFEST` record, pinned to a revision, fetched by
checksum and never vendored, with its licence recorded there. Its rows are
shown as every other program's: on the index, lean-cc's status (a failed
link is shown there), the compile-time ratios, each against one
baseline, gcc's or clang's, once lean-cc's and that baseline's `-O1`
builds succeed, and the host-runtime ratios, once lean-cc's `-O1` run and
that baseline's both have a timed median (none with `--run-reps 0`); on the program page, the
compile times and, for a row that runs, for each compiler at each level
either its median runtime (when its runs matched and were timed), its
run verdict when a launch was attempted but has no time (`not started`
included), or, once some launch was attempted, a dash where none was (a
refused or failed build). A row that is linked but not run (`quake`)
has no run verdict.

The packages are compile inputs only. They are not reference material
for lean-cc's design, its semantics or its runtime, and nobody working on
those reads them for that purpose. This matters most for glibc's libm
(LGPL), under the clean-room rule: of its files, only the `#include`
lines and the names they use were read, to write the stand-ins. Our own
files under `scripts/tracker/packages/` (the stand-in headers for glibc
and the kernel, the drivers, the generation steps) are written from the
interfaces the packages' files use, not from their code: nothing in them
is copied from a GPL or LGPL source, and each says so.

The five records this tracker adds (`[nauty]`, `[quake]`, `[glibc-libm]`,
`[linux-lib]` and `[lean4-compile-bench]`, all `kind: tool`) are fetched
only by the tracker workflow and by local collect runs (`bench/fetch.sh
nauty quake glibc-libm linux-lib lean4-compile-bench`), never by the merge
gate or `tests/run.sh`, which use none of them. The `sqlite3-shell` row
reuses the benchmarks' `[sqlite]` record (`kind: bench`), which the
nightly job also fetches (`bench/fetch.sh` with no record names fetches
every `bench` record); the shell itself is built and run only by the
tracker. No package binary or object file is published: the
builds are in a temporary directory that `collect.py` removes, and the
Pages artefact is the generated site (the HTML, its stylesheets, the
banner image and the licence texts of *Look*) and `results.json`.

### Real programs

Small third-party programs and libraries under permissive licences,
recognisable code that lean-cc's current slice can be measured on. Each
record is pinned to a git commit or a release tag, fetched by checksum,
never vendored, and has its licence and evidence in `tests/MANIFEST`.

The nineteen library rows that lean-cc compiles are benchmark rows
(`bench` in `programs.toml`): each is the build of the library workload
of its name (docs/BENCHMARKS.md, *Libraries*), the library's sources and
a driver of ours, `bench/libs/<row>.c` (Apache-2.0, written from the
libraries' headers and the published test vectors, nothing copied). The
row is linked and run like any other, its output compared with gcc's,
and its runtime is measured under the benchmark protocol, so the index's
runtime columns show it from the committed results (*Benchmark
results*). Each driver checks the library against the
published test vectors of its algorithm (or, for ROT-13 and
branchless-utf8's errors, expectations computed independently), exits 1
on a mismatch, then runs the library over a 64 KiB buffer (the workload's
`BENCH_PASSES` times). The drivers assume ASCII character constants and
the repository's x86-64 target (docs/PROFILE.md):

| Rows | Record | Licence | Driver checks |
|---|---|---|---|
| `bcon-md5`, `bcon-sha1`, `bcon-sha256`, `bcon-md2` | `[b-con-crypto]` (Brad Conte's crypto-algorithms) | public domain | the empty message and "abc" (RFC 1321, NIST's SHA examples for FIPS 180-4, RFC 1319), and 1000 bytes fed one at a time against fed whole |
| `bcon-arcfour`, `bcon-base64`, `bcon-rot13` | `[b-con-crypto]` | public domain | RC4's three common examples; RFC 4648's six nonempty "foobar" prefixes, encoded and decoded; ROT-13 of "Hello, World!", twice, and of the alphabet and digits |
| `bcon-aes`, `bcon-blowfish` | `[b-con-crypto]` | public domain | FIPS 197 appendix C (128-, 192- and 256-bit keys), encrypted and decrypted; three of Eric Young's Blowfish vectors, encrypted and decrypted |
| `wjcrypt-aes`, `wjcrypt-aes-modes` | `[wjcryptlib]` | Unlicense | FIPS 197 appendix C, encrypted and decrypted; NIST SP 800-38A's AES-128 CBC and OFB examples' first block, and CTR in pieces against whole and inverted |
| `wjcrypt-md5`, `wjcrypt-rc4`, `wjcrypt-sha256`, `wjcrypt-sha512` | `[wjcryptlib]` | Unlicense | the empty message and "abc", and 1000 bytes fed one at a time against the one-call digest; RC4's three common examples |
| `tiny-aes` | `[tiny-aes]` | Unlicense | FIPS 197 C.1 (ECB, and decrypted), NIST SP 800-38A's AES-128 CBC and CTR examples' first block |
| `amosnier-sha256` | `[sha-2]` | Unlicense OR 0BSD | the empty message and "abc", and 1000 bytes written one at a time against the one-call digest |
| `branchless-utf8` | `[branchless-utf8]` (header only) | Unlicense | one character of each length decoded, an overlong encoding and a surrogate half refused |
| `zlib-adler32` | `[zlib]` (the milestone 5 record) | Zlib | Adler-32 of "Wikipedia" and of nothing, the buffer's halves combined against the whole, and the buffer fed in pieces of 1 to 5,553 bytes (across the 5,552-byte reduction block) |

The other rows are compiled only (they have no driver, so they are not
linked or run): a backlog of real code, each row that lean-cc does not
take yet shown on the index with what blocks it. They are DES from
`[b-con-crypto]`, SHA-1 from `[wjcryptlib]`, `[siphash]` (SipHash and
HalfSipHash), `[blake2]` (BLAKE2b and BLAKE2s, `ref/`), `[monocypher]`,
`[tiny-regex]`, `[heatshrink]` and `[jsmn]` (header-only, through a
one-line unit of ours that includes the header). When an unblocker
lands, re-survey the backlog: give each row that now compiles a driver
in `bench/libs/` (with its algorithm's test vectors) and a library
workload, so that it is linked, run and timed too. The candidates
surveyed and left out: Sebastiano Vigna's xoshiro generators
(prng.di.unimi.it publishes no pinned revision) and TheAlgorithms/C,
whose files in the survey that lean-cc took were functions without a
program.

The library rows' records are `kind: bench` (the benchmark inputs, which
`bench/fetch.sh` fetches with the rest); the others are fetched only by the
tracker workflow and local collect runs, as the packages' are.

A row may have a generation step (`gen` in `programs.toml`): a script of
ours that `collect.py` runs once per collection, when it reaches that row
and before compiling the row with any compiler, to write sources or
headers the units need. The host gcc is given to it as `CC` (the Linux
row's step builds the kernel's `gen_crc32table.c` with it); the
Lean-emitted rows' step uses `lean -c` instead. Its output serves every
compiler alike. If the step fails, or exits 0 without writing
a source its `gen_srcs` names, the row is not collected, and the page says
so, naming the step by its path in this repository (or its file name), not
a host path. The Lean-emitted rows' step runs the toolchain
`lean-toolchain` names, selected explicitly (`elan run TOOLCHAIN lean`) and with `LEAN_PATH` unset,
and stops unless its commit is the `[lean4-compile-bench]` record's.

## Unblockers

The index lists every unblocker that some refused program needs, sorted by
`order`; one that blocks no program is not listed. *Programs* counts the
programs with at least one reason of that kind, and *only blocker* names the
programs for which it is the only kind observed so far, as far as each
unit's first refusing stage shows. That is not a claim that they compile once it
lands: its landing lets the later stages run, and they may refuse them for
other reasons (a refused option, such as `-fwrapv`, is refused before any
unit reaches the frontend or the intake). An unblocker
that blocks some program but is the only blocker of none is flagged: no
collected program has it as its only observed blocker (a program whose
diagnostics were capped, `MAX_DIAGS` in `collect.py`, is no one's
only-blocker program, as the dropped ones could be another unblocker's; a
unit refused without a code adds `unclassified` to its program's kinds, so
a coded kind beside it is not the only one, while a program refused only
without codes has `unclassified` as its only kind);
`generate.py --check-witnesses` exits 3 when any is; the tracker workflow
turns that into a warning annotation, never a failure, since a failing
step would stop the page from publishing. The rows keep their order. A reason is a diagnostic
code with its message, or, for a unit refused without a code, the
synthetic `refused without a diagnostic code` (under `unclassified`;
it has no diagnostic, so its count is 0 and the programs it lists are
what it records); with quoted identifiers masked (`the function '…'
is a variadic definition without a prototype`), so the same refusal in different functions is one row; two
messages that mask alike but go to different unblockers (`__builtin_floor`
and `__builtin_floorl` in the frontend's `unsupported.builtin` of earlier
pins, where the second goes to `frontend`) are separate rows.
`tests/tracker_test.py` checks that every intake code in the Lean sources
has a catch-all rule, so a new code fails the tests until it is mapped.
The frontend's own refusals that the programs hit have unblockers of
their own, each linked to its lean-c-frontend issue (`frontend_issues`;
ledger decision 76): `computed-goto` (`unsupported.computed-goto`,
`unsupported.label-address`), `flexible-init`
(`unsupported.flexible-init`), `math-builtins` (`unsupported.builtin` for
`__builtin_floor`, `__builtin_ceil` and `__builtin_copysign`) and
`return-void-expr` (`stmt.return-value`). Since lean-c-frontend
`f8a2f9da` (#526), three of them are no longer blocked by the frontend:
- `math-builtins`: `copysign`, the roundings to an integral value and
  Clang's elementwise minimum and maximum are now nodes. Such a node in
  the AST of a definition the driver keeps (pruning drops an unused one,
  a system header's unused `static inline` function for one) is refused
  by the intake (`slice.builtin`) when its walk reaches the node, until
  lvcc's semantics has rules for them (#536). A refused parent can stop the
  walk: `return 1.0 + __builtin_floor(x);` in a `double` function gets
  `slice.type` on the addition and no `slice.builtin`. What decides is
  the AST, not evaluation at run time: `0 && __builtin_floor(1.25)` is
  refused although its right operand is never evaluated (C17 6.5.13p4),
  while an ordinary `sizeof __builtin_floor(1.25)` is not, as elaboration
  removes its operand (6.5.3.4p2). An evaluated call recognised as a builtin
  in an ordinary static initialiser, such as `double x = __builtin_floor(1.25);`, is
  the frontend's `init.not-constant` before the intake, under `frontend`. Their
  `slice.builtin` messages go to the same unblocker. The
  elementwise ones are nodes only with the frontend's
  `Options.elementwiseBuiltins`, which the driver does not set: through
  `lean-cc` a direct call `__builtin_elementwise_minimum(x, y)` with no
  visible declaration still gets
  the frontend's `unsupported.builtin` and goes to `frontend`, and #536
  covers it once the option is on.
- `flexible-init`: GCC's static initialiser of a flexible array member now
  elaborates, and the intake refuses one that gives at least one element
  (`slice.init`, `GlobalInit.flexCount ≠ 0`, also for elements of no bytes;
  the structure type is refused on its own under `slice.type`; empty
  braces, as in `{1, {}}`, with no earlier initialiser of the member, give
  `flexCount` 0 and so no flexible-member `slice.init`, whatever other refusals the unit gets)
  until lvcc's semantics models its extent (#537). The frontend still
  refuses the other forms. `unsupported.flexible-init`, which goes to
  `flexible-init`, is for forms such as a nested member or a file-scope
  compound literal. `init.flexible-nonstatic`, for an automatic object's
  braced form (`struct S s = {1, {2}};` in a function) or a compound
  literal in a function, and
  `init.flexible-member`, for the static form outside a context where
  GNU extensions are allowed (an `__extension__` declaration reaches the
  slice), go to `frontend`. Under `-std=c17`, a nonempty static form in
  a system header, outside an `__extension__` declaration (which keeps
  its region in the second elaboration and reaches the slice), passes the
  first elaboration. The driver's overflow pass, which elaborates again with no system
  headers (`Driver/Overflow.lean`), refuses it before the intake: a
  `driver.overflow-check` under `driver`, quoting `[init.flexible-member]` when
  that is the second pass's first new error and it finds no overflow.
- `return-void-expr`: where GNU extensions are allowed (a GNU dialect, an
  `__extension__` region, a system header), the frontend elaborates
  returning a `void` expression to `e; return;` (lean-c-frontend#231).
  The lowered form bypasses the intake's defensive `slice.return-void`,
  and its expression is checked as any other (`return
  (void)__builtin_fabs(1.0);` still gets `slice.expr`). In GNU C17,
  lean-cc accepts such a unit (tests/intake/accept/return-void-expr.c,
  which tests/run.sh also checks under `-std=c17`, where it is refused).
  `stmt.return-value` refuses what C17 6.8.6.4p1 forbids outside those
  contexts (an ISO dialect, or a non-`void` value). One known gap: under
  `-std=c17`, the driver's overflow pass elaborates again with no system
  headers (`Driver/Overflow.lean`), so a system header's GNU void return
  can be refused there before the intake. The driver's refusal quotes
  `[stmt.return-value]` inside its own message, which the tracker records
  as `driver.overflow-check`, under `driver`. A user source's `return g();`
  under `-std=c17` gets the frontend's own `stmt.return-value`, under
  `return-void-expr`.

Since lean-c-frontend `92db4912` (lean-c-frontend#283), `computed-goto` is
no longer blocked by the frontend either: GNU labels as values elaborate
where GNU extensions are enabled (not under `-std=c17`, which gives
`parse.gnu-extension`), and where they survive elaboration (not as the operand of an ordinary
`sizeof`) and the intake's walk reaches them, it refuses a label's address (`slice.label-address`, for the
node, for an object whose initialiser takes one and for a label address
in a flattened initialiser) and a computed `goto` (`slice.computed-goto`),
both going to `computed-goto`, until lvcc's semantics has them (#565).
The frontend's `unsupported.label-address` (a label in a statement
expression, other operations on one in a static initialiser) and
`unsupported.computed-goto` (a computed `goto` in a function with a
variably modified declaration or type name) still go there too.

The unblocker definitions and the classification rules stay configured
while their construct is refused, and the page shows an unblocker's row
only while a collected program has that blocker. An unblocker whose
construct the intake now takes is retired: its definition and its rules
go, and any demo's witness of it (`strings`, once literals' addresses in
static initialisers were admitted; `string-init` and `const` before it).
`generate.py` refuses a saved results file only if one of its rows
carries a retired witness (a pre-retirement `fizzbuzz` row's `strings`):
collect it again, or render it with its revision's table
(`--unblockers`). Any other saved file renders, its diagnostics under the
current rules, so an old diagnostic may land in another unblocker.

A lean-c-frontend diagnostic that no more
specific rule matches goes to the `frontend` unblocker (some frontend
codes have rules of their own: `profile.atomics`, for one, goes to
`atomics`), and a refusal with no code goes to `unclassified`: a program's, or one unit's even when another unit's refusal has a code (that unit's reason is unknown, so the coded unblocker is not the program's only blocker). `slice.abi`, a definition outside the ABI relation's domain, goes to `abi-domain` (for example an enumerated parameter with no access, one that is one byte wide, bit-precise, incomplete or atomic, or a `va_list` parameter, an aggregate or `long double` parameter or result, or an old-style definition's parameter recorded with an atomic type that the default argument promotions change, such as `_Atomic short`, while an ordinary promoted one, `short` or `float`, is covered; `VerifiedCCSpec/C/AbiDomain.lean`, `DefCovered`, is the definition). Variadic definitions are in the slice since varargs-defs PR 1a; one without a prototype gets `slice.function`'s "is a variadic definition without a prototype", which goes to `functions`, and the varargs builtins (`va_start`, `va_arg`, `va_end`, `va_copy`) get `slice.expr`, which goes to `varargs-defs`. A direct call of a variadic function that passes more than 22 INTEGER arguments, or more than eight SSE ones (the slice counts every argument but a `float` or `double`, with or without the slice's qualifiers, as INTEGER, `Slice.sseTy` through `QualType.flt?`, one of a type outside the slice, such as a structure or a `long double`, included, so 22 INTEGER arguments and a trailing `long double` get both `slice.call` and `slice.type`), is `slice.call`, under `unclassified` since `bounds` was retired (#755 PR 3; the slice's bounds, counted per class since floats S2b2b: `Slice.maxCallArgs` INTEGER ones, six in registers and 16 on the stack, and `Slice.maxSseArgs` SSE ones, all in registers, implementation limits as the parameter bounds are; a trailing `double` counts against the eight SSE ones (since S2b2b) and is no longer refused by its type (since #868), so 22 INTEGER arguments and a trailing `double` are accepted, and 23 INTEGER arguments and a trailing `double` get `slice.call` alone; the `varargs-calls` unblocker was retired when calls passed stack arguments, no tracked program calling with more); a structure or `long double` trailing argument is `slice.type`, under `aggregates` or `unsupported` (as everywhere) by its type. The messages are this revision's: a results file collected before it (whose variadic definitions were `slice.function`'s "has a variadic definition" and `slice.abi`'s "is variadic", whose variadic calls were `slice.function`'s "is variadic", or, before call-stack-args, `slice.call`'s refusals of calls of seven to 22 arguments, which no longer get `slice.call` for their count) is not reclassified correctly, and is to be collected again.
A diagnostic whose quoted type names more than one restricted feature
(`pointer to volatile __int128`, `aligned(16) float`, `array of array of
an enumerated type`) counts under each of their unblockers: a rule marked
`also` adds its unblocker beside the first match, so neither is the
program's only blocker. These rules (field `type`) read only the types
the intake's messages quote (`slice.type`, `slice.conv`, `slice.expr`,
`slice.init`: "has type 'T'", "from 'T' to 'U'"), not the names or pragma
text they also quote. A refusal that names its own cause (subobject
provenance, a volatile string destination; field `alone`) counts
under its first match only. `long double _Complex` is
`unsupported` alone, like `long double`; `complex` is `float _Complex`
and `double _Complex`.
A unit the frontend refuses shows only the frontend's reasons: lean-cc's
own intake reasons for it are hidden, and may appear once the frontend
accepts it, and the index says so.

The *only-blocker demos* among the classics give every unblocker without
a `no_demo` (all but `unclassified`, below) at least one such program: small programs of our own (Apache-2.0), each written to be
refused for one unblocker alone (its `witness` in `programs.toml`, an
unblocker id other than `unclassified`; its leading comment names it
too), so that a change that removes its refusal can turn a row green whatever
order the others land in (whether it then compiles is to be seen, as
above). Each is an
ordinary program that does one thing with the one construct its
unblocker covers, and avoids the others' constructs: a `printf` call
is refused past the intake's limits or for an argument type outside the
slice (`printf("%Lf", 1.25L)`), so the demos print with, for example,
`putchar`, `puts`, `fputs`, or `printf` with a literal format and
arguments of the slice's types. A demo that needs a compiler
option for its construct (`-fvisibility=protected` for `pic`, `-fPIC`
for `got`,
`-fno-omit-frame-pointer` for `codegen-settings`, `-g3` for
`hardening-debug`, `-fcommon` for `common`, `-std=c17` for
`return-void-expr`) sets it in its row's `defs`. Two of those sources
are built by a second row as well, without the option: `isqrt-fp` and
`crc32-g3` are the demos, and the `isqrt` and `crc32` rows, which
lean-cc compiles, can carry sample theorems (`theorem-ast.py` takes
a `record = "repo"` classic only without `defs`). `trace.c`, a library
unit compiled with `-c` and neither linked nor run, was the
`varargs-defs` demo, a variadic function that ignores its arguments;
since varargs-defs PR 1a lean-cc compiles it, and it stays a library
row; `trace-va.c`, a new admitted executable fixture that calls such a
hook with trailing arguments, is among the programs the test runs. `vsum.c`, which reads its arguments by `va_arg`, was the
demo until varargs-defs PR 2 admitted `va_arg`, and is among them too,
as is `vcopy.c`, which copies its list by `va_copy`, the demo until
varargs-defs PR 3 admitted `va_copy`; `vpoints.c`, which reads pointers
to a structure by `va_arg`, is the demo now. `lights.c`, a parameter of
an enumerated type, was the `enums-abi` demo until docs/design/ENUMS.md
E3-ii admitted enumerated parameters, and is among them too, as is
`levels.c`, a named enumerated parameter of a variadic definition, the
demo until E5 admitted it; `opcall.c`, an implicit conversion from a
pointer to an enumerated type to one to its compatible type, is the
demo now.
The test's strict syntax check
(`-std=c17 -pedantic-errors`) leaves out the demos whose construct is a
GNU extension (`kadane.c`, `hooks.c`, `barrier.c`, `threaded.c`,
`fact128.c`, `defaults.c`, `wrap.c`, `packet.c`); `bufsize.c` and
`floorprobe.c` pass it but still rely on GCC builtins. `packet.c`
(`flexible-init`) is refused by lean-c-frontend, its first refusing
stage; the structure type with a flexible array member that it needs
would be refused by the intake under `aggregates` too, hidden behind the
frontend's refusal (as above). An unblocker with no possible demo says
why in its `no_demo` (in `unblockers.toml`): only `unclassified`. An
unblocker that no program, demo or not, is left blocked by alone is
retired, its rules routed to the unblocker that owns the refusals:
`varargs-calls`, when calls passed stack arguments (`times.c`, its
demo, compiles), its one refusal left, a call of more than 22
arguments, going to `bounds`; `bounds`, when the intake took
`records.c`'s conversion (#755 PR 3); and `void-ptr`, when the intake
took identity pointer casts of object pointers (#808), every one of its
collected refusals and `revcast.c`'s (its demo, which compiles), its
two rules, a `void` type and a pointer conversion that no other rule
claims, going to `unclassified`. A demo that compiles is replaced if its
unblocker still blocks programs: `rgb.c`, `bounds`' demo until
definitions took stack parameters, by `words.c`, a byte pointer
converted back to a word pointer, and `words.c`, once the intake took
that conversion (#755 PR 2), by `records.c`, a byte pointer converted
back to a pointer to a structure of a stricter alignment
(`Slice.checkCompCast`, removed by #755 PR 3); and `mandel.c`, the
`floats` demo until the slice took `float` and `double` scalars (#692's
S3b), by `dsum.c`, an array of `double` and the pointer to `double` its
subscript takes, and `dsum.c`, once the slice took those (#869), by
`dnorm.c`, a pointer to `const double` (a qualified floating type,
#870), and `dnorm.c`, once the slice took those (#870), by `dprint.c`,
a `double` passed as a trailing argument of `printf` (#868), and
`dprint.c`, once the slice took those (#868), by `dfold.c`, a static
initialiser that folds `0.0 / 0.0`, whose NaN C does not fix (#1036); and `bytes.c`, the `provenance` demo until the intake took a
byte view of an integer variable written inline (#361 P1,
`Slice.varView`), by `bytetype.c`, a byte member read through a
type-changing pointer conversion written inline, as expat's
`SB_BYTE_TYPE` reads it, and `bytetype.c`, once the intake took those
(#599 C2), by `membyte.c`, a byte view of an array element member
written inline, and `membyte.c`, once the intake took reads in place
(the `slice.pun` read lift), by `memflip.c`, a store through such a
view; and `gcdkr.c`, the `functions` demo until the
intake took static definitions without a prototype (PR B), by
`powkr.c`, external ones, and `powkr.c`, once the intake took those, by
`fwdcall.c`, calls through `T f();` declarations of later
prototype-form definitions (#1153).
The intake's remaining limits, which no collected program reaches
(`bounds.*` but `bounds.volatile`, which goes to `volatile`; `slice.call`,
a variadic call of more than 22 arguments the slice counts as INTEGER,
every one but a floating scalar, or eight SSE ones; a pointer
subtraction of an element of 2^63 bytes or more), are mapped to
`unclassified` by their rules in `unblockers.toml` (a `bounds.size`
diagnostic is an implementation-limit failure for the collector,
`BUG_CODE` in `collect.py`, not a refusal).

A demo is *on target* when lean-cc `-O1` (the level the index's verdicts
are for) compiles it, whatever its diagnostics, or refuses it for its
witness alone with none of its diagnostics dropped (`MAX_DIAGS`). It is
*off target* otherwise: refused for anything but its witness, refused
with diagnostics capped, or neither refused nor compiled (an error, a
failed link, inputs not found, or no lean-cc `-O1` result collected). A
demo row that is malformed (its witness an unknown unblocker id or
`unclassified` or one marked `no_demo`, its `results` or their `lean-cc`
entry present but not an object, or a lean-cc `-O1` record present but not an object with one of
the collector's verdicts) is neither: `generate.py` reports a data error
and exits 1, writing no page. Only the demos in the results file are
checked (a collection with `--only` leaves the others out). The index
names every demo there off target, with what is observed, and
`generate.py --check-witnesses` exits 3 for one as for a flagged
unblocker (one summary line for each of the two, with its count, when
there are any).

`tests/tracker_test.py` checks that every unblocker has a demo or a
`no_demo`, the demos' rows, and that each demo builds with gcc and that
each linked one runs to its expected output (`NAME.expected`, or a reference computed in the
test). It then runs `collect.py` over all the demos with a built lean-cc
(`VCC_TRACKER_LEAN_CC`, or `.lake/build/bin/lean-cc`; the test fails if
there is none) and checks that each is refused at `-O1` for its witness
alone, that every unblocker without a `no_demo` is the only blocker of
some program, and that `generate.py --check-witnesses` exits 0 on that
collection. So an unblocker left with no only-blocker program fails the
tests, not just the page's annotation.

## Theorems

Some programs have a sample theorem (ledger 156, issue #698): one
interesting fact about what the program prints, such as the value of a
line (fib's line 38 is `39088169`), not an exhaustive description of its
output, proved in Lean of the C semantics of the unit lean-cc compiles
for it, and carried to its machine code by the compiler's safe-program
corollary. The fact is short to state and hard to get without the whole
package: the C semantics of every statement the program runs, and the
compiler's correctness (Kim's preference, relayed by the coordinator,
2026-12-19). The index's Theorem column (in its *Compiles* table) shows
the fact in words, the row's `summary` in `theorems.toml`, linked to the C
statement's lines at the revision published (when the table, the statements
file and the program module were all read at the published revision;
otherwise unlinked, and it says so), and says
"no proof named yet" when `theorems.toml` names no proofs; a program with
no row shows a dash. The summary is required: 1 to 120 printable
characters (so one line), with no leading or trailing whitespace; Kim approves each (ledger 167): for fib, "Line 38 is
39088169" (counting from 0, as `Common.Piece` does), for hanoi, "27
discs take 134217727 moves", for rgb, "Alpha 0 blend gives pure
#0040ff", for ptrdiff, "9 first occurs at index 5", for cells, "First chain
sums to 63042", for words, "Word checksum is 45442d69", and for records,
"Record checksum is a0ac0164". The Theorem row of the program's own page
also shows the C statement's text, links each statement, and names the
proofs `theorems.toml` lists, or says "no proof named yet". A row's theorem is shown only for a result built from what its
program module records: the program's workloads, or, for a classic that
is no workload, a build from this repository's files with none; either
way by the plain recipe (its recorded build names that one repository file and the
same defines, and records no include directories, `FLAGS_STR`,
generation step, driver or extra link arguments, so a row given any of
these shows no theorem), its one source path,
that source's SHA-256 and the defines (`collect.py` records each
program's `defs` and `unit_sha256`; a result without them shows none,
and so does one whose defines were redacted for publication, a host path
in one, or that does not record that they were not: only a result with
`defs_redacted` false shows one, so an older results file, without the
field, shows none).
A row of several units shows its theorem only for a result of no
workload, of the row's record and kind, whose recorded build is exactly
the one its program module records: its sources the module's units in
link order (`repo/P` the build's `{"repo": P}`, `cache/R/P` its
`{"record": R, "path": P}`) with the module's source digests
(`unit_sha256`), its include directories and defines (the build's and
the result's, not redacted) those of the units' commands, its `inputs`
the module's `Input` lines with their digests (`input_sha256`, which
`collect.py` records for each of a row's `inputs`, sampled as the unit
digests are, `null` for one missing or changed), its unit list its sources', its driver the row's
`repo_srcs` (and its `driver_calls`, recorded), no `FLAGS_STR`,
libraries, generation step, standard input or redacted argument, and its
run the row's (link, run, arguments and unset variables). The module
itself must be the row's as programs.toml gives it now
(`theoremrows.units_recipe`: its units, include directories, defines
and inputs), or no result attaches to it. A row of a fetched record's
files also needs a results file whose `bench/fetch.sh` check passed
before and after the builds (`inputs_checked`) against the
`tests/MANIFEST` of the checkout generating the page
(`inputs.manifest_sha256`): the verifier's success and the same
manifest, which pins the record's files, headers as well as units, as
far as `bench/fetch.sh --verify-only` checks them; the module records the pin it was written against (its
`Record: PIN  NAME` line, `theoremrows.record_pin`: the record's
manifest lines that fix its files), and must have that checkout's pin
of the record, or no result attaches to it. A row with a standard input attaches to no result (its bytes
are not compared). A result that differs in any of these, or does not
record one (an older results file, without `input_sha256`), shows none;
the one-unit rule above never matches such a row. The digests are those
collect.py samples (each input's also after the runs), so this is not a
proof that the runner compiled the module's units: as for a row of one
unit, a header reached by another route on the runner (another file
first on the search path, a link retargeted) is not seen.
The digest is the source's before the program's first build, and is
recorded only if the source has it again immediately before and after
every compiler invocation (each compile, each repetition of one, and
each link), so a disagreement at any of these samples drops the
theorem; an edit made after one sample and undone before the next,
within one compiler invocation or between two, is not detected (the
digests bound what was on disk at the samples, not what a compiler
read).
The page does not check the proofs: the `theorems` area of `tests/run.sh` does (below).
The plan for theorems about the other compiling programs (libc contracts
beyond `putchar`, `argv`, several units, library calls and `Exits`) is
[docs/design/TRACKER-THEOREMS.md](design/TRACKER-THEOREMS.md), a design note not yet implemented.

*What a theorem is about.* Its subject is the unit recorded in the
program's `Program.lean`, compiled with `-O1` on the host whose headers
that module lists, not the runner's binary whose results the row shows:
the runner compiles the same source, but with its own headers and by
another path, and at every level, so its unit and object need not be
the recorded ones byte for byte.

The theorems are the `TrackerTheorems` library, one directory per program
(`TrackerTheorems/Fib`), apart from the compiler's: nothing the compiler
or its correctness theorems import depends on it
(`scripts/spec-imports.sh`). Its program logic (`TrackerTheorems/Logic`)
extends `VerifiedCCLogic` with lemmas that need the compiler's proofs
of the semantics (`VerifiedCC/Proof`), which `VerifiedCCLogic` may not
import. These lemmas include the call-in bridge (`Logic/CallIn.lean`,
#729): `C.CImplements` for a function with an integer result, from an
`Exec` proof of its body. `tests/lean/CallInTests.lean` tests it. Each
program has:

* **its program** (`Program.lean`, generated: do not edit), the
  post-intake unit `lean-cc -O1 -std=gnu17 DEFS -c -x c SRC` compiles, as the
  canonical document of its AST record (`-fvcc-ast-record`), embedded by
  `ast_document%` (`VerifiedCCSpec/Frontend/Embed.lean`, which `TrackerTheorems/Embed.lean` imports), which decodes it at
  elaboration: that the term is the document's program rests on that
  elaborator, the frontend's decoder and the freezer, which the kernel
  does not check. `scripts/tracker/theorem-ast.py` writes it, with the
  defines of the program's `bench/run.py` workload (for fib,
  `-DFIB_MAX=38`), or none, for a classic of one source of this
  repository that is no workload (rgb, ptrdiff, cells, words, records); the module records the SHA-256 of the source and of
  its document, which the check compares on every host, and lists the SHA-256 of the system
  headers the record names (the presumed names of the system files the
  unit's tokens come from, each refused unless an existing absolute file;
  the unit also depends on headers of macros only, which it does not
  name);
* **its statements** (`Spec.lean`): the C theorem, that for every choice
  of options of the units (`Common.UnitOpts`: C17, distinct unit tags) the
  link is well formed, the world fits it (`Common.WorldFits`: the
  output functions `putchar`, `printf`, `puts` and `fputs`, `malloc`
  and `free` (`free` only with `malloc`), and `getchar`, only, with
  glibc's types, `Common.LibFits`, and in a world with `fputs` glibc's
  object `stdout`, which the units declare and do not define; a `stdin`
  exactly when `getchar` is listed, not `getchar` with `fputs`, and with
  `getchar` no unit using or defining the object `stdin` (or
  `_IO_2_1_stdin_`), `Common.StdinFits`; `int main(void)` defined once, and a link whose startup the
  proofs construct, `Common.StartupClass`, an object no unit defines
  being the environment's), the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` in and
  returns with no failed output call), and in the open semantics of the
  units (`C.openLTS`), from every initial state whose symbol addresses
  `syms` are the startup memory's (`Common.SymsAt`), in the world's
  environment (`Common.envOf`: the contracts of the functions the world
  lists, every other function unconstrained, and a hosted program's
  top-level caller that calls in only at `main`'s address,
  `Libc.hostedTopAt`, or with `fputs` `Libc.hostedTopS`, which also
  writes no byte of `stdout`, and for a program that may expose a block,
  `Common.Exposes`, `Libc.noEntryAlloc` of it, whose call in allocates
  nothing, from a startup that leaves room for the exposures,
  `Common.StartHeadroom`; `VerifiedCCSpec/C/Libc.lean`,
  `VerifiedCCSpec/C/Libc/Stdio.lean` and
  `VerifiedCCSpec/C/Libc/Alloc.lean`, trusted), no execution has undefined
  behaviour, every library call is to a function the world lists, with
  the conditions its contract cannot see (`Common.CallsOK`: argument
  types compatible with glibc's, `printf`'s promoted to its conversions',
  no volatile string, a rendering of at most `INT_MAX` bytes), and
  every behaviour `Common.Says` the fact: the bytes the responses of the
  output calls wrote to `stdout` (`Common.written`, cut at the first
  response that reports an error, `Common.OutFailed`) have the property
  (for fib, `Common.Piece '\n' 38
  "39088169"`: line 38, counting from 0, is `39088169`; for hanoi,
  built with `-DDISCS=27`, `Common.Piece ' ' 0 "134217727"`: the first
  number, the moves for 27 discs, is `2 ^ 27 - 1`; for rgb,
  `Common.Piece ' ' 0 "#0040ff"`: the first colour, the blend at weight
  0, is the second colour exactly; for ptrdiff, `Common.Piece '\n' 9
  "9 5"`: line 9 is `9 5`, the value 9 and the index, 5, of its first
  occurrence in the table: `find`'s pointer scan returns a pointer to
  that element (or one past the table, for a value not there), and
  `main` subtracts the table's start from that pointer to get the
  index, reporting -1 when it is 12, past the table; for cells,
  `Common.Piece '\n' 0 "63042"`: line 0 is `63042`, the sum of the chain
  from the pool's first cell, 63 links each counted 1000 and the 42 in its last
  cell, `sum_chain` following the pointer member of a union in each
  link cell;
  for words, `Common.Piece '\n' 0 "45442d69"`: line 0 is the checksum's
  8 hexadecimal digits, `checksum` reading each word through its
  character view converted back to a pointer to the word; for records,
  `Common.Piece '\n' 0 "a0ac0164"`: the same for an array of
  structures, `checksum` reading each record's `key` and `val` members
  through the pointer converted back to a pointer to the structure; and
  the others' facts in theorems.toml, heapsort's a word of a line,
  `Common.Word`), or, where an output call failed, where the
  environment broke its contract, or idled for ever in a call, those
  written before are a prefix of a text of bytes that has it, or the
  environment stopped before calling the program in (nothing else: in
  particular no divergence of the program's own); and the machine-code
  corollary, that every behaviour of the linked, loaded
  machine code is, through the boundary relation, a source behaviour that
  says the fact, or extends a prefix after which the environment broke
  its contract, or is a stack-exhaustion fault after a prefix of one.
  Each is `Common.CSpecOf [program] {} FACT` or `Common.MachineSpecOf
  [program] {} FACT` (`TrackerTheorems/Statements.lean`; the machine
  corollary's witness meets `CallsOK` too). The fact is about the bytes
  the calls of `putchar` wrote, up to the first that failed (`EOF`);
  what startup and `exit` write is not counted. The output on descriptor 1 that `putchar`'s responses
  record is the stream `stdout`'s (the contract's reading, so a buffered
  C library keeps it: call by call, the bytes each call wrote to the
  stream, not what reaches the file, which a later write error may
  lose); the premises of the contracts (`VerifiedCCSpec/C/Libc.lean`)
  are: `stdout` is open and of byte or no orientation, as at startup;
  its buffer is not memory the operations model, so not a modeled array
  (a unit's, one of foreign code the units' memory includes, or one the
  environment announced) that the library uses after `setvbuf(stdout,
  buf, …)` or `setbuf(stdout, buf)` supplied it (defined C17 when made
  first on the stream, but for an unsuccessful `setvbuf`, with a
  writable array of the size passed, or `BUFSIZ`, that lives until the
  stream is closed, 7.21.5.6p2, 7.21.5.5p2), which `putchar` would then write, or read to flush it:
  outside the contract from the first such access (the programs call no
  `setvbuf`); foreign code may run inside the library's startup and
  `exit` (a constructor or `atexit` handler, a signal handler, code the
  toolchain's ordinary C runtime hooks, such as GCC's `crtbegin.o`,
  dispatch) only if it reads no modeled memory (startup and `exit` list
  no reads), enters no unit (one call in, and no other), changes neither
  the exit value nor how the process ends as the contract sees them (the
  only response after the call in is `.exit`, once `main` has returned,
  with `main`'s value: no `_Exit` from a constructor, no `_Exit` with
  another value or `abort()` ending the process abnormally from an
  `atexit` handler; so an `.exit` response carries the value `main`
  returned; `exit`'s flush may instead block after `main` returns, and
  the trace then ends at the return with no `.exit`; whether the
  process ends, the theorems do not say), and makes only operations the environment may
  make (`Mem.EnvOps`: it starts no thread, among others), and, for a
  program that may expose a block, announces no storage before `main`
  (`Libc.noEntryAlloc`); foreign code
  that runs inside a call of `putchar` (a signal handler, a stream with
  user callbacks) adds no operation the model lists to the call's own
  (no access to modeled memory, no input or output), enters no unit,
  does not end the process, and changes neither the call's return value
  nor the byte it writes (the response stays one the contract allows:
  the byte written and returned, or `EOF` with that byte written or
  nothing); the rest of the library's state that `putchar` touches (the
  pointer object `stdout`, the stream's control object and its error
  indicator) is not modeled memory when `putchar` touches it (no block
  covers it: no unit uses a declaration of it, and the environment
  announced none of it); and no
  signal ends the process during a call, at
  startup or in `exit`'s processing, its handlers and its flush (premises of the contracts: `putchar`'s
  contract asks each call to return, while the open semantics also lets
  the environment idle in one for ever, a behaviour the fact allows); the program is called
  in at `main`'s address, which `SymsAt` ties to `main`'s block. The
  stdio contracts (`printf` with the formats of `Libc.Fmt.parse`: the
  conversions `%d %ld %u %lu %s %c` with an optional width and `%%`,
  literal ASCII otherwise; `puts`; `fputs` to `stdout`) inherit these
  premises, and add: each call returns, after at most finitely many
  partial responses (`envStep`s), each writing at least one byte, and
  the reads a call makes are reported with its next output or with its
  return; the strings a call reads are bounded by the block its pointer
  designates, not the member; a format outside the subset, a `%s`
  string not designated by its pointer, or an `fputs` stream other than
  `stdout`'s value is a call the theorem shows the program does not
  make; and in a world with `fputs`, the units may read the object
  `stdout`, which then holds the library's own open stream of byte or no
  orientation, whose control object the units do not use, and whose
  buffer is not modeled memory. The memory management contracts
  (`Libc.malloc` and `Libc.free`, `VerifiedCCSpec/C/Libc/Alloc.lean`)
  inherit them too, and add: each call returns, with one response that
  lists its whole effect (an allocation or a release) and nothing else;
  `malloc(n)` for `n > 0` returns a non-null multiple of 16, the block
  it announces fresh and indeterminate (memory enough: a null result is
  outside the contract); `malloc(0)` returns null with no operation
  (C17 lets the implementation choose; glibc returns a non-null pointer,
  so a call of `malloc(0)` is outside the contract); the allocator's
  own state (its chunk headers among it) is not modeled memory; and
  `free` is called with a null pointer or with the start of a block,
  by its provenance, whose last announcement was a `malloc` response's
  and which has not been freed since (an interior pointer, a double
  free, or a block `calloc` or foreign code announced is a call the
  theorem shows the program does not make).
  `getchar` (`Libc.getcharFrom`, reading
  the world's `stdin`, the row's committed stdin file) inherits the
  same premises on foreign code and the library's own state, and adds:
  `stdin` is open for input, of byte or no orientation, at the start of
  a file holding exactly the world's bytes, read unchanged, from which
  only the units' calls of `getchar` take bytes (no other function of
  the library is called on it; that no unit uses the object `stdin` is
  checked, by `Common.StdinFits`); each call returns, with no read error before the end of the
  bytes (an input failure is a premise, so the fact is "on this
  input"); its buffer is not modeled memory; the `k`-th call, counting
  from 0 the earlier calls that returned, returns the `k`-th byte as an
  `unsigned char` converted to `int`, with that byte as its one input
  operation, and every call after the last byte returns `EOF` with
  none, a read error there being indistinguishable from the end of the
  file;
* **its proofs**: the full description first, `Common.Outcome {}` of the
  program's whole output (fib's `c_run` and `machine_run`: the run, the
  call in, a segment of calls of `putchar` whose pieces are the output's
  characters, in order, each writing its character or failing with a
  prefix of it (`Common.Seg`), then the return of 0
  and the `.exit 0` response; the environment stopping at the top level; or a breach,
  whose trace ends with the breaching event, or an idle call of
  `putchar`, after a prefix of the run), from which the fact follows
  (`Common.says_of_outcome`, `TrackerTheorems/Says.lean`), the fact
  itself proved about the row's model in its math module (`Math.lean`,
  importing no semantics); the full
  description by a derivation of `Run.Reach` (every
  execution reaches a final state through states of an invariant, but for
  the environment's waits), composed one function at a time, with the
  program logic (`VerifiedCCLogic`) and the library's own lemmas
  (`TrackerTheorems/Logic`), the part that does not depend on the program
  stated once (`TrackerTheorems/Top`: a program supplies its link facts,
  facts of its startup memory, and `main`'s proof, `Top.Facts`, from
  which `Top` also proves `CallsOK` and, on the startup memory
  `Top.startMem`, `Realizable`); the corollary from it and
  `Main.compile_safe`, with the image's placement of the startup blocks
  consistent (`Main.pin_consistent`) and the C theorem's start
  (`Top.reach_init`) taken from a startup memory with the image's placement
  facts recorded.

`tests/run.sh`'s `theorems` area checks that each program module is the
unit lean-cc compiles now (`theorem-ast.py --check`; SKIP on a host whose
system headers are not those the module lists; once they match, any
other unit fails; a module or source that changed during the check, from
the bytes it validated, fails instead of either verdict; with `--gate`,
which the area passes under the merge gate, `VCC_GATE_ENV=1`, or with
`TRACKER_THEOREM_GATE=1`, a host whose system headers differ is a FAIL
reported as a missing prerequisite; a program with a generation step is
that row's FAIL before anything else is checked, and, when the recording
compile runs (the listed headers match this host's, or there are none,
so a host-header SKIP stops the check before it), a compile that writes
no object or an empty one, a source that resolves outside the repository or into a
fetched record's files, and, for a row of one unit (a row of several has
its own rule, below), a unit whose preprocessing read a fetched
record's file (`source.reads` under `.cache/bench` or `$BENCH_CACHE`),
and one whose `__has_include`, `__has_include_next` or `__has_embed`
found one
(`source.lookups`, #1482: a found file is held to a read's rule; an
absent lookup is accepted, the record keeping it; a record without the
list, or with one not in its canonical form, docs/LVCC-COMPILE.md, *The
record*, `source`, is refused) are that row's FAIL; a name is a fetched record's if, among the names
the kernel passes through to open it (each component, and each
component of a symbolic link's target in turn, `bench/run.py`'s
`kernel_names`), one inside a bench cache is a symbolic link, as
`bench/run.py` refuses such a name, or if it resolves into a cache, the
innermost root deciding when a cache contains the checkout (a file of
the checkout there is the repository's, not fetched); a
source spelled with a `..` component is refused, since the kernel applies
it after the links before it; each verdict is one line, a line break in
a path written `\uXXXX`, and lean-cc's output goes to stderr).
Each row's program is one unit of
this repository, its module committed, or several units (below); a row
of one unit whose programs.toml row declares one or more `inputs` is
that row's FAIL
(its module would record no digest of them); a program built from a bench
workload has defines only (`-DNAME`, `-DNAME=VALUE`, `-UNAME`, joined
to the operand: no level, no dialect) and no include directories,
`FLAGS_STR` or libraries, the one rule the replay and the
proof checker apply (`theoremrows.workload_recipe`), and programs.toml
has one row of each name.
*A row of several units* (`theoremrows.units_recipe`, the one rule
both scripts apply; docs/design/TRACKER-THEOREMS.md sections 3.6 and 7) is a
programs.toml row with no `bench` whose `srcs` and `repo_srcs` name two
or more sources, with no generation step and no libraries. Its units,
in link order, are its `srcs` under its `root`, then its `repo_srcs`
(collect.py's order), each named `NAME.c` with `NAME` a Lean identifier,
no two alike; its include directories are its `repo_incs`, then its
`incs` under its `root`; its defines are of the form above. Its `ast`
module defines one constant per unit, `NAMESPACE.NAME`, in link order
(each under `set_option maxRecDepth 200000`: `ast_document%`'s term nests
a `let` for each entry of the unit's frontend type table, and a real
program's unit has thousands, beyond Lean's default of 512), and its statements' units
are the list of them in that order
(`Common.CSpecOf [NAMESPACE.U1, …, NAMESPACE.Un] W FACT`); a list out of
order, a unit missing or extra, or a constant of another name, or not
declared in the `ast` module, refuses both statements. `theorem-ast.py`
compiles each unit by collect.py's argument order (`-O1 -std=gnu17`, the
include directories, the defines, `-c -x c`), from a scratch directory in
which `repo` links to the repository and `cache` to the bench cache
(`$BENCH_CACHE`), every path named through one of them, so each unit's
document is the same wherever the checkout and the cache are; each
unit's record must give the row's include directories and defines as its
preprocessor arguments, and its compile runs without the include-path
variables (`CPATH`, `C_INCLUDE_PATH`, `CPLUS_INCLUDE_PATH`,
`OBJC_INCLUDE_PATH`), its record required to say it read none. A fetched
record's units are read from the bench cache once `bench/fetch.sh
--verify-only` accepts the record, whatever its kind, against this
checkout's `tests/MANIFEST` (whatever `BENCH_MANIFEST` says), and the
record is verified again after the compiles, so a refresh of the cache
in between fails the row. Every file a unit's preprocessing read must be
this repository's (`repo/…`, resolving into it), its row's record's
(`cache/…`, a driver of this repository including a fetched header
included) or a host system header (an absolute name spelled under an
absolute directory of `gcc`'s `#include <...>` search list, the host
compiler `lean-cc`'s intake runs, and resolving under it, or one of the
frontend's bundled headers in the private header cache the compiles are
given); another record's file, a host file elsewhere (an absolute
include of a local SDK's header, a link of the repository's or the
record's pointing outside, an alias of a system header through a link
outside the search list) and a file of the row's own by an absolute
spelling are refused, as is an absolute name whose route passes through
a symbolic link inside this repository. A file a unit's
`__has_include`, `__has_include_next` or `__has_embed` found
(`source.lookups`, #1482) is held to the same rule; an absent lookup is
accepted, the record keeping it, and a record without a well-formed
lookup list (each entry canonical, sorted by its JSON text, each once:
docs/LVCC-COMPILE.md, *The record*, `source`) is refused. A file of this
repository that a unit reads, or a lookup finds, must also be one of
the row's units or of its `inputs` (the same file, after links): an
undeclared header fails the row, since no digest would show it changed
in a build the page compares. Each input must itself be a regular file
resolving into this repository and to no fetched record's file, checked
before it is hashed. When the bench cache contains
the checkout, the innermost of the two decides whether a file is the
repository's, as in `collect.py`. The compiles, the search-list probe
and `bench/fetch.sh` each get an environment built from nothing
(`scripts/tracker/childenv.py`: `PATH`, `HOME`, `LC_ALL=C` and the
variables that program needs: an absolute `TMPDIR`, the frontend's
private header cache for the compiles, the pinned cache and manifest for
`fetch.sh`), and `fetch.sh` counts only with its success output for the
record. A unit whose document depends on the time of the replay
(`__DATE__`, `__TIME__`) or on a source file's modification time
(`__TIMESTAMP__`, which no digest covers) is not reproduced by the
check unless those match. The frontend's own headers, named
`<cfrontend-include>/…`, belong to the pinned frontend and are not
listed. A row of several units the rule refuses is that row's FAIL, the
other rows still checked; a record `tests/MANIFEST` does not name, or a
cache entry for it that is not a real directory, is a FAIL, not a
missing record's SKIP. The module records each unit's
command, source digest and document digest, lists the system headers
of every unit's record once, and has an `Input: SHA  repo/PATH` line for
each of the row's `inputs`, in order, and, for a fetched record's row, a
`Record: PIN  NAME` line, the record's pin in `tests/MANIFEST`; every
unit's source and every input are hashed before and after each unit's
compile, a change refused; its check fails, before any SKIP, if it is
not the row's module (its units in order, their commands, sources and
inputs, its namespace) or a unit or input of this repository is not the
file it records; a record not in the bench cache is a SKIP (under `--gate`, a
FAIL as a missing prerequisite), and a record that does not verify, or
whose sources are not the ones the module records, a FAIL. Whether such
a module, which reproduces a fetched record's text, is committed is for
later PRs (section 3.6's replay; #1555 commits nauty's); the page
attaches its theorem to a result by the rule above (`theorem_of_units`,
#1534). The area
also checks that each statement is a definition of a proposition in the
row's `file` whose value is, as written, the generic statement of its
place applied to the row's unit (or its units, above), its world and a fact, the same for both
(`Common.CSpecOf [M.program] W FACT`, then `Common.MachineSpecOf …`
with the same arguments, `TrackerTheorems/Statements.lean`: those,
`Common`, `TrackerTheorems/Exposes.lean`, the contracts, the world and
the fact are what a reader trusts), with `program` the row's `ast` module's and `W` the row's `world`
module's `world` (or `{}`), whose start is `.main` and whose `libc` is
the row's (that it fits the unit, `Common.WorldFits`, is a conjunct the
proof proves); FACT is `Common.Says W (Common.Piece SEP K S)` or
`Common.Says W (Common.Word LSEP L WSEP N S)`, with literal arguments and
a non-empty S; a proved row names its `math` module, whose import
closure has none of the semantics, and its `fact`, a theorem declared
there that both proofs use, as written (`RUN.mono (Common.says_of_outcome
_ fact)`); and each proof a theorem whose declared type is that
statement, with the standard axioms only (`theorem-proofs.py`, run only
when no module check failed; a row whose module check was a SKIP has its
statements a SKIP too). What both statements share (each statement's
form, the unit, the world, the agreement of the C and machine facts,
and the fact's module) fails both verdicts, checked before either
proof's own check; Lean's exit status counts: only its ordinary
rejection status, 1, with every error it reports a check's own
rejection (an error whose text starts with the tag of a command that
ran, each giving its own FAIL), leaves one proof's PASS beside the
other's FAIL; any other nonzero status (a signal, say) fails both. The
proof stage starts only once the replay gave exactly one verdict per
row, none a FAIL, and its log must hold exactly the verdict owed to each
(program, statement), a PASS or a SKIP. A row with no proofs named yet
(a draft) has every check but the proofs' own: its statements, its math
module's closure and fact, and the world's parts `WorldFits` decides
without the unit (its `libc` among `putchar`, `printf`, `puts`,
`fputs`, `malloc`, `free` and `getchar`, `free` only with `malloc`, not
`getchar` with `fputs`, and a `stdin` exactly when it lists `getchar`,
the bytes of the row's programs.toml `stdin` file, a file git tracks,
compared byte for byte); whether the unit defines a fitting `main` is left to the proof.
What needs no Lean (that a row with proofs names `math` and `fact`, that
its programs.toml row is linked and run, and its `libc`) is checked
first; the math module's closure and the statement and proof checks run
after.
The area also runs it on tables broken one rule at a time (a proof of
the other statement, another module's program, the statements swapped,
no math module, a fact not declared in the named math module, a fact the
proofs do not use, a math module importing the semantics, another world
and an unsupported `libc`), each refused for that rule's reason, and on
draft rows of scratch modules of `fib`'s program, written for the run and
removed after: for the first linked and run programs.toml row of several
units, a scratch `ast` module of its units' constants whose statements list
them in link order (two SKIPs), and lists out of order, with a unit missing
or extra, or with a constant of another name (each refusing both
statements); a world with a `stdin` for a row with no stdin file,
getchar worlds of wc's row whose `stdin` differs from wc's file in its
last byte or is absent (refused) or is exactly its bytes (accepted, a
draft's SKIP), a world whose `libc` is not the
row's, a machine statement whose fact differs from the C statement's in
one literal only, a math module importing the frontend's interpreter
(`LeanCFrontend.Interp.Run`) and nothing else of the semantics, and a C
statement, or a machine statement, declared in a module other than the
row's `file`; each refuses both statements. One proof broken and the
other kept (each way) is that proof's FAIL and the other's PASS. The audit
(`scripts/audit.sh`) covers the library as it covers every tracked Lean
file, textually and semantically; `scripts/Audit.lean` audits every
`TrackerTheorems` module the named roots import. When lean-cc's unit for
a program changes, regenerate its module with `theorem-ast.py` and fix
the proofs.

*General theorems.* A row with `kind = "general"` registers a theorem
whose statement is not one sample run: which inputs it covers is what
its proposition says, and a reader reviews that (below). nauty's
canonical labelling for every graph its driver reads is the motivating
case for this row format. That statement is not provable with today's
generic statement, by conditions of the tracker's model, not of C17
(which gives a hosted program a standard input stream, §7.21.3p7):
`Common.WorldFits` requires the world's `stdin` to be `none` and admits
only worlds whose `libc` lists output functions (`putchar`, `printf`,
`puts`, `fputs`), and `Common.CallsOK` requires every external call an
execution makes (`ExtCallAt`) to be to a function of that list, so a
driver that reads its graph with `getchar` needs input contracts in the
model first. Its `ast` module is generated and checked exactly as a
sample row's (`theorem-ast.py`, rows of several units included), so a
later change of where the module comes from applies to both kinds
alike. Its `statements` are one or two distinct definitions of type
`Prop` in its `file` (not theorems), with no universe parameters: the C
theorem's, then, optionally, the machine-code corollary's. Each must
name `NAMESPACE.General.units` and its place's generic statement
(`Common.CSpecOf` in the first place, `Common.MachineSpecOf` in the
second), and must be listed exactly once in
`scripts/main-statements.txt` with the module of `file`, the module that
declares it, not one that only imports it. Every reader of that list
checks it against one grammar, `scripts/list_grammar.py` (fields
separated by spaces and tabs, lines ending at a line feed; a line with
any other whitespace or control character, such as a CRLF line end, or
naming a statement twice, refuses the list): `scripts/main-theorems.sh`
runs it before reading the list, and `theorem-proofs.py` reads the list
with it. Once listed, `scripts/statement-deps.sh` requires its golden
file in `tests/statement-deps/` and tracks what it depends on, and
`scripts/check-axioms.sh` requires one of three things: a proof here (a
theorem of exactly the statement in `scripts/main-proved.txt`; beside
the statements of the compiler, a closed `Prop` is accepted only if the
module defining it is under `TrackerTheorems`, whatever row, if any,
registers it), a listing in `scripts/main-unproved.txt` (intentionally
unproved), or a registration in `scripts/main-external.txt`
(docs/design/EXTERNAL-PROOFS.md). A registration claims nothing: only a
current record of `scripts/tracker/external-check.py` says an external
proof checks. `theorem-proofs.py` checks the listing even for a row
whose program module's check was a SKIP on this host (`--skip`),
skipping only its Lean checks.

The corollary is optional and, for now, no general row lists it. Its
closure reaches `Compile.compileObj` and the compiler's code, so a change
there to the structure the golden file fingerprints (not, for one, a
bound variable's name) changes that file, and stales a current record of
an external proof of it. A C-only row records the C
theorem only: `Common.CSpecOf`, over the linked program `linkOf` of the
units and the open C semantics' initial states. The machine-code
guarantee, `Common.MachineSpecOf` (over the resolved link with foreign
components and a loaded image's start), is not stated by it, and its
transfer from the C theorem has premises of its own, which the sample
rows' proofs discharge. If it must be tracked, it is to be stated over a
compiler parameter, as the milestone-3 statements are. The generic
statement `Common.CSpecOf` itself reaches only the compiler's option
types, not its code; a particular statement's own world and fact may
add dependencies of their own.

`NAMESPACE.General.units` is a definition in `file`, with no universe
parameters, whose value is, as written, the row's units in link order:
`[NAMESPACE.U1, …, NAMESPACE.Un]` for a row of several units,
`[NAMESPACE.program]` for one, each that constant, declared in the `ast`
module. It lives in the child namespace `General`, so no unit's constant
(`NAMESPACE.NAME`, `NAME` a plain identifier) can be it, whatever the
units are called. A list out of order, or with a unit missing, extra or
of another name, refuses every statement of the row. The checker does
not check where in a statement the units and the generic statement
occur, or any fact form: a general statement's world and fact may depend
on the input (`worldOf G`). A reader reviews the statement's text and
its golden file. So a general row has none of `proofs`, `world`, `libc`,
`math` and `fact`, and any other `kind` is refused. Each statement that
checks is a SKIP of `theorem-proofs.py`: its proof is not that script's.
`--statements PATH` names another list, for that script's tests only;
the verdicts then name that list. The page shows no general row in its
Theorem column. An entry of `scripts/tracker/externals.toml` shows on
the pages of the programs it names (its `programs`), with its status
(current, stale, failed or unchecked), whether or not the statement is a
general row's.

The area tests this on scratch general rows, each with its own
statements list. For the first linked and run row of several units whose
units recipe is accepted, if there is one: both statements listed (two
SKIPs), and the units out of order (both refused). For `fib`, a row of
one unit, whatever the other rows: its C statement alone (one SKIP);
the corollary not listed, listed with another module, naming the list
of units rather than `General.units`, naming `Common.CSpecOf` in its
place, or not listed on a row named with `--skip` (its FAIL beside the C
statement's SKIP, under `--skip` one that says the listing was checked);
a C statement that is a theorem, a predicate of a `Nat` or has a
universe parameter (its FAIL); and a list of units naming another
namespace's `program`, declared in the row's `ast` module (refused). A
statements list naming a statement twice, or with CRLF line ends, is
refused with no verdict. It also tests tables with a general row broken
in one key, or in the pair `math` and `fact` (another `kind`, `proofs`,
`world`, `libc`, `math` alone, `fact` alone, both, three statements, or
one statement twice), each refused before any statement is checked.

## Deployment and security

`.github/workflows/tracker.yml` is triggered whenever CI completes on
`main` (`workflow_run`, which fires for failed and cancelled runs too: its
`current` job then skips the build, so such a tracker run builds and
deploys nothing) and on demand (`workflow_dispatch`, on `main`). It has
no schedule (ledger decision 74) and no pull-request or other push
trigger. A failed or cancelled CI run triggers no build; a tracker run
for an earlier, successful CI run may still publish its own revision
afterwards. A run publishes only its own revision, and only if its final
check passes: the `newer` check. Main need not still be at the revision.
Hosted CI on `main` took longer (30 to 75 minutes in December 2026) than
the usual gap between merges, so the earlier rule, which published only
`main`'s current head, published nothing for a day (2026-12-17 to 18):
every CI run finished after the next merge. Since ledger 200 CI should
take about ten minutes; a tracker build takes about an hour, and builds
run one at a time (below). So a revision may wait for the rest of the
running build, then take about an hour to build, then wait to deploy:
roughly one to two hours behind `main` (an estimate), more after a cold
build. When a pending build is replaced by an older revision's and no
further CI run passes, the page stays at that revision until the next
green CI run or a manual run, whichever revisions the remaining `newer`
checks let publish.

The `newer` check reads, through the API (`gh api`), validating in jq,
before the shell sees them, the answers that decide its verdict (a
malformed one reads as an API error, and an API error never publishes;
deployment rows after the first decisive one are not used, each row being
checked on its own, and a record's older statuses are not used beyond the
shape check):
- `main`'s head (`repos/{owner}/{repo}/git/ref/heads/main`: the ref
  `refs/heads/main`, a commit, a 40-hex SHA). The run's revision equal to
  it publishes, and nothing more is read;
- otherwise, whether the revision is an ancestor of the head (`compare`:
  status `ahead`, with `ahead_by` a positive integer, `behind_by` zero and
  the revision as base and merge base, from a call that succeeded). In the first three
  jobs that is all: they only spare a build or a deploy job that could
  not publish.
- In the deploy job (`FINAL`), the page's revision, from the
  `github-pages` deployments (`deployments: read`; the newest 100, and of
  each the newest 100 statuses), newest first: a row must name the
  `github-pages` environment and a 40-hex SHA, and each status its own
  deployment (`deployment_url`). A record is read by its
  latest status, or, when that is `inactive` (GitHub marks the earlier
  deployments of an environment inactive when a later one's success status
  is created, unless that status sets `auto_inactive` to false), by its newest status
  that is not: that status decides, and one other than a success makes
  the revision unknown.
  A success whose environment URL is this repository's page URL with
  `?revision=` and a 40-hex SHA deployed that revision: the deploy job
  sets the URL so, and only when `deploy-pages` ran. A success whose URL
  is exactly the page URL (from before the URL carried the revision)
  deployed the record's own `sha`, which for a successful deployment of
  the immediately preceding (head-only) workflow was main's head and the
  collected revision. A success with an empty URL is a job
  that deployed nothing, and is passed over, as is the newest record when
  its latest status is unfinished (`pending`, `queued`, `waiting` or
  `in_progress`) and its log URL is a job of this run in this repository
  (`https://github.com/{owner}/{repo}/actions/runs/{run}/job/{job}`): the
  deploy job's own, which GitHub creates when the job starts, so it is
  the newest (if a list ever left it out and began with an earlier
  attempt's unfinished record, that record would be taken for this one).
  Any other record (a failure or error, which may still have deployed;
  another unfinished one, including an earlier attempt of this run; a
  malformed record or URL), or an API error, stops the search with the
  page's revision unknown, as does finding none in those bounds;
- then whether the revision follows the page's: equal to it (a run may
  publish the page's revision again), or `compare` `ahead` as above.

When `main` has moved on and a run cannot read the page's revision,
that run publishes nothing (another run, for `main`'s head or one that
reads the history, may). The
check runs four times, the same script in each job but for `FINAL`
(`tests/tracker_test.py` runs it with a stand-in for `gh` that answers
raw JSON through jq, as `gh --jq` does, and logs the endpoints called):
in a first job, so that a run for a revision not on `main` builds
nothing; after generating, before the upload; in a `ready` job after the
upload, outside the deploy group (below); and last inside the deploy job,
immediately before `deploy-pages`. Builds run one at a time, in one
concurrency group whatever the revision (`cancel-in-progress: false`): the
group never cancels a running build (a manual cancellation or the build's
240-minute timeout still can), and GitHub keeps one pending build, the
one that entered the group last (usually, not always, the latest revision
CI passed: a delayed run of an older revision can replace a newer one),
cancelling the one it replaces. A cancelled pending build has passed only
the first `newer` check (job `current`) and never reaches the later ones;
those decide which of the builds that run may publish. So the builds that follow a series of green CI runs do not
pile up side by side on the shared runners. The group applies to runs of
this version of the workflow; a build already running under the earlier
per-revision groups finishes beside it.

Why the page can only move forward. Deploy jobs are serialised: all of
them are in one concurrency group (`pages`, `cancel-in-progress: false`),
so at most one runs at a time, and none is cancelled midway. The last
check runs inside the deploy job, and `deploy-pages` waits for its
deployment to finish, after which GitHub records the job's success, with
its URL. So a job that passes the check and deploys R has deployed R
before any later deploy job starts and makes its own check. The premise
is that the later job reads that record as final; if its deciding status
(the latest, past any `inactive` ones) is still unfinished, or anything
but a success, the page's revision is
unknown to it, and only `main`'s head publishes. The argument also
assumes that the deployments list is complete and newest first (GitHub
lists them by creation, and each deploy job creates its record when it
starts, so inside the serialised group a later job's record is newer). That later job deploys
only if its revision is `main`'s head (R or a descendant of R, because
`main` only moves forward: it is never force-pushed) or follows R.
Later deployments are therefore of later revisions along `main`: the
page never goes back. A pending deploy job may be replaced by a later
one (GitHub's default for a concurrency group, whatever the revisions);
the later one makes its own check, so this can only delay the page,
never move it back. It can cost a newer revision its deployment, though,
if an older revision's job replaces it; the page then waits for another
run (a dispatched one, or the next CI run's). Re-running only a failed
deploy job would reuse the `ready` verdict of an earlier attempt, so the
deploy job runs only in the attempt in which `ready` ran (`ready`
records `github.run_attempt`): re-running only a failed deploy job
deploys nothing. A re-run that includes `ready` again (after a failed
build, or "Re-run all jobs") makes a fresh check in the new attempt, and
may deploy if the checks pass. To retry a deploy, or to publish a
revision whose deployment was lost so, dispatch a new run
(`workflow_dispatch` on `main`).

The argument is about deployments `deploy-pages` saw finish. If it gives
up instead (its polling times out, or the Pages API keeps failing), it
fails the job and asks Pages to cancel the deployment, but if that request
fails too, the slot is released while the deployment may still be pending
on GitHub's side, and could in principle finish after a later one. Such a
failed deploy job shows on the run. Before dispatching a new run for
`main`'s head (the retry; above), confirm in the repository's Deployments (the
`github-pages` environment) that the outstanding deployment has settled
(finished or cancelled), since a retry that starts while it is pending may
finish before it; after the retry, check that the live `results.json`
names the revision it collected.

The argument holds for runs of this workflow as it now is, and for runs
of the version before it, whose deploy job, in the same `pages` group,
published only `main`'s head (a deployment it made has the page URL with
no query, so its `sha` is read as its revision; above). A run of a
version from before the `pages` group (a re-run of an old run, which
uses the workflow of its own commit) has neither the group nor the final
check, and could publish an older revision: do not re-run such runs, and
let any such run already in flight settle, and with it any Pages
deployment it started (the Pages deployment status, not only the
environment job's), before relying on the page.

It restores CI's Lake cache (`.lake` alone: ci.yml caches elan apart, and
this runner installs elan itself), under CI's key, which names the pinned
container image (`docs/TOOLCHAIN.md`). Lake links lean-cc against the
pinned Lean release's own glibc (its `lib/glibc`), not the image's, so the
cached lean-cc needs no newer glibc at run time than the runner's. When CI
has saved a cache under that key (CI saves it straight after its build,
and a CI-triggered tracker run follows a successful CI run), `lake build lean-cc`
usually rebuilds nothing; Lake rebuilds whatever is out of date, for
example after a change to a C input the key does not hash. Otherwise (a manual run on a
commit CI has not built, or after the cache was evicted) it restores the
newest cache of the same image, toolchain and manifest, or none, and
builds what that lacks on the hosted runner, up to the whole compiler; the
build job's timeout (240 minutes) leaves room for a cold build. It then
saves what it built (`actions/cache/save`, straight after the build, of
`.lake` too) under a key of its own, `tracker-` followed by CI's key for
the commit: so the next tracker run on the commit starts warm. The restore
tries, in order: CI's key for the commit; the tracker's key for the
commit; the newest CI cache of the same image, toolchain and manifest; the
newest tracker cache of those. So an older CI cache is taken ahead of a
newer tracker cache of another commit (and the build then fills in what it
lacks). It never saves under CI's key: that cache would hold lean-cc's
build only, and, keys being immutable, CI could then not save its full
build under it. CI's restore-keys (`lean-...`) never match the tracker's
caches. The save is skipped when the restore hit CI's key or the
tracker's own. It fetches the inputs, collects,
generates, and deploys with `actions/upload-pages-artifact` and
`actions/deploy-pages`. There is no `gh-pages` branch: the results file
is published with the page (`results.json`) and is never committed to
`main`.

- The workflow's permissions are `contents: read`, which is all the
  first three `newer` checks need. Only the deploy job has
  `deployments: read` (its check reads the deployment records), and
  `pages: write` and `id-token: write`, which `deploy-pages` needs.
  Checkout keeps no credentials; the `newer` checks use the run's
  automatic token (`github.token`), and no configured secret is needed;
  every action is pinned by its full commit SHA.
- The pages are static HTML and CSS: no script, no form, no user input,
  nothing loaded from another site, and a content security policy
  (`default-src 'none'; style-src 'self'; img-src 'self'; base-uri
  'none'; form-action 'none'`: the stylesheets and the banner from the
  site itself, nothing else). Every string that comes from a
  tool's output or a data file is HTML-escaped. Only `https:` upstream URLs
  become links. Program names, PR and issue numbers and PLAN anchors are
  validated before they are used in file names or links.
- The results contain the compiler versions, the CPU model, OS and kernel,
  and the diagnostics with sanitised locations. They contain no machine
  identifier, user name or host path (system paths keep theirs, such as
  `/usr/include/stdio.h` or a file under `/usr/lib/gcc/`; Collecting).

Enabling Pages (Settings, Pages, Source: GitHub Actions) is a repository
setting, done by a maintainer.

## Look

The style is the [Lean Kernel Arena](https://arena.lean-lang.org/)'s
(github.com/leanprover/lean-kernel-arena, Apache-2.0): its
`templates/static/style.css` at commit `3b789535`, with the web font
import removed, and the vendored chota.css v0.9.2 (MIT, its licence in
`scripts/tracker/static/LICENSE-chota.txt`). Both are credited in every
page's footer, which links the two licences; the site carries a copy of
the Apache License 2.0 (`static/LICENSE-Apache-2.0.txt`, from `LICENSE`). `tracker.css` holds the tracker's own additions.
The index is headed by the tracker's banner (`static/banner.webp`, a
1200-pixel-wide WebP copy of the original artwork, about 80 KB); the
program pages omit it, to keep their tables in view. Every table's
headings share their column's alignment: numeric columns (class `num`)
are right-aligned in both, text columns left-aligned in both.
