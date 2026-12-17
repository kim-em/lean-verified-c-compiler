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

## Files

| File | Does |
|---|---|
| `scripts/tracker/programs.toml` | the programs: every `bench/run.py` workload (sources, include directories, defines and libraries are taken from `bench/run.py`'s `WORKLOADS`, so the two cannot disagree; the two Lua workloads are one interpreter build), the pinned software of milestone 5 (zlib, expat, inih; library sources only, each compiled with `-c`, configured as their own build systems configure them on x86-64 Linux with glibc 2.34: zlib with `-DHAVE_UNISTD_H -D_LARGEFILE64_SOURCE=1`, expat with `scripts/tracker/config/expat/expat_config.h` instead of the release tarball's), and some small classics |
| `scripts/tracker/classics/*.c` | the classics: hello world and a few small programs of our own (Apache-2.0); `wc.input` is the word count's standard input |
| `scripts/tracker/tomlsubset.py` | reads the subset of TOML the two tables use (Python 3.9 and later; `tomllib` needs 3.11) |
| `scripts/tracker/unblockers.toml` | what unblocks each refusal reason: a table of *unblockers* (a title, a rough order, a PLAN.md section and milestone, open PRs and issues) and *rules* that map a diagnostic (its code, optionally a regex on its message) to one. The first rule that fits wins. Update the `prs` and `issues` when PRs open or merge |
| `scripts/tracker/collect.py` | compiles every program with `lean-cc`, gcc and clang at `-O0`, `-O1`, `-O2`, `-O3` and `-Os` and writes a results file (schema `lvcc-tracker-results/1`) |
| `scripts/tracker/generate.py` | writes the static pages from that results file, the benchmark results files and the unblocker table |
| `scripts/tracker/static/` | the stylesheets (see *Look*) |
| `.github/workflows/tracker.yml` | collects, generates and deploys |
| `tests/tracker_test.py` | unit tests (run by `tests/run.sh`) |

## Collecting

```sh
bench/fetch.sh coremark embench-iot benchmarksgame sqlite lua expat zlib inih
python3 -I scripts/tracker/collect.py --lean-cc .lake/build/bin/lean-cc --out results.json
python3 -I scripts/tracker/generate.py --results results.json --bench bench/results/*.json --out site
```

`collect.py` first verifies the cached inputs it uses (`bench/fetch.sh
--verify-only`). Then it compiles each source of each program separately
with `-c`, with each compiler at each level, and times it (`--reps N`
keeps the fastest of N; the default is 1). A program *compiles* with
`lean-cc` when every unit compiles and, for programs that link (the
benchmarks and the classics), the link succeeds. A classic is also run (with its
`stdin` file, if any), and its standard output and exit status are
compared with gcc `-O1`'s.
Options: `--gcc` (default `gcc`; CI uses `gcc-11`, the pinned baseline;
a compiler given by a path is resolved against the caller's directory),
`--clang auto|none|PATH` (`auto`, the default, uses `clang` on `PATH` if
any; without one the clang columns are empty and the page says so),
`--levels`, `--only a,b`.

The refusal reasons are `lean-cc`'s diagnostics at `-O1` (lines
`FILE:LINE:COL: error: MESSAGE [CODE]`). A header's diagnostic that recurs
in several units is listed once and counted per unit. Locations are shown
relative to the program's `tests/MANIFEST` record or to this repository;
system headers keep their path, and any other path, also inside a
message, is reduced to its file name, so no host path is published. The
driver's summary line (`lean-cc: FILE: outside the slice (N reasons
above)`) is dropped; every other message without a code is kept. The frontend and the intake check in
stages, so a program shows only the reasons of the first stage that
refuses it.

Compile times are measured where the workflow runs (a hosted runner),
not on the pinned machine. They are indicative only, unlike the
protocol's compile-time measurement (`docs/BENCHMARKS.md`, *Compile
time*).

## Runtime and code size

These come from `bench/run.py` results files (`docs/BENCHMARKS.md`), given
with `--bench`. Each file is keyed by its compiler (`lean-cc`, `gcc`,
`clang`, from `cc` and `cc_version`) and its `-O` level. A timed file
gives runtimes and sizes, and a `--size-only` file gives sizes only. The
page shows `lean-cc -O1`'s median against each baseline level, and its
total loadable size (`exe.load_memsz`) against gcc `-O1` and `-Os`. A
ratio is shown only between two files of the same protocol version, the
same inputs (`protocol.inputs`) and the same build of the workload
(`build_id`), with the same OS and C library release; a runtime ratio also
needs both files in target mode, the workload's same arguments, and the
same host (machine identity, CPU, kernel, pinned CPU). A pair that does
not match shows no ratio, and each program page lists the files it read,
with their mode and host. The runtime and size columns appear once a
`lean-cc` results file is given. Until
a `lean-cc` results file exists, these columns are empty and the program
pages show the baselines.

## Unblockers

The index lists every unblocker that some refused program needs, sorted by
`order`. *Programs* counts the programs with at least one reason of that
kind, and *only blocker* the programs for which it is the only remaining
kind, as far as the first refusing stage shows. A reason is a diagnostic
code with its message, with quoted identifiers masked (`function '…' is
variadic`), so the same refusal in different functions is one row.
`tests/tracker_test.py` checks that every intake code in the Lean sources
has a catch-all rule, so a new code fails the tests until it is mapped.
A code from lean-c-frontend without a rule goes to the `frontend`
unblocker, and a refusal with no code goes to `unclassified`.

## Deployment and security

`.github/workflows/tracker.yml` runs when CI completes successfully on
`main` (`workflow_run`), and on demand (`workflow_dispatch`, on `main`).
It has no pull-request or other push trigger. A newer run that publishes
cancels an older one; a run for a failed or cancelled CI run publishes
nothing and is in a concurrency group of its own, so it cancels nothing. It restores CI's Lake cache (`.lake` alone; ci.yml caches elan apart)
and never saves one, with ci.yml's key (which
names the pinned container image, `docs/TOOLCHAIN.md`). Lake links
lean-cc against the pinned Lean release's own glibc (its `lib/glibc`),
not the image's, so the cached lean-cc needs no newer glibc at run time
than the runner's. When CI has saved the
cache for that commit (the usual case after a successful CI run), `lake
build lean-cc` rebuilds nothing. A manual run before CI has finished, or
after the cache was evicted, restores an older cache (or none) and
rebuilds what changed on the hosted runner. It fetches the inputs, collects,
generates, and deploys with `actions/upload-pages-artifact` and
`actions/deploy-pages`. There is no `gh-pages` branch: the results file
is published with the page (`results.json`) and is never committed to
`main`.

- The workflow's permissions are `contents: read`. Only the deploy job
  has `pages: write` and `id-token: write`, which `deploy-pages` needs.
  Checkout keeps no credentials, no secret is used, and every action is
  pinned by its full commit SHA.
- The pages are static HTML and CSS: no script, no form, no user input,
  nothing loaded from another site, and a content security policy
  (`default-src 'none'; style-src 'self'`). Every string that comes from a
  tool's output or a data file is HTML-escaped. Only `https:` upstream URLs
  become links. Program names, PR and issue numbers and PLAN anchors are
  validated before they are used in file names or links.
- The results contain the compiler versions, the CPU model, OS and kernel,
  and the diagnostics with sanitised locations. They contain no machine
  identifier, user name or host path.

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
