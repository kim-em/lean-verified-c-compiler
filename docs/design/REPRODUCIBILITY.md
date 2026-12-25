# Reproducibility tests (milestone 11, R1)

Status: **design; nothing here is built yet.** This is the design note
that docs/design/HARDENING.md asks for before R1's first PR ("R1.
Reproducibility tests. *Design pending: fixed in its own design note
before its first PR*"). It was written against main `6708021bd`
(25 Dec 2026). It fixes the three points HARDENING.md leaves open: the
exact fixtures, the time-input controls and the stale-record controls.
The mapped-path PRs (R2a onwards) get their own design note, after
Kim's ruling on Q6.

PLAN.md stays the authority (*The compiler*, *Reproducibility*;
*Testing*, item 8). So does HARDENING.md, for the trust
classification (section 3, *Reproducibility*: R1 is tests, not
trusted), the deterministic link domain (section 1) and the exit
criterion (section 7, *Reproducibility*). Where this note and either
of them differ, they win and this note is wrong.

The sources are the host's GCC, GNU ld and GNU ar, used as black boxes,
and lean-cc itself. Section 2 records what they did on 25 Dec 2026.

## 1. What R1 shows, and what it does not

PLAN.md: "Output is byte-identical for identical inputs. Identical
inputs means the same target, toolchain, sysroot, headers, date and
time policy, paths and linker options."

R1 adds a `repro` area to `tests/run.sh`. For the fixtures of
section 3, with the time inputs fixed as section 5 says, it shows:

- **Repetition.** The same build, run twice in the same directory one
  after the other, gives byte-identical outputs.
- **Concurrency.** The same build, run once serially and once with its
  independent steps running concurrently, gives byte-identical
  outputs. The concurrent run starts with an empty frontend cache, so
  the concurrent steps also race to fill it.
- **Working directory.** A compile whose source and operands are all
  absolute gives byte-identical output from two working directories.
  This is the check `reproducible_s` makes today in the `driver` area
  (section 6).
- **Roots.** The same tree, copied to a second root and built there
  with the same relative commands, gives output that differs only
  where a listed expectation says it does, for the stated cause. Each
  listed difference is expected to remain until R2b. The check fails
  in both directions: an unlisted difference fails, and so does a
  listed difference that no longer occurs.

The outputs compared are:

- assembly (`-S`);
- objects (`-c`), with and without `-g`, which include the unit
  records in `.note.vcc.unit`;
- AST records (`-fvcc-ast-record=`);
- archives;
- checked executables (`-fvcc-require-image-check`): a PIE, a non-PIE
  executable and a shared library.

Every link is in HARDENING.md section 1's deterministic link domain,
with one exception. A link with `-Wl,--build-id=uuid` is built twice.
Its two outputs are reported as outside the domain, and are never
claimed identical. The check expects them to differ: if they ever
match, the report is wrong, so the check fails.

R1 does not show:
- identity across hosts (R4);
- identity across roots under prefix maps (R2a to R3, after Q6);
- SQLite (R4, testing item 8).

It does not test a compile under an unfixed time input. Under such an
input, identity is not claimed. Section 5's controls show only that
each fixed input is actually read.

## 2. What lean-cc does today

Observed on 25 Dec 2026 with lean-cc built from `6708021bd`, on the
fixture `tests/fixtures/two-unit` and small sources expanding
`__DATE__`, `__TIME__` and `__TIMESTAMP__`.

**Repetition and concurrency hold already.**
- In one directory, two runs gave identical `-S`, `-c` and `-g -c`
  outputs, and identical checked and unchecked executables.
- Four concurrent `-c` compiles, with and without
  `-fvcc-ast-record=`, gave identical objects and records.

**A link's input names reach its output.** Two checked links of
objects that had identical bytes but different file names gave
executables that differed in exactly those names. A concurrency check
therefore cannot compare two runs that use different file names. That
is why section 4's concurrent run reuses the serial run's names, in the
same directory, after the serial run's outputs have been moved aside.

**Working directory.**
- With an absolute source and no relative operands, `-c` gave
  identical objects from two directories. The unit record keeps the
  sentinel `/` as its working directory.
- The same compile with `-I.` gave different objects, because the
  record keeps the actual directory.
- With `-g`, the objects differed in the compilation directory.

**Roots.** Copies of one source in two directories gave different
assembly throughout. The unit tag, which is in every label, is the
stem plus a hash of the canonical path (HARDENING.md section 2).
So every output built from a copied tree differs today, except the
outputs that contain no unit's code or record.

**Time inputs.**
- With `SOURCE_DATE_EPOCH` set, `__DATE__` and `__TIME__` did not
  depend on `TZ`; GCC also uses UTC there.
- `__TIMESTAMP__` followed the expanding file's mtime and the zone.
  `TZ=XYZ-10`, a POSIX zone string, shifted it by ten hours. So a POSIX
  string fixes the zone without reading any zone data.
- `TZ` naming a missing zone gave UTC, silently.
- A zone under a caller-relative `TZDIR` is read. The `separate-link`
  area already relies on this (tests/run.sh, the `Vcc/Zone` fixture).

**Archives.** The host's GNU ar 2.41 is not deterministic by default.
Two runs of `ar rc` on the same object, one second apart, gave
different archives. `ar rcD` gives deterministic headers. lean-cc does
not write archives itself.

**Shared libraries.** `-shared -fPIC` of a unit that refers to its own
exported object `counter` fails at ld, with `R_X86_64_PC32 … recompile
with -fPIC`, because references to exported data do not yet go through
the GOT (#859, milestone 6's open GOT slice). Section 3's shared
library therefore refers only to its exported functions, and to data
with internal linkage or hidden visibility.

## 3. The fixtures

A directory `tests/repro/` holds the tree `src/` and the runner
`run.sh`. The tree is small, to keep the area cheap: each run builds it
about seven times. It contains:

| File | What it exercises |
|---|---|
| `src/a.c`, `src/b.c` | a copy of `tests/fixtures/two-unit`, the existing fixture, so that `expected.stdout` keeps the run check |
| `src/when.c` | `__DATE__` and `__TIME__` |
| `src/inc/stamp.h`, `src/stamp.c` | `__TIMESTAMP__`, expanded in the header, so that the header's mtime is read, not the source's |
| `src/file.c` | `__FILE__`, with `#include "inc/name.h"` found through `-Iinc`, a relative operand |
| `src/plain.c` | none of the above: the negative controls of section 5 use it |
| `src/lib.c` | a shared library's unit, with an exported function, a hidden function and a static object, so no GOT is needed (section 2) |
| `src/tz/Vcc/Zone` | a copy of a fixed TZif file, `UTC+10` with no transitions, for the `TZDIR` case |

The build is a fixed list of steps. Each step is one lean-cc or ar
command, run from `src/`:

1. `-S` and `-c` of every unit; `-g -c` of `a.c`, `stamp.c` and
   `file.c`; `-c -fvcc-ast-record=` of `a.c`; `-fPIC -c` of `lib.c`.
2. `ar rcD libab.a a.o b.o`.
3. Checked links: a PIE app from `a.o` and `libab.a`'s `b.o`; a
   `-no-pie` app from the same objects; a `-shared` `liblib.so`; and the
   app linked again with `-Wl,--build-id=0x0123456789abcdef`.
4. The link with `-Wl,--build-id=uuid`. It is outside the domain, and
   section 1 says how it is reported.

Each step's outputs are named in the runner's step list, which is the
file set every comparison uses. A comparison reads only those files,
and requires every one to exist and to have been written by this run
(section 6).

## 4. The runs

Every run uses section 5's environment.

- **S1 and S2: repetition.** Remove the outputs, build serially, and
  move the outputs to `out/s1/`. Do the same again into `out/s2/`.
  Compare `s1` with `s2`.
- **P: concurrency.** Point `XDG_CACHE_HOME` at a new empty
  directory. Build with up to four steps at a time, each starting as
  soon as its inputs exist, and with step 3's links running
  concurrently with each other. Move the outputs to `out/p/`, and
  compare them with `s1`. The four-way limit follows the host's rules
  for shared machines.
- **W: working directory.** This takes over `reproducible_s` (section 6).
  Compile `a.c` by its absolute path, with `-S` and with `-c`, once
  from `src/` and once from `src/sub/`, writing absolute outputs.
  Compare the two.
- **R: roots.** Copy `src/` to a second root, and reset its mtimes as
  section 5 says. Run the serial build there, and compare the result
  with `s1` against `tests/repro/roots.expect`.

  That file lists each output as `same` or `differs`. A `differs`
  entry names its cause: the tag; the recorded working directory; the
  compilation directory (`-g`); or a recorded path. Today almost
  everything is `differs (tag)`. R2b, which changes the writers, must
  update the file in the same PR, because a listed difference that no
  longer occurs fails the check.

Each run's report gives one PASS or FAIL line per compared output.
Run R's lines read "differs as expected until R2b (cause)", so the
expected differences can be read from the log. The `uuid` pair gets a
line of its own, which says it is outside the deterministic link
domain.

## 5. Time inputs and their controls

**The fixed environment.** Every run and step sets:
- `SOURCE_DATE_EPOCH=1700000000`;
- `TZ=UTC0`, a POSIX string, so no zone data is read;
- `LC_ALL=C`;
- `HOME` and `XDG_CACHE_HOME` to directories under the area's scratch
  root;
- `TMPDIR` to a directory there, shared by every step, so that the
  concurrent steps share it as a real build would.

`PATH` is the caller's. Every other variable that lean-cc or its
preprocessor reads is unset: `CPATH`, `C_INCLUDE_PATH`, `TZDIR`,
`GCC_EXEC_PREFIX` and `COMPILER_PATH`. Before every build, the runner
sets the mtime of every file in the tree to `@1600000000`
(`touch -h -d`), in both roots. That covers every file that expands
`__TIMESTAMP__`, and more. HARDENING.md section 7 names three time
inputs: the epoch, the mtimes and the zone with its zone data. Each is
fixed here.

**Controls.** Each control changes one input against S1. It shows that
the input is read, so that fixing it is what makes the outputs match:

| Change | Must differ | Must stay identical |
|---|---|---|
| epoch + 86400 | `when.o` | `plain.o`, `stamp.o` |
| `stamp.h`'s mtime + 3600 | `stamp.o` | `when.o`, `plain.o` |
| `TZ=XYZ-10` | `stamp.o` | `when.o` (the epoch is UTC), `plain.o` |
| `TZDIR=tz TZ=Vcc/Zone`, against `TZ=XYZ-10` | nothing: both give `UTC+10` | `stamp.o`; this shows zone data is read and fixed in the `TZDIR` case |
| `TZDIR=tz TZ=Vcc/Zone`, run in both roots | — | `stamp.o` against `stamp.o` (zone data copied with the tree) |

The second-root `TZDIR` case is compared only for the zone's effect:
`stamp.o` still differs by its tag until R2b, so run R's expectations
cover that row.

An unset `SOURCE_DATE_EPOCH` makes the output depend on the clock. It
is outside the fixed domain, so no run compares it.

## 6. The stale-record controls, and what moves

**What moves.** `reproducible_s` and its stand-in compiler controls
(tests/run.sh, under "Reproducibility: identical inputs give
identical bytes", now in the `driver` area) move to the `repro` area,
together with their PASS lines. Run W replaces the function's body; the
stand-in controls are kept and broadened, as below. The other
twice-compiled checks stay where they are, because each tests a
feature of its own and not reproducibility in general:
- `tests/driver/ast-record.sh`'s two compiles with
  `-fvcc-ast-record=`;
- `tests/driver/frozen-ast.sh`'s two checkouts;
- the `separate-link` area's epoch checks.

**Stale outputs cannot pass.** The one comparison function every run
uses, `same_outputs`, starts by removing each listed output. It fails
if any removal fails, if any step exits nonzero, if any listed output
is missing afterwards, or if the bytes differ. The existing stand-in
compiler is extended to the comparison: it is a compiler that exits
with a chosen status, writes nothing, or writes other bytes on its
second call. Its five cases (the control, each call failing, no write
with identical stale files left, different bytes) must each give the
stated verdict. A sixth case checks that a listed output that no step
writes fails as missing.

**Stale records cannot pass.** Every checked link in step 3 runs the
driver's replay, which recompiles each unit from its record. A record
made stale by a changed time input refuses the link. That is the
`separate-link` area's existing `__TIMESTAMP__` checks (tests/run.sh,
"SOURCE_DATE_EPOCH does not fix __TIMESTAMP__"). R1 adds no new check
of that, but relies on it: under section 5's fixed environment, every
checked link of runs S1, S2, P and R must succeed. A refusal there is
a FAIL, not a skipped comparison.

**The expectations cannot go stale.** Run R fails when a listed
difference disappears (section 4). So a change that removes one,
whether R2b or an accident, must update `roots.expect` in the same PR.

## 7. Placement and cost

- **The block.** `tests/run.sh` gets an `if area repro; then … fi`
  block. It calls `tests/repro/run.sh` through the existing sub-harness
  wrapper, as the `debug` area calls `tests/debug/run.sh`.
- **The area list.** `area_list` gains "repro: identical inputs give
  identical bytes (tests/repro): repetition, concurrency, working
  directories, roots against the expectations until R2b, the time
  inputs' controls".
- **Generated and gate files.** `tests/area-lines.json` is
  regenerated for the new block and the moved lines.
  `tests/area-inputs.toml` gains a `repro` entry listing the area's
  inputs (`tests/repro/**`, the driver and the frontend), since an area
  with no entry there reruns on every merge. The merge gate's list of areas (`/var/tmp/gate.sh`'s
  `AREAS`) gains `repro`; that file is the coordinator's, outside the
  repository.
- **CI.** The area runs in CI with the others, which HARDENING.md
  section 7's exit criterion needs.
- **Cost.** About seven builds of eight small units, each a few lean-cc
  calls of under a second, plus about ten checked links. That is a few
  minutes, with at most four processes at a time.

R1 is one PR, not trusted, adding tests only. It changes no driver
code. If the fixtures expose a reproducibility bug, the bug becomes a
separate PR, and R1 lists it as an expected failure only with the
coordinator's ruling.

## 8. Open points (for the coordinator)

- **RO1: archives.** (a) Use `ar rcD`, and record in docs/DRIVER.md
  that deterministic archives need the `D` modifier unless the host's
  ar defaults to it; (b) also build with plain `ar rc`, and report it as
  outside, like `uuid`. Recommendation: (a), plus (b)'s report line,
  since the host's default differs from many distributions' defaults
  and a user would hit it.
- **RO2: how exact the roots check is.** (a) Exact in both directions
  (section 4); (b) unlisted differences only. Recommendation: (a), so
  that R2b's progress is recorded as it lands.
- **RO3: the environment.** (a) Section 5's explicit list, with every
  other variable lean-cc reads unset; (b) `env -i` with a minimal
  `PATH`. Recommendation: (a). (b) would also drop the variables the
  gate's fixed environment sets for the toolchain's location.
- **RO4: the shared library.** (a) Limit `lib.c` to what works without
  the GOT (section 2), and add exported data when #859 lands;
  (b) leave shared libraries out until #859. Recommendation: (a).
