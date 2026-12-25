# Reproducibility tests (milestone 11, R1)

Status: **design; nothing here is built yet.** This is the design note
that docs/design/HARDENING.md asks for before R1's first PR ("R1.
Reproducibility tests"). It was written against main `6708021bd`
(25 Dec 2026). It fixes the three points HARDENING.md left open: the
exact fixtures, the time-input controls and the stale-record controls.
The coordinator ruled its open points RO1 to RO4 on 25 Dec (section 8).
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
section 3, in section 5's fixed environment, it shows four things.

- **Repetition.** The same build, run twice in the same directory, one
  run after the other, gives byte-identical outputs.
- **Concurrency.** The same build, run once serially and once with its
  independent steps running concurrently, gives byte-identical
  outputs. The concurrent run starts with an empty frontend cache. Its
  first wave of compiles is released together, so that those compiles
  start against the empty cache at the same time.
- **Working directory.** A compile without `-g`, whose source is
  absolute and which has no relative operand and no include-path
  variable, gives byte-identical `-S` and `-c` output from two working
  directories. One leg writes to an absolute output path and the other
  to a relative one. This is the check `reproducible_s` makes today in
  the `driver` area (section 6).
- **Roots.** The same tree, copied to a second root and built there
  with the same relative commands, gives output whose comparison with
  the first root's matches a checked-in list of expectations, output by
  output.
  - Each output is listed as `same` or `differs`. Whether the listed
    differences are to go is Kim's open question on reproducibility
    across build directories (ledger 226, block 4; HARDENING.md Q6).
    If the ruling asks for identity across roots, R2a to R3 remove
    them, and each such PR updates the list. If it does not, they stay,
    and the list records them as the documented behaviour. R1 is the
    same under both outcomes.
  - The check fails in both directions. An output listed `same` must
    be identical, and one listed `differs` must differ.
  - For assembly, the stated cause is also checked: replacing the
    first root's tags and root path by the second's must make the two
    files identical. For binary outputs, the cause is explanatory only.

The outputs compared are:
- assembly (`-S`);
- objects (`-c`), with and without `-g`. These include the unit
  records, in `.note.vcc.unit`;
- AST records (`-fvcc-ast-record=`);
- archives;
- checked linked artifacts (`-fvcc-require-image-check`): a PIE, a
  non-PIE executable and a shared library.

Every compared link is in HARDENING.md section 1's deterministic link
domain. A link with `-Wl,--build-id=uuid` is outside that domain. It
is built twice, apart from the compared build. It is never compared
for a verdict, and the report always says that it is outside the
domain.

R1 does not show:
- identity across hosts (R4);
- identity across roots under prefix maps (R2a to R3, after Q6);
- SQLite (R4, testing item 8);
- identity of an output whose translation-time expansion, or whose
  recorded date and time, follows the clock. That happens when
  `SOURCE_DATE_EPOCH` is unset. Section 5's controls only show that
  each fixed input is actually read, and that it gives the expected
  values.

## 2. What lean-cc does today

Observed on 25 Dec 2026 with lean-cc built from `6708021bd`. The inputs
were the fixture `tests/fixtures/two-unit` and small sources that
expand `__DATE__`, `__TIME__` and `__TIMESTAMP__`. Each expansion was
read from the strings in `-S` output.

**Repetition and concurrency, as far as they were observed.**
- In one directory, two serial runs of each of these gave identical
  outputs:
  - `-S`, `-c`, `-g -S` and `-g -c` of `a.c`;
  - an unchecked link of `a.o` and `b.o`;
  - a checked link of `a.o` and `b.o`.
- Two concurrent runs of the same `-S`, `-c` and `-g -c` compiles, in
  one directory, writing to different directories, gave identical
  outputs.
- So did four concurrent `-c` compiles of `a.c` with
  `-fvcc-ast-record=`, for both the objects and the records.
- The frontend's cache was already filled each time. Nothing has yet
  been observed with an empty cache.

**A link's input names reach its output.** Two checked links were run:
- `-fvcc-require-image-check ra1.o rb1.o -o app1`;
- `-fvcc-require-image-check ra2.o rb2.o -o app2`.

`ra1.o` and `ra2.o` were byte-identical, and so were `rb1.o` and
`rb2.o`. The two executables differed in two bytes, both in `.strtab`:
the names of the input objects, in the symbol table. The build-ID notes
were identical.

So a concurrency check cannot compare two runs that use different file
names. That is why section 4's concurrent run reuses the serial run's
names, in the same directory, after the serial run's outputs have been
moved aside.

Whether the input names belong in the output is not settled here. Like
the recorded absolute paths below, it is part of Kim's open question
on reproducibility across build directories (ledger 226, block 4). If
the ruling asks for identity across roots, a later PR maps or drops
these names. If it does not, they are part of the paths that PLAN.md
counts among the identical inputs. Either way, R1 keeps them fixed
within a root and lists their difference across roots in
`roots.expect`.

**Working directory.**
- With an absolute source and no relative operand, `-c` gave identical
  objects from two directories. The unit record keeps the sentinel `/`
  as its working directory.
- The same compile with `-I.` gave different objects, because the
  record then keeps the actual directory.
- With `-g`, the objects differed in the compilation directory.

Whether these recorded directories should differ is ledger 226,
block 4, as above. R1 describes today's behaviour, and does not assume
either outcome.

**Roots.** Copies of one source in two directories gave different
assembly. The unit tag is the stem plus a hash of the canonical path
(HARDENING.md section 2). It prefixes the internal symbols, the
generated local labels and the section anchors, but not the external
symbols such as `main`. The unit note can also differ on its own,
because it records paths. So almost every output built from a copied
tree differs today.

**Time inputs.**
- With `SOURCE_DATE_EPOCH=1700000000`, `__DATE__` and `__TIME__` were
  `"Nov 14 2023"` and `"22:13:20"` whatever `TZ` said. GCC also uses
  UTC there.
- `__TIMESTAMP__` followed the expanding file's mtime and the zone.
  - With `TZ=UTC`, a file with mtime `@1600000000` gave
    `"Sun Sep 13 12:26:40 2020"`.
  - With `TZ=Australia/Sydney`, the same file's expansion was ten
    hours later.
- The pinned frontend reads `TZ` only as a zone name, which it looks up
  in the zoneinfo directories (`TZDIR` first), or as `:path`.
  - A POSIX zone string such as `UTC0` or `XYZ-10` is looked up as a
    name. No such file exists, so `__TIMESTAMP__` gave the placeholder
    `"??? ??? ?? ??:??:?? ????"`.
  - So did a zone name that does not exist.
  - Section 9 records this as a pre-existing difference from GCC, whose
    C library accepts POSIX strings.
- A zone file under `TZDIR` is read, whether `TZDIR` is absolute or
  relative. With `TZDIR=tzd TZ=Vcc/Base`, a copy of `Etc/GMT-10` gave
  `"Sun Sep 13 22:26:40 2020"`. The `separate-link` area already relies
  on such a fixture (tests/run.sh, the `Vcc/Zone` cases).

**Archives.** The host's GNU ar 2.41 is not deterministic by default.
Two runs of `ar rc` on the same object, one second apart, gave
different archives. `ar rcD` writes fixed member headers. lean-cc does
not write archives itself.

**Shared libraries.** `-shared -fPIC` of the fixture's `b.c` fails at
ld, with "relocation R_X86_64_PC32 against symbol `counter` can not be
used when making a shared object". `b.c` refers to its own exported
object `counter`. References to exported data do not yet go through
the GOT (#859, milestone 6's open GOT slice). Section 3's shared
library therefore refers only to exported functions, and to data with
internal linkage. It has no hidden definition either. The checked
shared link refuses one, because GNU ld makes it a local symbol, which
the check does not yet support (#245).

## 3. The fixtures

The directory `tests/repro/` holds the tree `src/`, the zone files
`tz/`, the expectations `roots.expect` and the runner `run.sh`. The
runner never builds in the checked-in tree. It copies `src/` and `tz/`
into fresh scratch roots under the area's output directory, and builds
there.

| File | What it exercises |
|---|---|
| `src/a.c`, `src/b.c` | a copy of `tests/fixtures/two-unit`, with its `expected.stdout` and `expected.exit` (49) |
| `src/when.c` | `__DATE__` and `__TIME__`, returned by `const char *when(void)` |
| `src/inc/stamp.h`, `src/stamp.c` | `__TIMESTAMP__`, expanded in the header, so that the header's mtime is the one read |
| `src/inc/name.h`, `src/file.c` | `__FILE__`, expanded in `name.h`, which `file.c` includes as `"name.h"`. That name resolves only through `-Iinc`, a relative operand. The expansion is the spelling `inc/name.h` |
| `src/times.c` | a `main` that prints `when()`, `stamp()` and `file_name()`, one per line |
| `src/plain.c` | none of the above. The negative controls use it |
| `src/lib.c` | a shared library's unit: an exported function, a static function and a static object, so that no GOT is needed (section 2). A hidden definition is left out: the checked shared link does not yet support one (#245) |
| `tz/Vcc/Base`, `tz/Vcc/Plus10` | TZif files: a copy of `UTC`, and a copy of `Etc/GMT-10` (ten hours east) |
| `src/times.expected` | `times`' expected output under section 5's environment |

The build is a fixed list of steps. Each step is one lean-cc or ar
command, run from `src/`, with an explicit and distinct output:

1. **Compiles.**
   - `-fPIE -S` of every unit, to `NAME.s`.
   - `-fPIE -c` of every unit except `lib.c`, to `NAME.o`.
   - `-fPIE -g -c` of `a.c`, `stamp.c` and `file.c`, to `NAME.g.o`.
   - `-fPIE -c -fvcc-ast-record=a.rec` of `a.c`, to `a.r.o`.
   - `-fno-pie -c` of `a.c` and `b.c`, to `NAME.np.o`.
   - `-fPIC -c` of `lib.c`, to `lib.pic.o`.
   - `-Iinc` is given to the compiles of `file.c` only.
2. **The archive.** `ar rcD libb.a b.o`.
3. **Checked links.**
   - `app` (`-pie`): `a.o` and `libb.a`.
   - `app.np` (`-no-pie`): `a.np.o` and `b.np.o`.
   - `times` (`-pie`): `times.o`, `when.o`, `stamp.o` and `file.o`.
     Its replay therefore recompiles the time-dependent units.
   - `liblib.so` (`-shared`): `lib.pic.o`.
   - `app.bid` (`-pie -Wl,--build-id=0x0123456789abcdef`): the inputs
     of `app`.
4. **Runs.**
   - `app` and `app.np` run, and their stdout and exit status are
     compared with `expected.stdout` and 49.
   - `times` runs, and its stdout is compared with `times.expected`.
   - Each artifact's ELF type is checked: `DYN` with an interpreter for
     the PIEs, `EXEC` for `app.np`, and `DYN` without an interpreter
     for `liblib.so`.
   - `app.bid`'s build-ID note must be `0123456789abcdef`.

The build's output list is the files those steps name, the step-4
outputs included. Every comparison reads exactly that list.

The `uuid` link (`-pie -Wl,--build-id=uuid`, the inputs of `app`) is
not a step of the build. It is run twice on its own, after S1, and only
reported (section 4).

## 4. The runs

Every run uses section 5's environment and order.

- **S1 and S2: repetition.** In a fresh root, build serially and move
  the outputs to `out/s1/`. Build again, serially, and move the outputs
  to `out/s2/`. Compare `s1` with `s2`, expecting identity.
- **P: concurrency.** Point `XDG_CACHE_HOME` at a new empty directory.
  - Release every step-1 compile at once: each job waits on one shared
    barrier, a file that the runner creates after starting them all.
    At most four jobs run, and the rest of step 1 follows as slots
    free.
  - Then run steps 2 to 4, each step as soon as its inputs exist,
    with step 3's links running concurrently.
  - Move the outputs to `out/p/`, and compare them with `s1`,
    expecting identity.

  The barrier makes the first compiles start together. It does not
  prove that they overlap inside the cache's population. The run's
  report says so.
- **W: working directory.** This takes over `reproducible_s`
  (section 6).
  - Compile `src/a.c` by its absolute path, with `-S` and with `-c`,
    without `-g`.
  - Do it once from `src/`, writing to an absolute output path, and
    once from `src/sub/`, writing to a relative one.
  - Compare the two, expecting identity.
- **R: roots.** In a second fresh root, at a different absolute path,
  run the serial build. Compare each output with `s1`'s against
  `roots.expect`.
  - The file has exactly one line per output on the build's output
    list, in the form `OUTPUT same` or `OUTPUT differs CAUSE`.
  - The causes are `tag`, `cwd` (the recorded working directory),
    `compdir` (`-g`'s compilation directory) and `path` (another
    recorded path).
  - A missing, duplicated or unknown line fails the run.
  - Today almost every output is `differs tag`.
- **U: outside the domain.** After S1, link `app.uuid1` and `app.uuid2`
  with `-Wl,--build-id=uuid`. Each link must succeed. The report says
  "outside the deterministic link domain (--build-id=uuid), not
  compared", whatever the bytes are. In the same way, `ar rc` (no `D`)
  writes `libb.rc1.a` and `libb.rc2.a`, and the report says "outside:
  ar without D writes the time and owner into member headers, not
  compared" (RO1).

**The report.** Each comparison gives one line. In run R these are:
- `PASS … identical, as listed` for an output listed `same`;
- `PASS … differs as listed (CAUSE)` for one listed `differs`;
- `FAIL … now identical: roots.expect lists a difference` for an
  unexpected equality;
- `FAIL … differs: roots.expect lists it as the same` for an
  unexpected difference.

**Changing `roots.expect`.** A PR that removes a listed difference
fails R until it edits the file. Such an edit is allowed only when the
PR says which of its changes removed the difference and why that is
intended, as the mapped-path PRs would if ledger 226 asks for
identity across roots. A regression that removes a difference, for
example by dropping a recorded field, is fixed instead, and the file
stays as it is.

## 5. Time inputs and their controls

**The fixed environment.** Every step runs with:
- `SOURCE_DATE_EPOCH=1700000000`;
- `TZDIR` set to the scratch root's `tz/`, and `TZ=Vcc/Base`;
- `LC_ALL=C`;
- `HOME` and `XDG_CACHE_HOME` set to directories under the area's
  scratch directory;
- `TMPDIR` set to one directory there, which every step shares, so
  that concurrent steps share it as a real build would.

`PATH` is the caller's, with its relative entries removed, so that tool
lookup does not change with the working directory. These variables are
unset:
- `CPATH`, `C_INCLUDE_PATH` and `LIBRARY_PATH`;
- `GCC_EXEC_PREFIX` and `COMPILER_PATH`;
- `DEPENDENCIES_OUTPUT` and `SUNPRO_DEPENDENCIES`;
- `VCC_OBJDUMP`.

**Order.** For every build, and every control:
1. copy the fixture tree into a fresh scratch root;
2. set the mtime of every file in it to `@1600000000`
   (`touch -h -d`);
3. apply the control's one change;
4. build.

HARDENING.md section 7 names three time inputs: the epoch, the mtimes
of the files that expand `__TIMESTAMP__`, and the zone with the zone
data it reads. All three are fixed here. Step 2 covers more files than
the `__TIMESTAMP__` ones.

**Values.** Under the fixed environment, `times` prints:
- `Nov 14 2023 22:13:20`;
- `Sun Sep 13 12:26:40 2020`;
- `inc/name.h`.

`times.expected` holds those lines. The step-4 run checks them, and so
do the controls below. Each control reads the changed value from its
`-S` output and from `times`' run.

**Controls.** Each control changes one input against S1. It shows that
the input is read, so that fixing it is what makes the outputs match,
and that it gives the right value:

| Change | Expected value | Must differ from S1 | Must stay identical |
|---|---|---|---|
| epoch `1700086401` | `Nov 15 2023 22:13:21` | `when.s`, `when.o` | `plain.o`, `stamp.o` |
| `stamp.h`'s mtime `@1600003600` | `Sun Sep 13 13:26:40 2020` | `stamp.s`, `stamp.o` | `when.o`, `plain.o` |
| `TZ=Vcc/Plus10` | `Sun Sep 13 22:26:40 2020` | `stamp.s`, `stamp.o` | `when.o` (the epoch is UTC), `plain.o` |
| `tz/Vcc/Base`'s bytes replaced by `Plus10`'s, with `TZ` and `TZDIR` unchanged | `Sun Sep 13 22:26:40 2020` | `stamp.s`, `stamp.o` | `when.o`, `plain.o` |

The last row shows that the zone data itself is read, and not only the
zone's name. In run R, the second root has its own copy of `tz/`, so
the same row also runs there. Its `times` output must equal the first
root's, line for line. `stamp.o` still differs between the roots by its
tag, and `roots.expect` covers that.

## 6. The stale-record controls, and what moves

**What moves.** These move from the `driver` area to the `repro` area,
with their PASS lines:
- `reproducible_s`, under "Reproducibility: identical inputs give
  identical bytes" in tests/run.sh;
- its stand-in compiler controls.

Run W replaces the function's body. The stand-in controls are kept and
broadened, as below.

The other checks that compile twice stay where they are, because each
tests a feature of its own and not reproducibility in general:
- `tests/driver/ast-record.sh`'s two compiles with
  `-fvcc-ast-record=`;
- `tests/driver/frozen-ast.sh`'s two checkouts;
- the `separate-link` area's epoch and `__TIMESTAMP__` checks.

**Fresh outputs.** One helper, `produce`, runs a build.
- Before any step runs, it removes every output on the list, and it
  fails if a removal fails.
- It fails if any step exits nonzero, or if any listed output is
  missing afterwards.

Separate helpers then state the relation. `same A B` passes when `cmp`
exits 0. `differ A B` passes only when `cmp` exits 1, as
`tests/driver/frozen-ast.sh`'s `differ` does. Any other status is a
FAIL in either helper, since the files were not compared.

The existing stand-in compiler is extended to these helpers. It is a
compiler that exits with a chosen status, writes nothing, or writes
other bytes on its second call. Each of these cases must give the
stated verdict:
1. the control, which must pass;
2. the first call fails;
3. the second call fails;
4. no write, with identical stale files left in place;
5. different bytes;
6. a listed output that no step writes, which must fail as missing;
7. an unreadable output, for which `same` and `differ` must both fail;
8. against a stand-in `roots.expect`, an unexpected equality and an
   unexpected difference, each of which must fail.

**Replay under the fixed inputs.** Every checked link of step 3 runs
the driver's replay. The replay recompiles each unit from its record
and refuses the link if the assembly differs. `times`' link replays
`when.o` and `stamp.o`.
- Under section 5's fixed environment, every checked link of runs S1,
  S2, P and R must succeed. A refusal there is a FAIL, not a skipped
  comparison.
- When a record becomes stale is the `separate-link` area's subject,
  and R1 does not repeat it. A record keeps the `__DATE__` and
  `__TIME__` pair it used, so a changed epoch alone does not make it
  stale. A changed mtime or zone makes it stale only when the changed
  `__TIMESTAMP__` reaches the assembly (HARDENING.md section 2;
  tests/run.sh, "SOURCE_DATE_EPOCH does not fix __TIMESTAMP__").
- R1 adds one control of its own. After the `stamp.h` mtime control's
  build, `stamp.h`'s mtime in that control's root is set back to
  `@1600000000`, and `times` is relinked there from the control's
  objects. The link must be refused as stale. This shows that `times`'
  own replay reads the header's mtime.

## 7. Placement and cost

- **The block.** `tests/run.sh` gets an `if area repro; then … fi`
  block. It calls `tests/repro/run.sh` through the existing sub-harness
  wrapper, as the `debug` area calls `tests/debug/run.sh`.
- **The area list.** `area_list` gains "repro: identical inputs give
  identical bytes (tests/repro): repetition, concurrency, working
  directories, roots against the expectations, and the
  controls of the time inputs".
- **`tests/area-lines.json`** is regenerated for the new block and
  the moved lines.
- **`tests/area-inputs.toml`** gains a `[[area]]` entry for `repro`.
  - It follows the convention of the other end-to-end areas: the
    transitive closure of `Driver.Main`, the pins and the toolchain,
    `tests/run.sh`, and `tests/repro/**`.
  - `tests/repro/run.sh` is registered as a reviewed script edge
    (`scripts/regate_plan.py`).
  - Without that entry, the planner's manifest check reports an
    error.
- **The merge gate.** Its list of areas (`/var/tmp/gate.sh`'s `AREAS`)
  gains `repro`. That file is the coordinator's, outside the
  repository.
- **CI.** The area runs in CI with the others, which HARDENING.md
  section 7's exit criterion needs.
- **Cost.** There are eight C units. Each build is 25 compiles, one
  archive, five checked links and four runs. The area runs eight
  builds: S1, S2, P, R, the R-root zone row and the three other
  controls (the controls rebuild only what they change, but are
  counted whole). On top of that come W's four compiles, U's two links
  and the stand-in cases. That is about 200 compiles and 40 checked
  links, each a second or two: a few minutes in all. At most four
  runner jobs run at a time. Each job can start its own `gcc`, `as` and
  checker.

R1 is one PR. It is not trusted, and it adds tests only: no driver code
changes. If the fixtures expose a reproducibility bug, the fix is a
separate PR. R1 lists the bug as an expected failure only with the
coordinator's ruling.

## 8. Rulings (the coordinator, 25 Dec 2026)

- **RO1: archives.** (a) The fixtures use `ar rcD`. The R1 PR records
  in docs/DRIVER.md that deterministic archives need the `D` modifier
  unless the host's ar uses it by default. Plain `ar rc` also gets
  (b)'s report line, as outside, and is not compared (run U).
- **RO2: how exact the roots check is.** (a) Exact in both
  directions (section 4).
- **RO3: the environment.** (a) Section 5's explicit list, with every
  other variable that lean-cc reads unset.
- **RO4: the shared library.** (a) `lib.c` is limited to what works
  without the GOT and without hidden definitions (section 2).
  *Note, 25 Dec 2026:* when #859 lands, `lib.c` gains an exported
  object that it refers to, and when #245 lands, a hidden definition.
  The PR that lands each one extends the fixture.
- **Paths and file names across roots.** Not ruled here: ledger 226,
  block 4, is Kim's. Sections 1, 2 and 4 state both outcomes.

## 9. Found while writing this note

- **POSIX `TZ` strings.** Under the pinned frontend, a `TZ` such as
  `UTC0` or `EST5EDT` gives `__TIMESTAMP__` the placeholder, where GCC's
  C library applies the rule. The cause is that the toolchain's
  `Std.Time` reads `TZ` only as a zone name or a `:path`. This is a
  pre-existing compatibility gap, outside R1, which avoids it with
  TZif fixtures. It is filed with the note's PR as a follow-up for the
  frontend.
