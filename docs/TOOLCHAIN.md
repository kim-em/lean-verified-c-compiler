# Toolchain

## Lean

`leanprover/lean4:v4.38.0-rc2`, recorded in `lean-toolchain`.

This checkout and the revisions it pins of the other three
repositories (`lean-hardware-float`, `lean-c-frontend`,
`lean-verified-asm`) and of Kraken build together on this toolchain, in
one Lake process. Producer branches can be ahead of these pins, so an
interface a producer publishes later is adopted by a separate repin. The
CFrontend repin moved the frontend to its `main` (the rename to
`LeanCFrontend`, the pinned environment and the freeze); the rest of the
frontend's milestone 16 API (`elaboratePinned`, the occurrence list with
origins, the sidecar resolver) comes with a later repin to the frontend
commit that completes milestone 16 (PLAN.md, *Coordination*). The toolchain is bumped
only for all four repositories and Kraken at once (PLAN.md, *Ground rules*).

## Dependencies

The whole dependency graph is pinned by commit in `lake-manifest.json`.
Dependencies are fetched from their public GitHub repositories, never
through local paths. Bumping a pin is an ordinary commit that CI checks,
and only to commits on the producer's `main` with green CI. (Until its
milestones 3 and 4 reached its `main`, `lean-c-frontend` was pinned, at the
human's request, to its pull-request branch `m4-expr`; it is now on `main`.)
For the port to `lean-hardware-float`'s value-type API (its release
`v4.38.0-rc1-patch1`, `cc7213ac`), two pins are on the producers' port
commits until those reach their `main` (`lean-c-frontend` is on its `main`, `d52be3b9`):
`lean-verified-asm` on its branch
`hwfloat-value-types` (`4bd7a3c3`), and Kraken on its branch
`prep/hwfloat-value-types` (`ced3a53d`, a child of its `integration`
`35c1bf14`), the revision that `lean-verified-asm` commit pins too.
`lean-hardware-float` is at `c992de6c`, its release `v4.38.0-rc2-patch1`
(the value-type API of `cc7213ac`, unchanged, with faster x87 and binary128
literals, lean-hardware-float#99). Kraken and `lean-verified-asm` pin
`cc7213ac`; Lake takes this repository's requirement, so the whole workspace
builds against `c992de6c`. The toolchain bump to `v4.38.0-rc2` moved no other
pin: Lake builds every package with this repository's toolchain, and the
pinned `lean-c-frontend`, `lean-verified-asm` and Kraken commits build on
`v4.38.0-rc2` unchanged. Their own `lean-toolchain` files still name
`v4.38.0-rc1`, which only their standalone builds use. Each producer's
`main` is on `v4.38.0-rc2` (`lean-verified-asm` `39ae2b66`; Kraken branch
`prep/v4.38.0-rc2`, `385120a3`), and moving to them is an ordinary repin.

A dependency's Lake package name is what `lakefile.toml` requires and what
names its checkout under `.lake/packages/`: `LeanCFrontend` for
`lean-c-frontend` (renamed from the repository's name; its library and
namespace are `LeanCFrontend` too), `lean-verified-asm` for
`lean-verified-asm` (renamed from `lean-x86-64-asm` in its milestone 13;
its libraries are `VerifiedAsm`, the architecture-neutral core, and
`X86Asm`, formerly `LeanX86Asm`), and `hardwarefloat` for
`lean-hardware-float` (formerly `lean-x86-float`, required as `x86float`
until Kraken switched to `hardwarefloat`; issue #60).

| Dependency | Source | Pin | Status |
|---|---|---|---|
| Lean core and `Std` | the toolchain | `v4.38.0-rc2` | in use |
| `lean-c-frontend` | `main` of `github.com/kim-em/lean-c-frontend` (Lake package `LeanCFrontend`) | `d52be3b9bc7a257895d0cbf7c3658913427cec4d` (its `main` after lean-c-frontend#324, its port to the lean-hardware-float value-type API, through #633 (its #625, #626 and #603, in #630: escape diagnostics where GCC 14 reports them, and `Syntax.parseTextFullWithProvenance`, with which the driver lexes and parses the text a second time whenever the built-in preprocessor gives its provenance, refusing the unit when either run rejects and showing that run's diagnostics unless only the text's own reject (`Driver/Frontend.lean`), with the differences from GCC 14's positions that remain tracked in lean-c-frontend#634; its #629, in #632: an address sum in a static initialiser that reduces to an integer, which converted to a pointer is now an integer-valued pointer; its #628, in #633: the identifier characters of C11 Annex D.1 (and U+FD3E and U+FD3F, as GCC 14 takes them), UCNs in skipped groups and a literal's escapes by its expansion site; #627: the `lean-cfront` command's JSON round trip and usage errors, which this repository does not run), after #624 (its #619: a link may mark complete entries of separate units' definitions that are compatible though not the same type, `Composite.linkedCompatible`, which the intake refuses as it refuses `linkedForward`; its #601 and #602: delimited escapes and GNU escapes, toward GCC 14's handling, and UCNs in preprocessing numbers, with invalid constant suffixes diagnosed, and, for C23, standard attributes between `struct`, `union` or `enum` and a tag declared without a body (`struct [[...]] S;`), only in a declaration of the tag alone; #608: the typed-source format, which this repository does not read; #609: Valkey tests; the rest performance work and status), after #597 (its #594: `__has_include_next` in the main file is `__has_include`, as GCC has it; its #595: only a successful read answers whether a file exists, so a failed read no longer changes a later `__has_include`), after #572 (its #571: `__LINE__` after a skipped include, by `#pragma once`, an include guard or `#import`, as a file's last line); #563 (its #555) decides `__alignof__` of pointer offsets that fold to 0 by type in the cases it knows, as GCC does, and refuses, `unsupported.alignof-expr`, those where GCC 14 is ambiguous; on toolchain `v4.38.0-rc2`; the library and namespace `LeanCFrontend` since lean-c-frontend#221) | in use: the driver elaborates C input with it, and `VerifiedCCSpec/Frontend/Slice.lean` checks its AST against the first slice, after the frontend's own `WellTyped` checker (`LeanCFrontend.Check.checkWellTyped`) accepts it. Its AST is not yet stable |
| `lean-verified-asm` (formerly `lean-x86-64-asm`) | branch `hwfloat-value-types` of `github.com/kim-em/lean-verified-asm` (Lake package `lean-verified-asm`), its port to the lean-hardware-float value-type API (lean-verified-asm#150) | `4bd7a3c3a465d01d36b28b89a52d3391216a5658` | in use: emission builds `VerifiedAsm.Program X86Asm.x86_64` and the asm library checks and prints it; the encoder sizes instructions and the linking model resolves relocations. It pins Kraken `ced3a53db`, the revision this repository pins |
| `lean-hardware-float` (formerly `lean-x86-float`) | `github.com/kim-em/lean-hardware-float`, Lake requirement `hardwarefloat` | `c992de6c0d284a4b2f92db44bb7b18af6cf3260b` (release `v4.38.0-rc2-patch1`, the value-type API of `v4.38.0-rc1-patch1`, `cc7213ac`, which Kraken and `lean-verified-asm` pin; Lake takes this repository's requirement) | a direct requirement (`lakefile.toml`, `hardwarefloat`): the C semantics' floating point is its C view (`VerifiedCCSpec/C/Float.lean`), and Kraken's SSE semantics uses the same library. as a package of `lake-manifest.json`, the specification may import it (`scripts/spec-imports.sh`) |
| Kraken | branch `prep/hwfloat-value-types` of `github.com/kim-em/kraken`, whose base is its `integration` (the `bump/v4.37.0-rc2` branch, `75260379`, plus the `lean-verified-asm` agent's topic branches, among them scalar SSE `00992c82d`, FMA3, and the `hardwarefloat` requirement, then the toolchain bump to `v4.37.0` and the float library at its `v4.37.0` tag, then the v4.38.0-rc1 import fix (`Lean.Elab.Deriving.ToExpr` moved to `Lean.Elab.Deriving.Meta.ToExpr`, `70202c2b7`) and the toolchain bump to `v4.38.0-rc1`, `6819b3fa6`, then its own `hardwarefloat` pin moved to `030807f8`, then its port to the lean-hardware-float value-type API at `cc7213a`, `ced3a53db`, on branch `prep/hwfloat-value-types`, whose `hardwarefloat` pin `cc7213ac` this repository's requirement overrides) | `ced3a53db983040c1c1d5966c343cbd983cd133a` | pinned in `lakefile.toml`, the revision the pinned `lean-verified-asm` commit `4bd7a3c3` pins too (the dependency exception: Kraken stays off its `main` until the switch-back condition below holds; Kraken `main`, `7f5cad11`, lacks the 63 commits of `integration` up to `35c1bf14`); only the modules the compiler imports are built (Kraken's test modules use relative paths) |

Switch back to upstream Kraken `main` (`github.com/AeneasVerif/kraken`)
only once it is on the current toolchain and has every change the
consumers need, among them a `hardwarefloat` requirement with the
value-type API (PLAN.md, *Ground rules*).

No Mathlib.

## Proof checkers

The proof-hygiene checks (PLAN.md, *Proofs* and *Testing* item 11;
`docs/design/HYGIENE.md`) run the exporter and checkers that ship in the
`v4.38.0-rc2` release toolchain itself (`$(lean --print-prefix)/bin`), so
those are pinned by `lean-toolchain` and nothing is fetched separately.
`scripts/kernel-check.sh` also needs the host's `python3` (3.8 or later)
for its scan of the export and its theorem-name check (*Host tools*
below). The
toolchain's `src/CMakeLists.txt` at tag `v4.38.0-rc2` (Lean commit
`f0762daa887268d43a6198ba4c4eed7f8e3ad59b`; unchanged from `v4.38.0-rc1`)
records where each was built from. From `v4.38.0-rc1` the toolchain no longer bundles nanoda and
lean4lean (lean4#16903: temporarily, until they catch up with the kernel
renovation), which `scripts/kernel-check.sh` ran through `v4.37.0`; it
runs con-leche and con-ron instead (PLAN.md, *Proofs*, the dated note
under "Independent kernel"):

| Tool | Built from | Version check | Used by |
|---|---|---|---|
| `leanexport` | Lean core (`src/LeanExport`), NDJSON export format 3.2.0 | the format version in the export's first line | `scripts/kernel-check.sh` |
| `con-leche` | `github.com/leanprover/con-leche`, commit `61dd3abd7ed891256ca75f5033a3653f2f3d0179` (Apache-2.0), a checker written in Lean with a proof of consistency | toolchain pin only (no version flag) | `scripts/kernel-check.sh` |
| `con-ron` | `github.com/leanprover/con-ron`, commit `f902c7760ff8f4a63d711d8427ba6b10401630da` (Apache-2.0), con-leche's checker ported to Rust | toolchain pin only (no version flag) | `scripts/kernel-check.sh` |
| `leanchecker`, `leanchecker-paranoid` | Lean core (`src/LeanChecker`) | toolchain pin | `scripts/kernel-check.sh` (`--paranoid` for the second) |

`scripts/kernel-check.sh` refuses to run if any of these tools is missing
from the toolchain or the export format differs, so a toolchain bump that
changes them must update this table. The Lean-hosted checkers (`lake check --paranoid`, which runs
the same tools in a sandbox: `bwrap` on Linux, Seatbelt through
`sandbox-exec` on macOS, per the toolchain's `src/lake/Lake/CLI/Check.lean`)
are not used: the code being checked is this repository's own, so the
sandbox buys nothing, and `bwrap` is not available on every Linux runner.

## Host tools

The driver delegates assembly and linking to the host `gcc` (and through
it `as` and `ld`), and explicit preprocessing (`-E`, `-M`, `-MM`) to the host
`gcc` as well; C input for compilation is preprocessed by
`lean-c-frontend` (below). `scripts/kernel-check.sh` needs the host's
`python3`, 3.8 or later, for its export scan and theorem-name check (other
scripts need more, 3.11, for `tomllib`: the axiom check
`scripts/check-axioms.sh`, which CI runs on its own, and the executable
import check `scripts/exe-imports.sh`, which `scripts/audit.sh` runs, and the mutation
check `scripts/mutation_check.py` with its suite `tests/mutation_check_test.py`, which
`tests/run.sh` runs). For C intake, `lean-c-frontend`
preprocesses with the preprocessor `LeanCFrontend.Options.cpp` selects (its
built-in one by default at the pinned revision; `docs/PREPROCESSING.md`
there), and probes the host compiler for its environment itself. The
driver also runs the host `gcc`: once to read its compile default
(`Driver.hostPieLevel`: `gcc -E -dM` of `/dev/null`, not of the user's
source), when the frontend compiles or checks a C input given directly
with no code-model flag giving the level (`Options.needsPieLevel`: not
under `-###`, `-E`, `-M` or `-MM`; a recorded unit's replay takes the
level from its record), and, when C it compiles asks for
`-save-temps` or `-H`, for a side preprocessing pass that writes the `.i`
file or prints `-H`'s include tree on standard error (the host's
preprocessing, which can differ from the frontend's). The dependency file
of compiled C is written from the files the frontend's own preprocessor
read (`Driver/DepFile.lean`, issue #540), not by a host pass. The pinned host toolchain is that of
the benchmark machine, Amazon Linux 2023: GCC 11.5, binutils 2.41 and
glibc 2.34 (decision 43; exact versions in `docs/BENCHMARKS.md`): its
system `gcc`, not the GCC 14 (`gcc14-gcc`) and Clang 20 (`clang-20`)
installed there as the benchmark baselines (protocol version 5). It stays
authoritative. Hosted CI is a drift detector for it: the `ci.yml` job
runs on `ubuntu-latest` in a container of the official Docker Hub
`ubuntu:24.04` image, pinned by its index digest
`sha256:b70dd3c4c01054b2d52f59986b17a9b070612a0a8eee1bc8a8dde885bd120e18`
(the build of 2026-12-14, read from the registry on 2026-12-17), with
everything from its apt archive: `gcc-11` as `gcc`, `cc` and `cpp`
(symbolic links: `gcc`, its tools and `cpp` in `/usr/bin`, so that with `PATH` unset lean-cc's launcher (libuv's `/usr/bin:/bin`) finds GCC 11 too, and `cc` in `/usr/local/bin`, since the image's `/usr/bin/cc` is clang; the image has no other gcc),
binutils, Meson 1.3.2, Clang 18 with its sanitizer runtimes
(`libclang-rt-18-dev`; the job checks that ASan/UBSan programs
link and run; the differential harness, which runs in that container
only in nightly's `long` job, runs without MSan there, through
`DIFFTEST_SANITIZERS`, since clang 18's MSan, when its memory layout
does not fit the runner kernel's address-space randomisation (high mmap
entropy), tries to turn randomisation off with
`personality(ADDR_NO_RANDOMIZE)` and re-execute itself, and the
container's default seccomp profile denies that call, so it fails at
start-up in some runs; the pinned host keeps MSan), Python 3.12 (`scripts/check-axioms.sh`
needs `tomllib`), and `tzdata`, for the `/etc/localtime` that
lean-c-frontend's built-in preprocessor, its default at the pinned
revision (`LeanCFrontend.Options.cpp`), reads for `__DATE__` and `__TIME__`
(the host gcc's roles for C input are above). The
job logs `gcc --version`, `as --version`, `ldd --version`, `clang
--version` and `python3 --version`. The known deltas from the pin:

| | pin (AL2023) | CI image (ubuntu:24.04) |
|---|---|---|
| GCC | 11.5.0 (Red Hat 11.5.0-5) | 11.5.0 (`gcc-11`, Ubuntu 11.5.0-1ubuntu1~24.04.3: a different distribution build) |
| binutils | 2.41 | 2.42 |
| glibc | 2.34 | 2.39 |

A change of the pinned GCC, or a new digest, is a change of this record.
The images tried before: the runner's own (`ubuntu-latest`, 26.04: GCC 15,
binutils 2.45) failed on toolchain drift (`as -s`, CMake 4's `ctest`
summary), and `ubuntu:22.04` fell short of the pin (binutils 2.38 has no
`ld -w`; Meson 0.61; Clang 14's MemorySanitizer crashes under the runner
kernel's mmap randomisation). Of the hosted nightly jobs (`nightly.yml`),
`long`, which runs every area of `tests/run.sh` (with the pinned real
projects required, without MSan, and with actionlint required), and every
check of `ci.yml`'s job (which runs only a smoke subset of the areas, and
names the witness modules explicitly, as `long` does too:
`docs/TESTING.md`, *CI*), runs in the same container, set up as `ci.yml`'s
job is (on `ubuntu-latest` itself it failed on the same drift: `as -s`, and
GCC 15.2 accepting a function declared in a `for` clause 1 under `-std=c17`
and not mapping `__FILE__` in an `#include` under `-fmacro-prefix-map`, as
GCC 14.2 does too; issue #573). `cerberus`, `kernel` and `difftest`
still run on `ubuntu-latest` itself, and its `pinned` job runs on the
self-hosted benchmark machine (`docs/BENCHMARKS.md`).
