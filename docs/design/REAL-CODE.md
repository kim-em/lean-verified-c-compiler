# Real code at scale (milestone 12): plan

Status: **plan; milestone 12 has not started.** This document says which
real projects milestone 12 builds, what each needs from `lean-cc`, how
close each is, how its gaps map onto the software tracker's unblockers
(`scripts/tracker/unblockers.toml`, `docs/TRACKER.md`) and onto
milestones 4, 5, 9 and 10, and which pull requests come first. It
changes no code and no rule. PLAN.md (*Milestones*, item 12; *Testing*,
items 3, 4, 6, 7 and 9) stays the authority; where this document and
PLAN.md differ, PLAN.md wins and this document is wrong.

## 1. What milestone 12 asks

PLAN.md's milestone 12 names musl, Redis or curl, CPython, SQLite's Tcl
suite and the generated-C bootstrap test: building musl through
`lean-cc` and running libc-test, and running the other projects' test
suites through `lean-cc`. Redis (up to 7.2) and curl are alternatives:
one of them, as *the large multithreaded application*, satisfies the
milestone (*Testing* item 3).

*Testing* item 3 (real programs) gives the rule for each: it builds
with `CC=lean-cc` and passes its own tests, and the record says which
objects `lean-cc` produced, which tests ran and which exclusions apply.
For SQLite that is the amalgamation, the shell, `speedtest1` with a
named query script, and the Tcl suite. Item 3 also fixes musl's
exclusions: its `long double` code, its assembly sources and its
nonlocal control transfer. Item 3's other entries are obligations of
their own, not milestone 12's: Lua 5.4 with its official test suite,
zlib with `make test`, the frontend plan's larger applications, and an
Autoconf, a CMake and a Meson project named in the manifest, which
milestone 5 pins as Expat, zlib and inih (`docs/TESTING.md`, *Build
systems*). This plan surveys Lua and zlib because they are closer than
any milestone 12 project and exercise the same slices; it does not make
them milestone 12's.

Item 4 is the bootstrap. The emitted C of `lean-cc` and of the Lean
libraries it uses is compiled by `lean-cc` and linked against the
host-built Lean runtime, and the resulting compiler's output must be
byte-identical to the normal build's **on the whole test corpus**. A
Lean stage is built from its emitted C the same way, its output compared
with the normal stage's in the same way, and **Lean's test suite runs on
it**. Lean's runtime and native components stay in the
execution chain (the test is evidence of robustness, not a verified
bootstrap), so the inventory item 4 asks for keeps them.

Two further items hold for every build here. Item 6: each linked
executable or shared object passes the linked-image check, and a build
counts only when that check ran and passed; a link the driver completes
with the check skipped (a lazy-binding link, `-z lazy`, is one,
`docs/DRIVER.md`) does not count. Item 7: zero fallbacks, zero
validator rejections and zero malformed certificates, so a project
outside the intake fails and nothing falls back to another compiler.
Item 9's compile-time target (`sqlite3.c` in at most 3x `gcc -O1`'s
time) is milestone 8's obligation, not part of milestone 12's exit;
this plan records the gap (3.2) and does not change that.

So, for milestone 12, the milestone is done when musl, one of Redis and
curl, CPython and SQLite (its four parts) each build with `CC=lean-cc`
with every C object `lean-cc`'s (but the recorded exclusions), each
linked image passes the image check, its tests pass, item 7's three
counts are zero, and the records PLAN.md asks for exist; and when the
bootstrap test passes as item 4 states it.

## 2. How the gaps were measured

The numbers here are a snapshot, taken on 2026-12-19 with `lean-cc`
built at main `33330ef68` (#706), on the shared development host (not
the pinned benchmark machine). For each project:

1. it was configured and built with the host gcc (11.5) through a
   wrapper that logged every compiler invocation (working directory and
   arguments);
2. each logged compile of one C source was replayed with `lean-cc` and
   the same arguments. A compile-and-link line became one `-c` per
   source: its other sources, its `-o` and its link-only arguments
   (`-l`, `-L`, `-Wl,…`, objects, archives) were dropped. Lines that
   only preprocess or check (`-E`, `-M`, `-MM`, `-fsyntax-only`), lines
   that compile to assembly only (`-S`), and configure's own probes were
   skipped. When `lean-cc` refused an option,
   the refusal was recorded, the option removed (for `-g`, every `-g`
   option), and the compile run again;
3. each diagnostic was classified with the tracker's own rules
   (`generate.classify_all` over `unblockers.toml`), as the tracker
   page classifies its rows.

Configure was also run with `CC=lean-cc` for curl, CPython, musl and
Expat (section 4.3), and the Redis build with `CC=lean-cc`, which stops
at the option refusals of 3.5 before any intake.

What this measures, and what it does not:

* `lean-cc -c` runs its stages in this order: the driver's option
  checks; preprocessing and lean-c-frontend's elaboration; the driver's
  checks on the elaborated unit (`Driver/Overflow.lean`,
  `Driver/FoldedRem.lean`, `Driver/BoolInit.lean` and the visibility
  checks); the intake (`Slice`, `Bounds`, `Names`); then lowering,
  emission and assembly. That is a simplification of
  `Driver/Frontend.lean` (`frontendSliceFull`), which is the authority:
  a few checks run before elaboration (a GNU `case` range,
  `slice.case-range`, among them), others after it beside the intake
  (the volatile-initialiser check, placement checks whose refusals are
  reported with the intake's), and `driver.hidden-library` runs twice
  (before the intake, on explicitly hidden external declarations of
  C-library names, used or not; after emission, on emitted symbols of
  such names made hidden). A unit stops at its first refusing stage, and
  what a later stage would refuse is not seen: a frontend refusal
  (`profile.atomics`, say) hides the driver's checks after it. Where an
  early stage hid the rest, the source was patched in a scratch copy to
  look past it, and the patch is named where its numbers are used.
* A unit `lean-cc` compiled went through lowering, emission and
  assembly to an object; no refused unit did. The replay links nothing,
  so the link and the linked-image check are not measured for any
  project.
* "Units" counts distinct (directory, source) compiles; where one was
  compiled more than once with different flags, the first logged
  invocation was replayed and the others were not. A unit that
  `lean-cc` compiles may be one whose code the configuration removes
  (curl's other TLS back ends, for one), so a compiled count overstates
  progress.
* An unblocker's count is the number of units with at least one of its
  diagnostics at the first refusing stage. A unit whose only unblocker
  is X is one that X alone stops *at that stage*, not one that compiles
  once X lands (the tracker's *only blocker* has the same caveat,
  `docs/TRACKER.md`, *Unblockers*). The tracker also withholds that
  verdict when a row's diagnostics were capped (the cap is per row, not
  per unit), and adds
  `unclassified` for a refusal with no diagnostic code; the survey's
  counts do neither, so a row's page can differ from them there.
* The survey's scripts and the fetched sources are not in this
  repository. The tracker rows of section 6 (RC-3 to RC-5) make part of
  this measurement repeatable from `programs.toml`, within what a row
  can express (section 6, *The tracker rows*). The other numbers, the
  patched ones in particular, remain only this snapshot.

Versions: inih r58, zlib 1.3.1, SQLite 3.55.0 and Lua 5.4.9 (pinned
records in `tests/MANIFEST`); Redis 7.2.17 (the last 7.2 release,
BSD-3-Clause, PLAN.md *Licence manifest*), curl 8.24.0, musl 1.2.5,
CPython 3.15.3 and Tcl 8.6.16, fetched for the survey and not pinned
(RC-3 pins Tcl, RC-4 and RC-5 the others); Lean `v4.38.0-rc1`
(`lean-toolchain`) for the bootstrap, whose emitted C was sampled as the 107 `.c` files
under `.lake/build/ir` of this checkout (test roots such as
`HandoffTests.c` among them; the dependencies' own emitted C is not in
it, and item 4's inventory is the executable's dependency closure),
compiled with Lake's
`leanc`-style flags (`docs/DRIVER.md`, *Lean's Lake*).

## 3. The projects, closest first

| # | Project | Units `lean-cc` compiles | Most common unblockers (units) | Beyond the unblockers |
|---|---|---|---|---|
| 0 | inih r58 (`ini.c`) | 0/1 | fn-ptr and aggregates (the one unit)¹ | none |
| 1 | zlib 1.3.1, the library and `make test`'s `example.c` and `minigzip.c` | 3/17 | aggregates 10, fn-ptr 8, void-ptr 7, bounds 6, enums-abi 5 | `testshared`'s `-fPIC` build |
| 2 | SQLite 3.55.0: `sqlite3.c`, `shell.c`, `speedtest1.c` | 0/3 | see 3.2 | the `driver` checks, atomics, compile time |
| 2a | SQLite's testfixture: `sqlite3.c` again and 89 test and extension units | 12/90 | fn-ptr 77, bounds 46, aggregates 37, floats 35, provenance 20 | `-g` (every unit), Tcl |
| 3 | Lua 5.4.9 (33 units) | 0/33 | pic 18, fn-ptr 12, floats 11, aggregates 9, d72-sequencing 5 | `setjmp`/`longjmp` |
| 4 | curl 8.24.0, libcurl and the tool | 78/238 | enums-abi 139, aggregates 136, fn-ptr 104, abi-domain 63, bounds 36 | configure (4.3); its threads' coverage (#371) |
| 5 | Redis 7.2.17 with its bundled dependencies | 9/147 | aggregates 89, fn-ptr 80, provenance 63, enums-abi 52, functions 44, floats 42 | `-g`, `-Werror=…`, atomics, `llroundl`; its threads' coverage (#371) |
| 6 | musl 1.2.5 | 79/1321 (260 past `hidden`) | pic 1068; past `hidden`: aggregates 555, bounds 491, asm 478, volatile 377 | a libc profile (3.6) |
| 7 | CPython 3.15.3 | 5/398 | frontend 351 (336 of them the pyatomic `#error`, 3.7) | atomics, configure, `-g` |
| 8 | the generated-C bootstrap (a local sample of emitted C) | 0/107 | atomics 107 | milestone 14's prerequisites |

¹ inih's one unit has 23 fn-ptr diagnostics and one aggregates
diagnostic.

The order is by how much stands between the project and a build, using
what the first stages show and what is known to be behind them; a
project with fewer, smaller, already-owned gaps is closer. Each row in
more detail:

### 3.0 inih

`ini.c` needs function-pointer parameters, indirect calls and the
function-pointer casts (`(ini_reader)fgets`, and the same-type
`.cast` of `ini_reader_string`), which are fn-ptr F3a (#752) and F3b,
and one uninitialised automatic structure, aggregates PR A (#718).
PLAN.md (milestone 5) lists these, and ordinary string-literal intake
and lowering, which have landed since (`docs/C-SEMANTICS.md`, *String
literals*). The Meson harness today
accepts a build or a clean refusal and, on a successful build, asks for
inih's tests to be added (`tests/build-systems/run.sh`); the gate that
then requires a successful build and inih's own tests against untouched
pinned baselines is milestone 14's (#245's entry there). The harness
builds the static library only; the test runner still to be written
links inih's test executables with `-no-pie` until the PIC slice, since
`(ini_reader)fgets` takes a shared-library function's address (PLAN.md,
milestone 5). PLAN.md's
coverage qualification carries over: inih's file-based tests call
`fgets` through `ini_reader`, whose stream parameter is `void *`, not
`FILE *`, a call through an incompatible function type (C17 6.3.2.3p8,
6.5.2.2p9), so passing them does not claim theorem coverage of that
call. **inih is the first real project expected to compile**, and
nothing in this plan is needed for it beyond the work already owned.

### 3.1 zlib

The survey compiled the 15 library sources, `example.c` and
`minigzip.c` once each, with the flags of the tracker's `zlib` row
(`scripts/tracker/programs.toml`: `-O1 -std=gnu17 -DHAVE_UNISTD_H
-D_LARGEFILE64_SOURCE=1`), which compiles the library only; the two test
programs were added for the survey. They
need aggregates (the `z_stream` and `gz_state` structures: assignment,
uninitialised locals, multidimensional arrays: #709's PRs A to C),
fn-ptr (the `zalloc` and `zfree` members: F3b), void-ptr (identity
pointer casts, 62), bounds (a definition and calls of eight parameters;
conversions from `struct internal_state *` to the stricter-aligned
`struct inflate_state *`), enums-abi (assignments and promotions of
enumerated values), abi-domain (`gzvprintf`'s `va_list` parameter) and
one variadic definition (`gzprintf`, varargs-defs).

`make test` is more than those units: it runs `teststatic` and
`testshared` (the same programs linked against the shared library,
compiled with `-fPIC`), and `configure` adds `test64` (the programs
built with 64-bit file offsets) where it enables large-file support. The
exit test keeps every variant `configure` enables; the checked
`-shared` link and a consumer's link against a checked library have
landed (#667, #725), so `testshared` needs the library's units to
compile under `-fPIC` and the end-to-end run; the variants are
separate compiles of the same sources. The CMake build test
(`tests/build-systems`) runs zlib's `ctest` on the gcc control only;
on a successful `lean-cc` build it reports success and asks for `ctest`
to be added, so a passing `lean-cc` build there does not yet mean zlib's
tests ran.

The library's imports from the C library, from the gcc build's
undefined symbols: `malloc`, `free`, `memcpy`, `memmove`, `memset`,
`memchr`, `strlen`, `strerror`, `snprintf`, `vsnprintf`, `open`,
`read`, `write`, `close`, `lseek64` and `__errno_location`; the test
programs add their stdio calls.

### 3.2 SQLite

SQLite is the milestone's centre: the amalgamation is a benchmark
(`sqlite-speedtest1`), the compile-time target's input, the
reproducibility test's input (*Testing* item 8) and, with its shell,
`speedtest1` and its Tcl suite, a milestone 12 project. `sqlite3.c` is
one unit, and its first stages hide its intake:

1. **Atomics.** With `-DSQLITE_THREADSAFE=0` it still uses
   `__atomic_load_n` and `__atomic_store_n` (relaxed) for `AtomicLoad`
   and `AtomicStore`, selected by `GCC_VERSION>=4007000 ||
   __has_extension(c_atomic)`. lean-c-frontend's elaboration profile
   refuses both (`profile.atomics`, 38 diagnostics). The documented
   `-DSQLITE_DISABLE_INTRINSIC` sets `GCC_VERSION` to 0 but does not
   help: the frontend's preprocessor defines `__has_extension` and
   answers 1 for `c_atomic`, although its profile refuses atomics
   (checked with a two-line probe; reported to lean-c-frontend, issue
   number to be added once filed). The host preprocessor that `lean-cc -E` runs (gcc 11) has
   no `__has_extension`, so `lean-cc -E` and `lean-cc -c` see different
   code here.
2. **The driver's checks.** With the atomic test patched out (scratch
   copy), the driver's check of static integer initialisers
   (`driver.bool-init`, `Driver/BoolInit.lean`) refuses two
   initialisers that cast to a typedef name:
   `24405875*(sqlite3_int64)8640000` and `MASKBIT64(…)`, which expands
   to `((u64)1)<<(n)`.
3. **The intake.** With both patched, the unit reaches the intake and
   gets 10,539 diagnostics. The tracker's rules may put one diagnostic
   in more than one unblocker (an aggregate one with a volatile type,
   say), so the counts below add to more than that: aggregates 6,327 (structures with a member
   outside the slice, 3,907, a message that covers incomplete, packed,
   flexible, over-aligned, `const` and `volatile` members among others;
   array decays, 689; uninitialised structures, 324; bit-field
   expressions, 556), fn-ptr 2,334 (members, parameters, null function
   pointers, indirect calls), floats 623, bounds 412 (definitions and
   calls of 7 to 11 parameters; structure-pointer conversions to a
   stricter alignment), volatile 273, d72-unions 170 (159 `slice.union-addr` diagnostics and
   11 `slice.union-unseq`, two conservative syntactic guards, D4), varargs-defs 164 (SQLite's
   own `printf`), void-ptr 89 (57 identity pointer casts, 32 other
   pointer conversions), jumps 78 (all `slice.goto-back`: a conservative guard that refuses a
   backward `goto` when a block enclosing both the jump and its label
   declares an object without an initialiser, whether or not the jump
   crosses it, `docs/C-SEMANTICS.md`), provenance 67 (36 conversions of computed pointers, 31
   type-changing conversions used for an access), unsupported 13
   (`unsigned __int128` in `sqlite3Multiply128` and `sqlite3Multiply160`),
   d72-sequencing 13 (all `slice.call-order`), abi-domain 11 (the
   `va_list` entries `sqlite3_vmprintf`, `sqlite3_vsnprintf`,
   `sqlite3_str_vappendf` and `sqlite3VMPrintf`, and seven definitions
   such as the parser's `yy_shift` with parameters outside the ABI
   relation's domain). The `__int128` code is under `SQLITE_USE_UINT128`,
   which `-DSQLITE_DISABLE_INTRINSIC` leaves undefined (read from the
   source, not measured).

`shell.c` (1,691 diagnostics) and `speedtest1.c` (131) need the same
kinds, and `shell.c` also gnu-ext (104). The testfixture is 90 units:
`sqlite3.c` again and 89 test and extension units (`test1.c`,
`tclsqlite-ex.c`, `fts5_tcl.c` and so on), all compiled with `-g`, which
SQLite's `configure` puts in its default `CFLAGS`. It links against the
host `libtcl8.6`, foreign code (section 4.4). Its 12 compiling units are
small test helpers.

**Compile time, a measured gap.** Reaching the intake's refusal
(preprocessing, elaboration, the driver's checks and the intake; no
lowering) took 6 min 23 s with `lean-cc`, against 10.4 s for the host
gcc 11.5 at `-O1` compiling the whole unit: about 37x, against the 3x
target. The host's load average was about 190 on its 192 cores at the
time, so neither figure is a protocol measurement, and the ratio may be
off in either direction. Milestone 8 owns the target. RC-16 profiles
where the time goes before anyone optimises. The protocol measurement
(`docs/BENCHMARKS.md`, *Compile time*: the pinned GCC 14.2.1 at `-O1`
as the baseline, three repetitions, on the pinned machine) can be taken
once unpatched `sqlite3.c` compiles to an object with `lean-cc -c`
under the benchmark's own defines (`bench/run.py`'s `SQ_DEFS`, which do
not include `-DSQLITE_DISABLE_INTRINSIC`; adding it for both compilers
would be a protocol change, routed as such); lowering starting is not
enough, since a unit refused there has no object to time.

### 3.3 Lua

18 of the 33 units stop at the driver's visibility check
(`driver.visibility`, under `pic`): `luaconf.h` defines `LUAI_FUNC` as
`__attribute__((visibility("internal"))) extern` for GCC on ELF, and the
driver admits only `default` and `hidden`. The others need fn-ptr (the
`lua_CFunction` tables), floats (`lua_Number`), aggregates, d72-sequencing
(calls against the accesses around them, `slice.call-order`) and three
`driver.bool-init` casts (`~(Instruction)0`, `opmode(…)`'s `lu_byte`,
`~(utfint)0`). Lua raises errors with `_setjmp`/`_longjmp` (`LUAI_THROW`
on POSIX), which PLAN.md compiles as external calls outside the theorem
(*Language scope*, *Not supported*), so its test suite runs through
calls the theorem does not cover; that is an exclusion to record. It
is also an intake gap: the host glibc declares `_longjmp` with GNU's
`__noreturn__` attribute, which the frontend records and the intake
refuses on a retained declaration (`Slice.checkFunction`, under
`functions`), so a unit calling it needs that admitted, as a
declaration attribute, separately from what C17 7.13.2.1 says of the
call.

### 3.4 curl

Built without TLS, compression, IDN, PSL, HTTP/2 and LDAP. The
`CC=lean-cc` configure stops before writing its header (section 4.3), so
the replay used gcc's configuration header with `HAVE_ATOMIC` and
`HAVE_STDATOMIC_H` taken out: a guess at what a configure under
`lean-cc` would find (`_Atomic` is refused), and a configuration curl
supports. RC-6 checks the header a `lean-cc` configure actually writes
once it finishes. curl's own code is enum-heavy (`CURLcode`,
`CURLoption`): enums-abi 139 units and 16,123 diagnostics. Then
aggregates 136, fn-ptr 104 (callbacks), abi-domain 63 (definitions with
enumerated or `va_list` parameters, among others), bounds 36,
varargs-defs 16 (its `printf` family).

Its default threaded resolver calls pthreads directly (13 `pthread_*`
imports). The sequential compiler entry compiles those calls as foreign
calls, now and after milestone 10, and the program runs as an
empirical test, outside the theorems once a second thread exists
(`docs/design/CONCURRENCY.md`, 6.1). Milestone 10's concurrent entry,
which a theorem covering the threads needs, refuses every unit
reference to a `pthread_*` name (the 2026-12-17 pthread ruling; lifting
it is #371). `--disable-threaded-resolver` removes the calls and leaves
curl without threads, so not *the multithreaded application*. curl's test suite
(`tests/runtests.pl`) needs perl, python for some servers, and curl's
own test servers and helpers, which are C programs (`tests/server`, for
example `sws`); the record says which of those `lean-cc` builds and which
are host tools, and which tests the TLS-disabled configuration skips.

### 3.5 Redis 7.2

Built with `MALLOC=libc` (no jemalloc) and without TLS. 108 of the 147
units are compiled with `-g` (`DEBUG=-g -ggdb` in `src/Makefile`), and
98 with `-Werror=deprecated-declarations` (`WARN`); `lean-cc` refuses
both (`-g` until milestone 11; `-Werror=NAME` with C input until
lean-c-frontend can make a warning an error). Past them: aggregates 89,
fn-ptr 80, provenance 63, enums-abi 52, functions 44, floats 42, bounds
26, and atomics in 11 units: `atomicvar.h` selects C11 atomics, the
`__atomic` builtins or the `__sync` builtins, and otherwise stops with
`#error`, so Redis has no build without atomics. Redis creates its
background I/O and job threads with direct `pthread_*` calls (18
imports): built through the sequential entry as curl's are, and needing
#371 for the concurrent entry's coverage. Its test suite is Tcl
(`runtest`), which needs a `tclsh` 8.5 or later: the host's, or one
built from RC-3's Tcl record and checked; Tcl headers and a library are
not an interpreter.

### 3.6 musl

Configured with `CC=lean-cc`, musl's `configure` drops the options
`lean-cc` refuses (`-ffreestanding`, `-nostdinc`, `-frounding-math` and
eight `-Werror=…`), which a gcc configuration passes to every unit.
Without `-nostdinc` the host's system headers are searched after musl's
own include directories, and without `-ffreestanding` the units are
compiled as hosted code, so this replay is not musl's own build. 1,068
units then stop at the driver's visibility checks: musl declares its
internal functions `hidden` (`src/include/features.h`), and many of them
are names of the C library, whose hidden visibility the driver refuses
(`driver.hidden-library`, before the intake, on the explicitly hidden
external declarations of names `ImageCheck.libraryName` recognises, so
also on header declarations a unit never uses; the check on emitted
symbols of such names made hidden comes after emission, so a unit
refused there by the intake would show its intake diagnostics). The
musl profile (D3) has to account for both. With `hidden`
defined away (scratch copy),
260 of 1,321 units compile, and the rest need aggregates 555, bounds
491, inline assembly 478 (system calls), volatile 377, abi-domain 273,
unsupported 270 (`long double`, which PLAN.md excludes), floats 265,
functions 189, void-ptr 178, attributes 166 (`weak`, `alias`), complex
46, and a few more (section 5.1).

musl needs a profile of its own, beyond the unblockers. A C library
defines the reserved names and the library functions that `lean-cc`'s
semantics and link checks treat as the environment's (`memcpy`,
`malloc`), and the test programs then link against it rather than
glibc. Every test executable's link against that musl build, not the
host's C library, is checked (*Testing* item 6), and the driver refuses
what a libc build's links use today (`-shared -nostdlib`,
`-nostartfiles`, startup objects other than the host's, user linker
scripts; `docs/DRIVER.md`). Whether the tests link a static archive or
a shared `libc.so` is D3's choice; if a shared object is built, its own
link is checked too. The checking
builtins are a separate matter: `__builtin___memcpy_chk` is a compiler
builtin, which lean-c-frontend's elaboration turns into a call of
`__memcpy_chk`, an environment function with a glibc contract
(`docs/C-SEMANTICS.md`), and musl 1.2.5 exports no `__*_chk` functions;
so the profile inventories musl's actual exports and says how the
checking builtins are handled under it (C17 7.1.3 reserves the names
without requiring any of them). That profile is a design question for
milestone 12 itself (section 5.3, D3), not an intake slice.

### 3.7 CPython

Two gates. First, `configure` with `CC=lean-cc` fails (section 4.3).
Second, with gcc's configuration, 336 of 398 units stop before the
intake
at `#error "no available pyatomic implementation for this
platform/compiler"`: CPython 3.15 requires C11 atomics or GCC's atomic
builtins and has no fallback. Atomics (milestone 9) therefore gate
CPython entirely; its threads are created with direct `pthread_*`
calls, which the concurrent entry admits only after #371 (milestone 10
covers the C11 calls). The other 15
`frontend` units: 12 initialise with incompatible pointer types
(`conv.incompatible-pointer`, a constraint violation gcc 11 accepts
with a warning, as the limited-API modules do), two SIMD units
(`Hacl_Hash_Blake2s_Simd128.c`, `Hacl_Hash_Blake2b_Simd256.c`: vector
types and their builtins) and `_ctypes_test.c` (`#pragma pack`,
unsupported attributes). Its build also passes `-fno-strict-overflow`
(refused by design: it implies `-fwrapv` and `-fwrapv-pointer`), `-g`
and `-fno-omit-frame-pointer` (refused until the backend has them), and
a few units ask for `-msse3`, `-msse4.1`, `-msse4.2` or `-mavx2`
(beyond the baseline target); a `lean-cc` configure would have to drop
or not select each.

### 3.8 The generated-C bootstrap

Every one of the 107 sampled emitted units stops at `lean.h`'s atomics (its
reference counts, `_Atomic` and `__atomic_fetch_sub`), as the tracker's
`lean-*` rows show. PLAN.md, *Testing* item 4, lists the rest:
milestone 14's prerequisites for `lean.h` and Lean's emitted C, and
floating-point pointers (`lean_float_array_uget` and `uset` dereference
`double *`). Ordinary string literals in expressions, which item 4 also
names, are in the intake now (`docs/C-SEMANTICS.md`, *String
literals*). The bootstrap is last.

## 4. Gaps beyond the language

### 4.1 Driver options real builds pass

| Option | Who passes it | `lean-cc` today | Where it is fixed |
|---|---|---|---|
| `-g` | Redis (`DEBUG`), SQLite's `configure` (default `CFLAGS`), CPython (`OPT`); Meson's default build type | refused: no debug information (milestone 11) | milestone 11. Until then, pending D1, each build turns it off with its own control: Meson `-Ddebug=false` (as `tests/build-systems` does), Redis `make DEBUG=`, SQLite `CFLAGS` given explicitly, CPython `OPT` in `configure`'s environment |
| `-Werror=NAME` | Redis (`WARN`), CPython, a gcc-configured musl | refused with C input (the frontend cannot make warnings errors) | pending D2 |
| `-ffreestanding`, `-nostdinc` | a gcc-configured musl | refused with C input | the musl profile (D3) |
| `-frounding-math` | a gcc-configured musl | refused by design: the floating profile fixes the rounding mode (the default MXCSR control bits) and does not implement `#pragma STDC FENV_ACCESS` (`docs/PROFILE.md`, *Floating point*) | not planned; see below |
| `-fno-strict-overflow` | CPython | refused by design (it implies `-fwrapv` and `-fwrapv-pointer`) | not planned |
| `-fno-omit-frame-pointer` | CPython 3.15 | refused until the backend keeps a frame pointer (`codegen-settings`) | the `codegen-settings` unblocker |
| `-fstack-clash-protection` | the bootstrap (`leanc`'s flags) | accepted under the dated exception (decision 62:b, `docs/DRIVER.md`) | milestone 11 (the hardening options) |
| `visibility("internal")` | Lua | refused (`driver.visibility`) | RC-12 |
| `visibility("hidden")` (`LUAI_FUNC` and `LUAI_DATA`) | Redis's bundled Lua 5.1 (15 units) | refused (`driver.visibility`); the first site reported is `LUAI_DATA const TValue luaO_nilobject_;` in `lobject.h`, which passes on its own, so the cause lies elsewhere in the unit | issue #787 |

musl under `lean-cc` is built without `-frounding-math`, and PLAN.md
lists no exclusion for libc-test's floating-environment tests, so the
test arrangement (part of D3) must say how they run. A test that only
reads the rounding mode at its default (`fegetround()` returning
`FE_TONEAREST`) is an ordinary test. A test that reads the exception
flags (`fetestexcept`, C17 7.6.2.5) is two different cases: compiled
by `lean-cc` under `FENV_ACCESS` off, it is undefined (7.6.1p2); and a
foreign test reading flags as compiled code left them observes what
the hardware premise makes unobservable (the sticky status flags,
`docs/TRUST.md`), while one reading flags only foreign code raised is
outside both. A test that sets another rounding
mode and then calls compiled code runs outside the theorems' premise
that compiled code is entered with the default control bits
(`docs/PROFILE.md`, *Floating point*). A test whose own code needs
`#pragma STDC FENV_ACCESS ON` (C17 7.6.1p2, 7.6.3.1 and 7.6.3.2) is
refused by the intake if the pragma is in a function body
(`slice.pragma`) or a floating operation is in its scope
(`slice.fenv`), but a file-scope pragma over integer-only code (calls
of `fetestexcept`, say) passes, and the compiler does not implement
the environment access it asks for, so a pass there is not evidence
either. The same holds for a test that writes the default mode
(`fesetround(FE_TONEAREST)`), which still needs `FENV_ACCESS` on. For the flag tests and the
rounding-mode tests, the arrangement says which compiler builds each, what its result then shows, and records it; any
exclusion it proposes goes through PLAN.md.

### 4.2 The driver's checks on the elaborated unit

`Driver/BoolInit.lean`, `Driver/FoldedRem.lean` and `Driver/Overflow.lean`
are stopgaps for three lean-c-frontend defects (issue #54). All three
frontend issues are closed (kim-em/lean-c-frontend#68 on 2026-12-16, #66
and #71 on 2026-12-17), and #68's fix (`ad84c0b`) is in the pinned
frontend `92db4912`. The checks refuse real code in many projects:
`driver.bool-init` in CoreMark, Lua (3 units), Expat, the Linux row,
`sqlite3.c`, curl (1), musl (4) and Redis's bundled Lua (1);
`driver.folded-rem` in Redis (9 units) and musl (2);
`driver.overflow-check` in CPython's bundled Expat (`xmlparse.c`).

`BoolInit` checks the initialisers of objects with static storage whose
type is an integer type of the AST (`.int`) or an array of one (not an
enumerated type), or a structure or union, and has three scanners. A `_Bool` object's initialiser refuses every
identifier and keyword; another integer object's skips what its token
patterns take for the operands of `sizeof` and the alignment operators
(conservatively: in `sizeof (int){E}` it skips the parenthesised type
and scans the braces, so an enumerator there is refused) and, outside them, refuses every
identifier, `_Bool` (or `bool`) and the `typeof` spellings; a
structure's or union's refuses those keywords and the typedef names
declared with them. An automatic object's initialiser is not scanned. Each `driver.bool-init` site looked at
(CoreMark, Lua, Expat, `sqlite3.c`, curl and musl) is an integer
object's initialiser, refused for an identifier: a cast to a typedef
name of an integer type (`(ee_u16)0xd4b0`, `(sqlite3_int64)`,
`(uint32_t)`), an enumeration constant (curl's `CURL_LOCK_DATA_COOKIE`,
musl's `INT`) or an `offsetof` member designator (musl's
`__strerror.h`). RC-1 is about that scanner only, and RC-2 about the
other two stopgaps.

### 4.3 Configuring under `CC=lean-cc`

Autoconf's own probes are C programs, and four of them fail under
`lean-cc` today, so a project configured with `CC=lean-cc` is
misconfigured or stops:

| Probe | The program's construct | Unblocker | Effect |
|---|---|---|---|
| `AC_PROG_CC`'s C99 test (Autoconf 2.71) | `int dynamic_array[ni.number];`, a variable length array, unconditionally | vla (milestone 9) | the compiler is reported as not C99; Expat's `configure` then stops ("Expat requires a C99 compiler"), and others carry on |
| `AC_C_CONST` | an uninitialised automatic structure | aggregates (PR A, #718) | `const` is defined away, and configure carries on |
| `AC_CHECK_FUNCS` (Autoconf 2.71) | `char f ();` called as `f ()` | functions (unprototyped declarations) | every function is reported missing, and configure carries on |
| the undeclared-builtins check of `AC_CHECK_DECLS` (Autoconf 2.70 on) | `(void) ac_decl;`, a function designator converted and discarded | fn-ptr (F3a, #752) | `configure` stops: "cannot make CC report undeclared builtins" (curl, CPython), hiding the probes after it |

Expat's row was checked on the current main's `lean-cc`: its configure
is Autoconf 2.71's, and the first refusal in the decisive check, the
C99 test, is its VLA (`profile.vla`). The `__STDC_NO_VLA__` the profile
defines does not help, since 2.71's test does not consult it. The same
test also defines a variadic function with automatic `va_list`
objects, `va_copy` and `va_arg` (of a `double` too), and a flexible
`double` array member it subscripts (a pointer to a floating type),
which the VLA hides: with the VLA replaced by a fixed array, the
`va_list` declarations get `slice.type` and `slice.init`. So the
milestone 5 Autoconf project needs the VLA slice and those (RC-13 with
its automatic `va_list` objects and floating part, RC-10, and floating
pointers), or Expat regenerated with an Autoconf whose C99 test avoids
the VLA, a change to the pinned record whose whole replacement test
would need its own check. The toy Autoconf project
(`tests/build-systems/autoconf`) calls `AC_PROG_CC`, whose C99 test
fails there too without stopping it, and none of the other three (its
checks are hand-written link probes), which is why its configure
passes. musl's hand-written `configure` passes. Redis has
no configure.

### 4.4 The C library surface

The projects call into glibc and the host's Tcl through foreign calls.
The image check resolves their symbols and compares the INTEGER and
SSE counts of the fixed parameters and the result class derived from
the compiled units' prototypes (a variadic call's full argument list
is the ABI relation's) with the foreign metadata where that metadata is present
(Floats S2b1, per-class contracts). In an ordinary link that metadata
is itself derived from the same prototypes (`CUnit.foreignOf` and the
prototype list both use `ImageCheck.protosOf`), so the comparison
checks consistency, not the foreign definition; a separately supplied
contract would be a distinct input. Nothing reads a foreign
definition's type from its ELF symbol. That the foreign definition has
a compatible type (C17 6.2.7p2, 6.5.2.2p9) and keeps the memory and
callback contract the theorem assumes is the environment's premise
(`docs/TRUST.md`).

From the gcc builds' undefined symbols: Redis imports 312 symbols (18
`pthread_*`), curl 120 (13 `pthread_*`), CPython 1,179 (33 `pthread_*`,
`__sigsetjmp`). The `<math.h>` imports, by project:

* Redis: `asin`, `ceil`, `cos`, `floor`, `log`, `pow`, `round`, `sin`,
  `sqrt` (`double` in and out); `ceilf`, `floorf`, `roundf` (`float`);
  `lround`, `llrint` (a `double` in, an integer result); `llroundl`
  (a `long double` argument, C17 7.12.9.7), called unconditionally in
  `hyperloglog.c`. `long double` is outside PLAN.md's scope and the
  intake refuses it, and no Redis configuration removes the call, so
  the build needs a patch (which would make it not Redis's own source)
  or an exclusion routed through PLAN.md (PLAN.md excludes only musl's
  `long double` code).
* CPython: 32 `double` functions such as `atan2`, `fma`, `fmod` and
  `hypot`, and `frexp` (writes an `int *`), `ldexp` (an `int`
  argument) and `modf` (writes a `double *`).
* curl: none.

These are ordinary calls, gated by floats S3 and the classes above;
`frexp` and `modf` also need pointers to their output objects, and
`modf`'s `double *` is a pointer to a floating type, which the floats
design leaves out (`docs/design/FLOATS.md`) and which the bootstrap
needs as well (3.8), a prerequisite of its own. The builtin forms (`__builtin_floor` and the like) are a separate
unblocker, `math-builtins`.

Threads and signals are not milestone 10's alone. Milestone 10's
concurrent entry covers units that use the C11 thread calls and refuses
a unit referencing any `pthread_*` name (#371 lifts that); the
sequential entry keeps compiling such calls as foreign calls, with no
theorem once a second thread runs (except a thread the units cannot
observe, which the environment may start unannounced,
`docs/design/CONCURRENCY.md`, 6.1). So for a configuration whose units
pass the sequential intake, the direct `pthread_*` calls of Redis, curl
and CPython need #371 for coverage, not for a build. A unit with a
`_Thread_local` object passes only the concurrent entry, even for a
one-thread run, so a configuration that keeps one needs milestone 10
for its build, and #371 too if it also keeps a `pthread_*` reference;
the bootstrap's TLS (*Testing* item 4) is one such case. Its links
must also be checked (*Testing* item 6), which needs the linked-image
check to accept concurrent-entry units with their TLS (the placement
check of `docs/design/CONCURRENCY.md`, 6.2). Which milestone 10 PR
supplies that is not settled here; the bootstrap waits for it, not for
the concurrent per-call corollary, which only a claim using it needs. Signal handlers stay outside the model after
milestone 10 too (`docs/design/CONCURRENCY.md`, *Not modelled*; C17
7.14.1.1), as do `setjmp` and `longjmp` (PLAN.md, *Language scope*):
Redis and CPython install handlers, and their records say so.

### 4.5 Test suites

| Project | Suite | Needs |
|---|---|---|
| zlib | `make test`: `teststatic`, `testshared`, and `test64` where configure enables it | for `testshared`, the library compiled with `-fPIC` and linked `-shared` (the checked link has landed, #667) |
| SQLite | the Tcl suite through `testfixture`; the shell; `speedtest1` with a named query script | Tcl 8.6 (headers to compile, the library to link; RC-3's record) |
| Lua | the official test suite (`lua-5.4.x-tests`) | a full interpreter build (`lua.c` with the standard libraries), a pinned record |
| curl | `tests/runtests.pl` | perl, python, and curl's C test servers and helpers (`tests/server`), built by `lean-cc` or recorded as host tools; the TLS tests are skipped in a TLS-disabled build |
| Redis | `runtest` | a `tclsh` 8.5 or later (the host's, or built from RC-3's record) |
| musl | libc-test | a pinned libc-test record and a musl-linked test build |
| CPython | `regrtest` | the built interpreter |

## 5. The gap list, mapped

Every gap above is one of these. The third column is what exists
today: open PRs (STATUS.md, *Work in flight*), merged semantics-first
PRs, and the issues `unblockers.toml` names.

### 5.1 Tracker unblockers

Every unblocker the survey met in source diagnostics, with the units
it stops (the first refusing stage only; musl past `hidden`). The
option refusals of 4.1 also classify (`-fno-strict-overflow` under
`unsupported`, `-Werror=NAME` under `frontend`); 4.1 has them, and
the table's last two rows are the option-only lanes (`-g`,
`-fno-omit-frame-pointer`):

| Unblocker | Milestone | So far | Needed by | Notes |
|---|---|---|---|---|
| fn-ptr | 4 | F3a #752; F3b next (plan #712); #727 (documentation and raw-lowering follow-ups of F2) | inih, zlib, SQLite, Lua, curl, Redis, Autoconf | the largest by diagnostics in SQLite after aggregates |
| aggregates | 4 (structs) | PRs A #718, B and C (#709) | all | bit-field members and expressions and `const` and flexible array members are beyond #709 (RC-9, RC-10) |
| floats | 4 (floats) | S2b2b, then S3 (no PRs yet) | SQLite, Lua, Redis, curl, musl, CPython | also gates the `<math.h>` imports |
| enums-abi | 4 | semantics merged (#205, #219, #220) | curl (139 units), Redis, zlib, CoreMark | RC-11 |
| abi-domain | 4 | the ABI relation's C side merged (decision 50, #284) | curl (63), musl (273), Redis (22), CPython (8), zlib (2), SQLite (11 diagnostics) | its cases fall to other PRs: enumerated parameters to RC-11's second part, `va_list` parameters to RC-13's, aggregate parameters and results to decision 50's ABI PRs, musl's `long double` to its PLAN.md exclusion (Redis's `llroundl` is pending, 4.4) |
| bounds | — | issue #361 | SQLite (definitions with 7 to 11 parameters; conversions to a stricter-aligned structure pointer), zlib, curl, Redis, musl | RC-8 for the parameter counts; the alignment conversions (C17 6.3.2.3p7) stay with #361, outside RC-8 |
| varargs-defs | 4 (varargs) | none | SQLite, zlib, curl, Redis, Lua, musl | RC-13 |
| volatile | 4 (volatile) | semantics merged (#162; `docs/C-SEMANTICS.md`, *Volatile accesses*) | SQLite, musl | RC-14 |
| void-ptr | 4 | none open (`void *` and #440's conversions merged) | SQLite (57 identity casts, 32 other conversions), zlib, Redis, musl, CPython | no PR here: the identity cast is small and unowned (section 6, *After these*) |
| jumps | 4 (`goto`) | issue #72 | SQLite, Redis, curl, musl | |
| provenance | — | issue #361 | Redis (63), musl, CPython, SQLite, Expat | |
| d72-unions | — | issues #435 (member addresses), #455 (member-aware access tracking) | SQLite (159 `slice.union-addr`, 11 `slice.union-unseq`), Redis, curl, musl, Lua | D4 |
| d72-sequencing | — | issue #319 (`slice.builtin-rmw`), issue #786 (`slice.call-order`) | Lua, Redis, SQLite (13, all `slice.call-order`), zlib, curl, musl | the survey met `slice.call-order` (#786, C17 6.5.2.2p10), which #319 does not cover |
| functions | 4 | none | Autoconf (4.3), Redis (44 units), musl, CPython, Lua (the `__noreturn__` `_longjmp`, 3.3) | RC-7 for unprototyped calls; the declaration-only admission of `_Noreturn` (C17 6.7.4p8) has no PR here, and is separate from the exclusion of the nonlocal transfer itself (7.13.2.1) |
| gnu-ext | 4 | none | SQLite's shell (104 diagnostics), Redis (9), curl (2) | no PR here yet |
| attributes | 4 | none | musl (166: `weak`, `alias`), Redis (1) | D3 for musl |
| pragma | 4 | none | Redis (7: `#pragma` in a function body; 7: floating operations under `FENV_ACCESS ON`), musl | `FENV_ACCESS` is not implemented: those refusals stay (4.1) |
| pic (visibility) | 6 | issue #245 (parts a and b merged) | Lua (`internal`), Redis's bundled Lua (15, 4.1, #787), musl (`hidden` library names) | RC-12, D3 |
| driver | — | issue #54 | `driver.bool-init` in 8 projects, `driver.folded-rem` in Redis and musl, `driver.overflow-check` in CPython (4.2) | RC-1, RC-2 |
| atomics | 9; 10 | semantics merged (#165), concurrency design merged (#149) | SQLite (relaxed load and store), Redis, CPython, the bootstrap | RC-15 is the first, sequential subset |
| asm | 9 | issue #23 | musl (system calls) | |
| tls, vla, complex | 9 (TLS: 9 for lowering, 10 for admission) | complex semantics merged (#167); vla issue #26 | musl (complex 46, vla 10), Redis (vla 4), CPython, Expat's configure (4.3) | |
| unsupported | — (the tracker's category: `long double`, `__int128`, `_BitInt`, other targets) | none | musl (270, `long double`), SQLite (13, `__int128`), Redis (5, `long double`) | PLAN.md excludes musl's `long double` code only; SQLite's `__int128` is a current intake restriction, avoided by building with `-DSQLITE_DISABLE_INTRINSIC` (recorded as the configuration); Redis's `llroundl` needs a PLAN.md exclusion or a patch (4.4) |
| frontend | — | lean-c-frontend | CPython (351: 336 the pyatomic `#error`, 15 others, 3.7), musl (11: x87 asm constraints, an incomplete tentative definition) | the pyatomic units go with atomics; the 15 others and musl's 11 need routing (`conv.incompatible-pointer` is a constraint violation, refusing it is allowed) |
| hardening-debug | 11 | none | `-g` (4.1) | |
| codegen-settings | — | none | CPython (`-fno-omit-frame-pointer`) | |

### 5.2 By milestone

* **Milestone 4** (language slices): fn-ptr F3a (#752) and F3b; aggregates A to C,
  then bit-fields and member forms; enums; varargs definitions;
  volatile; the rest of void-ptr; unprototyped calls; `goto`. These are
  most of every project's list.
* **Milestone 5** (driver for real builds): configuring under
  `CC=lean-cc` (4.3, RC-6), the pre-pass removals (RC-1, RC-2), the
  visibility forms (RC-12), and the named projects: Expat (Autoconf),
  zlib (CMake) and inih (Meson). Expat's configure needs the VLA slice
  (4.3); curl's and CPython's configure are additional coverage, not the
  named Autoconf project.
* **Milestone 9**: atomics, first under the sequential semantics
  (SQLite needs only relaxed `__atomic_load_n` and `__atomic_store_n`),
  then the rest for Redis, CPython and `lean.h`; inline assembly for
  musl; TLS, VLAs and complex for musl, CPython and Expat's configure
  (whose C99 test also needs varargs definitions with automatic
  `va_list` objects, flexible array members and floating pointers,
  4.3).
  TLS needs milestone 10 as well: a `_Thread_local` object is admitted
  only by the concurrent entry, even in a one-thread run
  (`docs/design/CONCURRENCY.md`, 6.1).
* **Milestone 10** and after. Three things are separate. (1) The builds
  and the test suites as empirical checks, for configurations whose
  units pass the sequential intake (no `_Thread_local` object, 4.4):
  these wait for neither milestone 10 nor #371. Through the sequential
  entry, now and after milestone 10, the `pthread_*` calls are foreign
  calls, and no theorem covers an execution once a thread the units can
  observe has started. (2) Coverage of the threads by the
  concurrent entry, whose intake refuses direct `pthread_*` calls: #371
  removes that gate for Redis, curl's threaded resolver and CPython,
  and whole-project coverage also needs every unit to pass the
  concurrent profile's other refusals (its stream-operation gate, for
  one, `docs/design/CONCURRENCY.md`). (3) The concurrent image guarantee,
  which PLAN.md gives its own follow-up after milestone 10. Each
  project's record says which of these its run has.
* **Milestone 11**: `-g` (4.1), and the hardening options. Of the
  surveyed builds only the bootstrap passes one by default
  (`-fstack-clash-protection`, accepted today under decision 62:b's
  dated exception).

### 5.3 Decisions needed (for the coordinator to route to Kim)

Each is **pending**; the plan is written on the recommendation shown.

* **D1. `-g` before milestone 11** (pending). (a) The builds turn `-g`
  off with each build system's control (4.1), recorded as an exclusion
  (recommended: it is what the driver's rule allows today, and it needs
  no change); (b) accept `-g` and emit no debug information, which the
  driver's rule forbids (an accepted setting is carried out).
* **D2. `-Werror=NAME`** (pending). (a) A lean-c-frontend request to
  make named warnings errors (recommended); (b) the builds drop the
  options (Redis `WARN=`), recorded as an exclusion, until it lands.
* **D3. The musl profile** (pending). How a C library is built by
  `lean-cc`: `-ffreestanding` and `-nostdinc`, its definitions of
  reserved and library names and their hidden visibility, `weak` and
  `alias`, the checking builtins (3.6), the library's form (an archive,
  or a shared object whose own link is then checked), the excluded
  assembly sources (each mapped to omitted tests, a substitute, or a
  foreign object the link's provenance rule admits), and the test
  programs' checked link against it. Recommended: a design
  document of its own (`docs/design/`), starting from an inventory of
  musl 1.2.5's exports, before any PR that builds or checks musl under
  the profile; RC-5's survey row of the gcc-configured sources does not
  wait for it.
* **D4. Union members** (pending; decision 72's `slice.union-addr` and
  `slice.union-unseq`, whose exact scope is `docs/C-SEMANTICS.md`, *The
  decision-72 refusals*). Both are syntactic and conservative. The
  first concerns a union member's address and the paths along which
  the intake recognises one (a member reached through a converted
  pointer, an integer converted back, or a pointer from foreign code is
  #455's); the second concerns unsequenced writes and accesses through
  union members and dereferences, and refuses some defined expressions.
  The semantics questions differ (C17 6.5p2, 6.5.2.3p3 and 6.2.5p20
  against 6.5.3.2p1 and p3 and 6.7.2.1p16). Recommended: route them separately,
  member addresses to #435 first (159 of SQLite's 170 diagnostics) and
  the access guard to #455.

None blocks RC-1 to RC-6, or RC-16.

## 6. Pull requests

Each is about a day's review or less. The "RC" numbers are this plan's
names; the *Depends on* column gives the order, and independent ones
can run in parallel. The language PRs that other plans own (fn-ptr,
aggregates A to C, floats) are not repeated here.

**Toward the first M12 project compiling (SQLite).** inih comes first,
from owned work alone (3.0). The first project milestone 12 names that
can compile is SQLite. RC-15 and RC-1 are the routes for the refusals
observed at its first two stages (RC-1's effect on them is that PR's
result; RC-2 concerns Redis, musl and CPython, not SQLite); RC-7 to RC-11, RC-13 and RC-14, with the owned fn-ptr, aggregates and
floats work, are the first tranche of its intake list; the rest is
under *After these*.

Every PR that changes `VerifiedCCSpec` is TRUSTED: the intake grows in
place (`docs/design/SLICES.md`), so widening `Slice`, `Bounds` or
`Names`, or changing the semantics, changes the theorems' acceptance
predicate, even with the ABI relation untouched. That is RC-7 to
RC-11 and RC-13 to RC-15, each part of a split PR included, and RC-12
if its change reaches `VerifiedCCSpec` (and a trusted-driver review in
any case, below). RC-1 and RC-2 change no
`VerifiedCCSpec` definition, but they are not outside the trusted base:
PLAN.md lists the driver and the frontend's elaboration in it, and
these guards stand in for the elaboration where it erases an invalid
pointer computation or a constant overflow, so no AST theorem would
notice a guard that admits too much. Their obligation is that every
unit they newly admit elaborates to an AST with the source's behaviour,
shown by the probes and tests each names, and their review is a
trusted-base review routed under PLAN.md (both also edit
`docs/C-SEMANTICS.md`'s restriction text). RC-12 is a trusted-driver
review too, whatever it changes: it widens what the driver admits and
what visibility it emits, and the PR names any specification edit. RC-3 to RC-6 (the tracker and
the tests) and RC-16 (a report) are none of these.

| PR | What | Depends on | Review |
|---|---|---|---|
| RC-1 | Driver: `BoolInit`'s integer-object scanner against the pinned frontend (`92db4912`, #68's fix). Probe what the frontend now keeps, folds and refuses; then stop refusing only the identifiers the probe shows safe (casts to typedef names of other types, enumeration constants, `offsetof` designators, folded builtins, and objects whose retained conversion the intake refuses), and keep refusing `_Bool`, the `typeof` spellings and every typedef name of `_Bool`, aliases included; the `_Bool` object's and the aggregate scanners are unchanged. The tests take each case through the driver and the intake, and through a checked link where it compiles: the positive typedef, enumerator, `offsetof` and folded-builtin (`__builtin_popcount(7)`) cases, each run and its value checked against GCC's; a retained address converted to an integer (`unsigned long x = (unsigned long)&a;`), reaching the intake's `slice.init`; in an ordinary integer object's initialiser, a direct and a nested conversion to `_Bool` (`int x = (_Bool)(a + 100);`, `int x = 1 + (B)(a + 100);` with `typedef _Bool B;`, and `int x = 1 + (C)(a + 100);` with `typedef B C;`, for `int a[2]`, C17 6.5.6p8), each still refused with `driver.bool-init`; and, as a control on the unchanged scanner, the typed-only reference to an undefined hidden object (`_Bool b = s;`, `docs/TRUST.md`), still refused. Whether this clears the eight projects' sites is that PR's result | none | less than a day |
| RC-2 | Driver: the same for `FoldedRem` (#66) and `Overflow` (#71), one PR each if they differ in size. Tests: a defined folded `%`, its value checked against GCC's, and an unevaluated one (`sizeof (a % b)`, C17 6.5.3.4p2) get through the driver; `INT_MIN % -1`, whose quotient is unrepresentable (6.5.5p6), still fails; a real constant overflow in a system header (6.6p4) stays refused once the second elaboration pass is gone; the existing strict-mode system-header `sizeof(void)` fixture (`tests/run.sh`, expecting `driver.overflow-check`) is updated to its intended new verdict | none | a day each |
| RC-3 | Tracker: a `tests/MANIFEST` record for Tcl 8.6.16 (its headers for the row; its interpreter for Redis's suite, 3.5), the collector's support for a row reading a second record (fetched and verified before use), and SQLite's testfixture units as a row on it | none | a day |
| RC-4 | Tracker: Redis 7.2.17 and curl 8.24.0 records and rows, each configured by a generation step with the host gcc | none | a day |
| RC-5 | Tracker: musl 1.2.5 and CPython 3.15.3 records and rows | RC-4's pattern | a day |
| RC-6 | Build systems: the toy Autoconf project gains `AC_C_CONST`, `AC_CHECK_FUNCS` (of a present and an absent function) and `AC_CHECK_DECLS`; then curl's and CPython's `configure` under `CC=lean-cc` as nightly checks | none for the toy probes; RC-4's and RC-5's records for the nightly checks | a day |
| RC-7 | Intake: calls through a declaration without a prototype, with no arguments (`char f (); … f ()`; C17 6.5.2.2p6, 6.7.6.3p14), as Autoconf 2.71 writes them | none | a day; may split |
| RC-8 | Bounds: definitions, declarations and calls with fixed prototypes of up to 22 INTEGER-class parameters (incoming stack arguments; issue #724), the counterpart of #743's calls out | for the checked interop tests: decision 50's C3 (the link's arity gates) and #552 (the open boundary's arity premise), or their changes made here | a day; may split into intake and ABI |
| RC-9 | Aggregates D: non-volatile bit-field members of the integer types, and their expressions, through the intake (the semantics, `BitField.lean`, exists) | #709's PR A | a day |
| RC-10 | Aggregates E: flexible array members (C17 6.7.2.1p18) in one PR; `const` members in another, after their semantics | #709's PR A; for `const`, the semantics | a day each |
| RC-11 | Enums: objects of enumerated types and their conversions, then their passing (two PRs) | none | a day each |
| RC-12 | Visibility: `visibility("internal")`. GCC documents it as `hidden` with a further processor-specific meaning; whether the x86-64 psABI adds one, and what GCC emits, is checked first. Tests: the emitted symbol's visibility compared with GCC's, and a conflicting redeclaration against the driver's existing first-versus-last visibility guard | none | less than a day |
| RC-13 | Varargs: automatic `va_list` objects (an array of a structure on this target, refused today as `slice.type` and `slice.init`) and definitions with `va_start`, integer and pointer `va_arg`, `va_end` and `va_copy`; then `va_list` parameters (forwarding to a `v` function); floating `va_arg` after floats S3 | floats S3 for the last part | a day each |
| RC-14 | Volatile through the intake (the semantics landed in #162), by access kind | none | a day each |
| RC-15 | Atomics A1 (milestone 9): relaxed `__atomic_load_n` and `__atomic_store_n` of integers and pointers under the sequential semantics, with honest feature detection | a lean-c-frontend profile option and repin | a day here, after the frontend |
| RC-16 | Compile time: profile where `sqlite3.c`'s 6.5 minutes go (preprocessing and elaboration, the driver's checks, the intake, and the proof-free compile path once reached), with `lean-cc --time-report=FILE` (which reports preprocessing, elaboration, the driver's checks and the intake as one `frontend+slice` bucket) and a sampling profiler for the breakdown inside it, under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`, on the patched scratch copy until the unit compiles; a report, no optimisation | none | less than a day |

What each PR's tests must include, where the one-line description is
not enough. One rule covers every intake widening (RC-7 to RC-11,
RC-13 to RC-15): `docs/C-SEMANTICS.md` lists, as *Less defined than
C17* rows and *Known imprecisions*, cases the model gets wrong that a
current refusal keeps out (each row says what keeps it out). A PR that
lifts or narrows a refusal finds every row that names it, and for each
either corrects the model or keeps a targeted refusal, with a test of
the defined case it admits and of the case it still refuses (decision
72). The rows this survey's PRs meet are named below as examples; the
PR's own search is the authority.

* **The tracker rows (RC-3 to RC-5).** A row compiles each source with
  the tracker's own level and standard plus the row's common `defs`
  and `incs` (`scripts/tracker/programs.toml`), and its generation step
  runs with `CC` the host gcc. So a row measures the language blockers
  of the project's sources under its gcc configuration, not its own
  command lines: the option refusals (`-g`, `-Werror=…`) and the
  retries of section 2 are not in it. A project whose units need
  different flags is several rows (Redis: `src`, `hiredis`, the bundled
  Lua and the small dependencies; curl: libcurl and the tool). Each PR
  also adds its records to the hosted tracker's fetch step
  (`.github/workflows/tracker.yml`), without which a fresh runner fails
  verification before collecting any row. RC-3: the collector verifies
  a row's own `record` and nothing else, so RC-3 adds the second-record
  support; the testfixture row's generation step runs SQLite's
  `configure` and makes the headers its units include through
  `sqliteInt.h` (`parse.h`, `opcodes.h` and the others), which needs a
  `tclsh` (the host's, recorded, or one built from the Tcl record),
  besides the Tcl headers the units include. Its tests: the SQLite rows
  collected alone after fetching both records into a clean cache, and,
  with the SQLite record intact, a Tcl input modified after the fetch,
  which must be rejected before generation or compilation. curl's
  generation step runs `configure` and then removes `HAVE_ATOMIC` and
  `HAVE_STDATOMIC_H` (the patch of 3.4, named in the row) until RC-6
  shows what a `lean-cc` configure writes; musl's runs `configure` and
  writes the generated headers, its row passing musl's include
  directories and flags without the options `lean-cc` refuses
  (`-nostdinc`, `-ffreestanding`, `-frounding-math` and the eight
  `-Werror=…`, 3.6), the retained flags recorded in the row.
  The scratch patches (SQLite's atomics, musl's `hidden`) are not rows.
* **RC-6.** `AC_C_CONST` and `AC_CHECK_FUNCS` record `no` and let
  configure finish, while `AC_CHECK_DECLS` stops it, so one exit status
  cannot carry three verdicts. The toy project's existing positive
  harness stays as it is, and each new probe is a separate configure
  asserting its own outcome. `AC_C_CONST`: the cached `no`, the
  header's definition of `const` (differing from gcc's) and the
  rejected invocation with its diagnostic id. `AC_CHECK_FUNCS`, for a
  present function: gcc `yes`, `lean-cc` `no` today, with the rejected
  invocation; for an absent one: `no` from both (the `HAVE_` macro
  absent on both sides), failing at different stages (gcc's link,
  `lean-cc`'s intake). `AC_CHECK_DECLS`: the stop, its message, the
  rejected invocation and no generated header. Autoconf's real probe
  declares a present function with a type it does not have (`char
  getpid ();` for `pid_t getpid (void)`) and an absent one with none to
  complete it from, so after RC-7 what `lean-cc` answers for each is
  RC-7's design to state (a link-only path for the probe, if that is
  what it chooses), and RC-6's tests then assert it. The nightly curl and CPython checks assert their known
  stop ("cannot make CC report undeclared builtins") until F3a lands,
  and then, once #718 and RC-7 have landed too, a finished configure,
  its generated header and the results of the probes that decide it,
  among them the atomics (`HAVE_ATOMIC`, `HAVE_STDATOMIC_H`) that 3.4
  guessed and section 7's choice reads.
* **RC-7.** Admitting the call is more than the intake: the typed
  layer (`Typed.funTypeOk`) requires a prototype and the lowering proof
  uses it, and the image check's prototypes (`ImageCheck.protosOf`)
  omit unprototyped declarations. `char f ();` is compatible with a
  prototyped `char f (int)` definition (C17 6.7.6.3p15), so what the
  link learns from the declaration is the symbol and the emitted call
  shape, not the foreign definition's prototype. How that interacts
  with the link's arity gates and the separate comparison of supplied
  metadata with prototypes (decision 50's C3, `docs/TRUST.md`) is that
  PR's design, keeping the checked-prototype completion PLAN.md
  requires for the Lean runtime. Autoconf's probe is link-only: calling
  a foreign definition through `char f ()` with a different return
  type, or with parameters, is undefined (C17 6.2.7p2, 6.5.2.2p6 and
  p9), so it stays a link test, and the running interop test uses a
  compatible `char f (void)` definition.
* **RC-8.** `Bounds.checkNode` checks the callee's type at each call,
  so a seven-parameter definition is useless with its callers still
  refused, and a `lean-cc` caller of a GCC definition with seven fixed
  INTEGER parameters fails the link's arity gate (`LinkError.arity`)
  until C3, with the open boundary's arity premise (#552) beside it.
  The gate counts INTEGER-class arguments (six registers). RC-8 is
  INTEGER-class only: SSE-class stack parameters need the floating
  signatures and the image check's separate SSE cap
  (`ImageCheck.sseProblems`) lifted, later work. Its tests: 6, 7, 22
  and 23 INTEGER parameters (the last still refused at the intake), in
  both interop directions with GCC. The existing seven
  INTEGER fixture, which expects `LinkError.arity`, keeps its inputs
  and takes the new verdict where the gate goes.
* **RC-9.** Only non-volatile fields of the types C17 6.7.2.1p5
  requires (`_Bool`, `signed int`, `unsigned int`, plain `int`), as
  far as `BitField.lean` models them, with fixtures that tell `_Bool`,
  signed and unsigned fields apart and cover an unnamed zero-width
  field (6.7.2.1p12), and a volatile field still refused. Enumerated
  and the other implementation-defined field types stay refused. Rows
  it meets: unsequenced accesses to overlapping union members with a
  bit-field among them, whose footprint the model can make undefined
  where C17 6.5p2 does not (`f(u.s, u.a = 1)`, and two same-layout
  fields `(u.a = 1) + u.b`).
* **RC-10.** A store through a cast to a `const` member is undefined
  (C17 6.7.3p6), and the memory model can treat the member as writable
  today, which is why it is refused: the `const` member PR needs that
  semantics first, and its tests are an initialised read and the store
  through a cast, undefined in the semantics or refused by a targeted
  check. Flexible array members (6.7.2.1p18) have their own
  type gate, and #709's PR A is not enough to lift it: a decay of the
  member array reached indirectly (through a stored `int (*)[]`, or a
  conditional's arms) is defined even for an empty tail, and the model
  can get stuck there (`docs/C-SEMANTICS.md`). The tests: the direct
  decay (`s.a`) admitted and defined, and the indirect forms either
  defined (if the PR fixes the model) or refused by a targeted check
  (if it does not). The nonempty static GNU initialiser of a flexible
  member is #537's (`flexible-init`), a separate item.
* **RC-11.** GCC chooses an enumeration's compatible type (C17
  6.7.2.2p4): a packed one can be `unsigned char`, and an unpacked
  `int`-width one is `unsigned int` with no negative enumerator and
  `int` with one. The PR uses the frontend's recorded compatible type
  in every case; width only limits which enumerations it admits. The
  first part runs `((enum E)0 - 1) > 0` for a type with a negative
  enumerator and one without (6.3.1.1p2, 6.3.1.8); the passing part
  adds GCC interop in both directions with both kinds and a value that
  tells them apart (6.5.2.2p7).
* **RC-13.** zlib's `gzprintf` passes its list to `gzvprintf`, and
  SQLite's `sqlite3_vmprintf` takes a `va_list` parameter: these are
  `abi-domain` until the `va_list` parameter part, which also decides
  whether a `va_list` function is an entry foreign code may call. The
  first part's tests: a GCC interop fixture whose integer and pointer
  arguments cross from the registers to the stack, with distinct
  values, and a `va_copy` advanced independently (C17 7.16.1.1 to
  7.16.1.3). A row it meets: an ended list (`va_end`), whose bytes the
  model poisons where GCC leaves them intact; the documented gap is a
  later typed use of a copy of those bytes, not a character read, which
  the model allows (`docs/C-SEMANTICS.md`; 7.16.1.3p2, 6.2.6.1p4 and
  p5). The floating part includes the caller's upper bound on the
  vector registers used (`%al`, 0 to 8) and a test that consumes
  distinct `double` arguments from both the register-save area and the
  overflow area. The `va_list` parameter part forwards a partly
  consumed list to a `v` function and checks the values it reads come
  from the intended cursor (7.16p3), in the reverse direction too if
  foreign entry is admitted.
* **RC-14.** Each PR states the access kinds it admits and keeps the
  others refused, and checks the observed accesses' exact sequence
  (count, width and order)
  (C17 5.1.2.3p6, 6.7.3p7). Rows it meets: the zeroing of an omitted
  volatile member, which can become a plain store today; volatile
  bit-fields; and a non-volatile member of a union that overlaps a
  volatile one, whose access the model can refuse because it sees the
  volatile bytes (6.7.2.1p16).
* **RC-15.** The pin's `c_atomic` advertises `_Atomic` and the Clang
  atomic builtins wholesale; turning it on for two relaxed builtins
  would send another project's configure into code the compiler still
  refuses. The PR states the widths and alignment it covers (the
  naturally aligned 1, 2, 4 and 8 bytes, `docs/PROFILE.md`) and what
  the partial slice advertises, keeping `__STDC_NO_ATOMICS__` while
  `_Atomic` is refused (C17 6.10.8.3). Both preprocessing paths (the
  frontend's, and the host `gcc -E` that `lean-cc -E` runs) are
  tested: `__has_extension(c_atomic)` and `__STDC_NO_ATOMICS__` give
  the documented answers (the query that sends SQLite into its atomic
  branch, 3.2); an unsupported builtin name answers no to
  `__has_builtin` (today `lean-cc -E` answers yes to
  `__atomic_fetch_add`), and the two admitted names yes if the partial
  profile advertises them; a valid non-relaxed operation (an acquire
  load) is refused for its order; a 16-byte operation is refused at the
  width decision; and the relaxed load and store compile.

After these, `sqlite3.c`, `shell.c` and `speedtest1.c` are expected to
stop at what this list leaves: the aggregate members outside the
slice that no PR here addresses (packed, over-aligned and incomplete
members among the 3,907), d72-unions (D4), provenance (#361), the
alignment conversions (#361), jumps (#72), the identity pointer casts
and other void-ptr conversions, `slice.call-order` (#786), the
abi-domain cases the PRs above leave, `shell.c`'s gnu-ext (104), and
`__int128` unless built with `-DSQLITE_DISABLE_INTRINSIC`. Then come the
backend, the links and the image checks, the shell's tests,
`speedtest1`'s run with its named query script, and the testfixture's
Tcl suite, with its exclusions recorded. The protocol compile-time
measurement is independent of these: it can be taken as soon as
unpatched `sqlite3.c` compiles to an object under the benchmark's
defines (3.2), and nothing in milestone 12 waits for it.

**The first independent PR is RC-1**: it depends on nothing in flight,
its code change is local to the driver (with the restriction text of
`docs/C-SEMANTICS.md` and end-to-end fixtures), and it may remove the
`driver.bool-init` refusal from the eight projects above that have one.

## 7. What this plan does not decide

* The order of the language PRs that other plans own (fn-ptr, aggregates
  A to C, floats): this plan only says which projects wait for them.
* Whether Redis or curl is milestone 12's large multithreaded
  application. Both are surveyed. In the surveyed configuration curl is
  closer by the counts (its gaps are fewer kinds, and with the patched
  header it needs no atomics), and Redis's test suite is easier to run
  (Tcl only); either needs #371 for its threads to be covered by the
concurrent entry, and neither for its build unless its configuration
keeps a `_Thread_local` object beside a `pthread_*` reference (4.4). A native `lean-cc`
  configure of curl may choose differently, so the choice waits for
  RC-6's result and RC-4's rows.
* The musl profile (D3) and union members (D4).
* Performance targets: milestone 8's. The protocol compile-time
  measurement starts when unpatched `sqlite3.c` compiles to an object
  with `lean-cc -c` under the benchmark's defines; RC-16 is a profile, not that measurement.
