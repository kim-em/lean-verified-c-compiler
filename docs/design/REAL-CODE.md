# Real code at scale (milestone 12): plan

Status: **plan; milestone 12 has not started.** This document says which
real projects milestone 12 builds, what each needs from `lean-cc`, how
close each is, how its gaps map onto the software tracker's unblockers
(`scripts/tracker/unblockers.toml`, `docs/TRACKER.md`) and onto
milestones 4, 5, 9 and 10, and which pull requests come first. It
changes no code and no rule. PLAN.md (*Milestones*, item 12; *Testing*,
items 3, 4, 6, 7 and 9) stays the authority; where this document and
PLAN.md differ, PLAN.md wins and this document is wrong.

Snapshot base: `main` at `92c88697b496225f7cded6f5887ac58f0970fffa`
(2026-12-19; the survey itself ran at `33330ef68`, section 2). The
statuses of PRs and issues below are as of that commit, and are
refreshed whenever this branch merges `main`.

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
systems*). This plan surveys Lua and zlib because they are smaller than the
milestone 12 projects and exercise the same slices (zlib is also closer
than any of them, Lua is behind SQLite: section 3); it does not make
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
  can express (section 6, *Required test cases*, RC-3 to RC-5). The other numbers, the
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
| 0 | inih r58 (`ini.c`) | 0/1 | fn-ptr and aggregates (the one unit; the tracker also puts its identity cast under void-ptr)¹ | the tests' non-PIC compile and `-no-pie` link (3.0) |
| 1 | zlib 1.3.1, the library and `make test`'s `example.c` and `minigzip.c` | 3/17 | aggregates 10, fn-ptr 8, void-ptr 7, bounds 6, enums-abi 5 | `testshared`: the `-fPIC` build, its version script, its exports, and the `zcalloc`/`zcfree` addresses under PIC (3.1) |
| 2 | SQLite 3.55.0: `sqlite3.c`, `shell.c`, `speedtest1.c` | 0/3 | see 3.2 | the `driver` checks, atomics, compile time |
| 2a | SQLite's testfixture: `sqlite3.c` again and 89 test and extension units | 12/90 | fn-ptr 77, bounds 46, aggregates 37, floats 35, provenance 20 | `-g` (every unit), Tcl, the `__sync_synchronize` fence of its `SQLITE_THREADSAFE=1` build, external function addresses under its `-fPIC` compile (3.2) |
| 3 | Lua 5.4.9 (33 units) | 0/33 | pic 18, fn-ptr 12, floats 11, aggregates 9, d72-sequencing 5 | `setjmp`/`longjmp` |
| 4 | curl 8.24.0, libcurl and the tool | 78/238 | enums-abi 139, aggregates 136, fn-ptr 104, abi-domain 63, bounds 36 | configure (4.3); its threads' coverage (#371) |
| 5 | Redis 7.2.17 with its bundled dependencies | 9/146 | aggregates 89, fn-ptr 80, provenance 63, enums-abi 52, functions 44, floats 42 | `-g`, `-Werror=…` and hiredis's bare `-Werror`, hiredis's `-fPIC` function addresses, atomics, `llroundl`; its threads' coverage (#371) |
| 6 | musl 1.2.5 | 79/1320 (260 past `hidden`) | pic 1068; past `hidden`: aggregates 555, bounds 491, asm 478, volatile 377 | a libc profile (3.6) |
| 7 | CPython 3.15.3 | 5/398 | frontend 351 (336 of them the pyatomic `#error`, 3.7) | atomics, TLS (its thread-state globals) and so the concurrent entry's stream gate (with `%s` output) and GNU `pthread_getattr_np`, `pthread_getname_np` and `pthread_setname_np`, foreign objects and PIC function addresses in its shared extension modules, configure, `-g` |
| 8 | the generated-C bootstrap (a local sample of emitted C) | 0/107 | atomics 107 | milestone 14's prerequisites |

¹ inih's one unit has 23 fn-ptr diagnostics and one aggregates
diagnostic.

The order is by how much stands between the project and a build, using
what the first stages show and what is known to be behind them; a
project with fewer, smaller, already-owned gaps is closer. Each
project's readiness below lists the prerequisites the survey found; a
project's full build may meet more, which its own PRs record when they
reach them. The survey predates #776 (merged as 846ab347b): its
`bounds` counts include `bounds.params` refusals of definitions and
calls of 7 to 12 parameters, which #776 has cleared between `lean-cc`
units (zlib's eight-parameter `deflateInit2_`, SQLite's 7 to 11, all
150 of curl's `bounds` diagnostics, Redis's and CPython's, and musl's
internal calls such as `fgetgrent.c`'s seven-parameter call of
`__getgrent_a`: 432 of musl's 491 `bounds` units have no other
`bounds` refusal). The `bounds` refusals that stay are the two
pointer-conversion checks (#361; C17 6.3.2.3p7), a conversion to a
pointee the intake's size check takes as larger and one to a structure
or union of a stricter alignment (in units: musl 32 and 7, Redis 9 and
5, SQLite's testfixture 4 and 3, zlib 1 and 3, CPython 1 and 2; and in
diagnostics, SQLite's `sqlite3.c` 25 and 96 and `shell.c` 1 and 0), musl's
volatile globals (`bounds.volatile`, the volatile row) and
checked calls to foreign definitions of more than six INTEGER
parameters, which the link model's arity gate refuses until decision
50's C3, such as the testfixture's calls to Tcl's seven-parameter
`Tcl_GetIndexFromObjStruct` and, through `zipfile.c`'s `deflateInit2`
macro, to the host zlib's eight-parameter `deflateInit2_` (zlib's own
build defines it in a compiled unit, so is not gated). Each row in more detail:

### 3.0 inih

`ini.c` needs function-pointer parameters, indirect calls and the
function-pointer casts (`(ini_reader)fgets`, and the same-type
`.cast` of `ini_reader_string`), which are fn-ptr F3a (#752) and F3b,
and one uninitialised automatic structure, aggregates PR A (#718). F3b
keeps the refusal of the identity cast `(ini_reader)ini_reader_string`
(C17 6.5.4p5 gives it no effect): #808 admitted the identity casts of
object pointers (`Slice.identityPtrCast`) but not of function pointers,
which `Slice.Ty` has no type for, so `ini.c` (which compiles
`ini_parse_string` whatever the tests run) still needs that cast
admitted by a later function-pointer PR: F3b-i (#782) leaves it refused,
and the rest of F3b (plan #712) is where it belongs.
PLAN.md (milestone 5) lists these, and ordinary string-literal intake
and lowering, which have landed since (`docs/C-SEMANTICS.md`, *String
literals*). The Meson harness today
accepts a build or a clean refusal and, on a successful build, asks for
inih's tests to be added (`tests/build-systems/run.sh`); the gate that
then requires a successful build and inih's own tests against untouched
pinned baselines is milestone 14's (#245's entry there). The harness
builds the static library only; the test runner still to be written
must compile the unit that forms `(ini_reader)fgets`, a shared-library
function's address, without PIC (`-Db_staticpic=false`: Meson's default
compiles a static library's units with `-fPIC`, and a PIC compile
refuses forming the address of a function with external linkage,
`docs/design/CODE-MODELS.md`) and link inih's test executables with
`-no-pie` (under `-pie` `ld` refuses that address until the GOT access
CODE-MODELS.md leaves to a later slice). The workaround stays until
that address is supported in a PIE, not merely until the first PIC
slice (PLAN.md, milestone 5, says the latter; reported as pre-existing). PLAN.md's
coverage qualification carries over: inih's file-based tests call
`fgets` through `ini_reader`, whose stream parameter is `void *`, not
`FILE *`, a call through an incompatible function type (C17 6.3.2.3p8,
6.5.2.2p9), so passing them does not claim theorem coverage of that
call. **inih is the first real project expected to compile**, once
F3a, F3b-i, the later F3b PR that admits the function-pointer identity
cast (plan #712) and aggregates PR A land; nothing in this plan is needed
for it beyond that work.

### 3.1 zlib

The survey compiled the 15 library sources, `example.c` and
`minigzip.c` once each, with the flags of the tracker's `zlib` row
(`scripts/tracker/programs.toml`: `-O1 -std=gnu17 -DHAVE_UNISTD_H
-D_LARGEFILE64_SOURCE=1`), which compiles the library only; the two test
programs were added for the survey. They
need aggregates (the `z_stream` and `gz_state` structures: assignment,
uninitialised locals, multidimensional arrays: #709's PRs A to C),
fn-ptr (the `zalloc` and `zfree` members: F3b), void-ptr (identity
pointer casts, 62), bounds (a definition and calls of eight parameters,
cleared by #776; conversions from `struct internal_state *`, incomplete there, whose
alignment the intake estimates as 1, to `struct inflate_state *`), enums-abi (assignments and promotions of
enumerated values), abi-domain (`gzvprintf`'s `va_list` parameter) and
one variadic definition (`gzprintf`, varargs-defs). The two test
programs also call `exit`, which C17 makes `_Noreturn` (7.22.4.4p1) and
glibc's `<stdlib.h>` declares with GNU `__noreturn__`, a declaration the
frontend records as `noreturn`, which the intake refused (`slice.function`)
until the admission of `noreturn` functions (the `functions` row, 5.1;
docs/design/SLICES.md, *`_Noreturn` functions*).

`make test` is more than those units: it runs `teststatic` and
`testshared` (the same programs linked against the shared library,
whose objects are compiled with `-fPIC`), and `configure` adds `test64` (the programs
built with 64-bit file offsets) where it enables large-file support. The
exit test keeps every variant `configure` enables; the checked
`-shared` link and a consumer's link against a checked library have
landed (#667, #725), but `testshared` also needs what the checked
shared link refuses today: zlib's GNU/Linux recipe links with
`--version-script,zlib.map`, whose named version nodes and versioned
exports the check refuses, and the map makes `z_errmsg` local, so
dropping it exports a data definition the profile refuses to export;
and `deflate.c` assigns `zcalloc` and `zcfree` to callback members,
implicit conversions of external function designators (C17 6.3.2.1p4)
that F3a's PIC address guard refuses. A `configure` that falls back to
a static-only build is a different verdict from one that enables and
passes `testshared`; the record says which. The shared library is
built from PIC objects; `examplesh` and `minigzipsh` reuse the static
tests' `example.o` and `minigzip.o`, and `test64` compiles its own test
objects with `_FILE_OFFSET_BITS=64`. The CMake build test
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
   outside the slice, 3,907 diagnostics with one shared message, which
   the checker gives both for an aggregate outside the slice (a packed
   or over-aligned structure, whatever its members) and for a member
   outside it (incomplete, flexible, over-aligned, `const`, `volatile`
   and others), so the count does not say which;
   array decays, 689; uninitialised structures, 324; bit-field
   expressions, 556), fn-ptr 2,334 (members, parameters, null function
   pointers, indirect calls), floats 623, bounds 412 (definitions and
   calls of 7 to 11 parameters, cleared by #776; structure-pointer conversions to a
   stricter alignment under the intake's conservative estimate, such as
   from the incomplete `struct sqlite3_stmt` to `struct Vdbe`), volatile 273, d72-unions 170 (159 `slice.union-addr` diagnostics and
   11 `slice.union-unseq`, two conservative syntactic guards, D4), varargs-defs 164 (SQLite's
   own `printf`), void-ptr 89 (57 identity pointer casts, 32 other
   pointer conversions), jumps 78 (all `slice.goto-back`: a conservative guard that refuses a
   backward `goto` when a block enclosing both the jump and its label
   declares an automatic object without an initialiser (a block-scope
   `static` is lifted and does not count), whether or not the jump
   crosses it, `docs/C-SEMANTICS.md`; since narrowed to a jump back
   across such a declaration in source order, within its block, or one
   inside a block with an object that has no declaration item, such as
   a compound literal's), provenance 67 (36 conversions of computed pointers, 31
   type-changing conversions used for an access), unsupported 13
   (`unsigned __int128` in `sqlite3Multiply128` and `sqlite3Multiply160`),
   d72-sequencing 13 (all `slice.call-order`), abi-domain 11 (the
   `va_list` entries `sqlite3_vmprintf`, `sqlite3_vsnprintf`,
   `sqlite3_str_vappendf` and `sqlite3VMPrintf`, and seven definitions
   such as the parser's `yy_shift` with parameters outside the ABI
   relation's domain). The `__int128` code is under `SQLITE_USE_UINT128`,
   which `-DSQLITE_DISABLE_INTRINSIC` leaves undefined (read from the
   source, not measured).

`shell.c` (1,691 diagnostics) needs fn-ptr 990, floats 288, gnu-ext
104, varargs-defs 97, aggregates 83, bounds 71, provenance 32,
volatile 17, void-ptr 5 and one each of jumps (a backward jump),
abi-domain, functions and d72-unions; `speedtest1.c` (131) needs fn-ptr
80, varargs-defs 20, floats 15, aggregates 10, gnu-ext 2 (two
statement expressions), bounds 2 and one each of functions and
d72-sequencing (a `slice.call-order`), and no volatile, provenance or
jumps work. The gnu-ext statement expressions are glibc's expansion of its `assert` calls under
`-std=gnu17` (C17 7.2.1.1). `speedtest1.c` calls `exit` (from
`fatal_error`), and the testfixture's units `exit`, `abort` and Tcl's
`Tcl_ExitThread`, declared with GNU `__noreturn__` (glibc) and
`noreturn` (Tcl's `TCL_NORETURN`), which the frontend records as
`noreturn` (C17 7.22.4.1p1, 7.22.4.4p1 and 6.7.4p8 for the standard
forms), refused (`slice.function`) until the
admission of `noreturn` functions (the `functions` row, 5.1;
docs/design/SLICES.md, *`_Noreturn` functions*), whether or
not a run takes those paths. The testfixture is 90 units:
`sqlite3.c` again and 89 test and extension units (`test1.c`,
`tclsqlite-ex.c`, `fts5_tcl.c` and so on). Its Makefile builds the
amalgamation with `-DSQLITE_THREADSAFE=1`, whose `sqlite3MemoryBarrier`
uses GNU's `__sync_synchronize()`, refused (`profile.atomics`) in the
recorded replay, so RC-15's relaxed load and store are not enough for
it: the fence is needed too (C17's standard fences are 7.17.4), or a
different, validated testfixture configuration. Its generated Makefile
also compiles every unit with `-fPIC` (`CFLAGS.core`, which `main.mk`
adds to each compile), and the amalgamation forms the addresses of
functions with external linkage (`sqlite3_free`, passed as a destructor
by `upperFunc`: C17 6.3.2.1p4), which F3a's PIC address guard refuses
whether or not the unit defines the function (`Driver/FnAddr.lean` on
#752); so the testfixture also needs that address in a PIC compile
(the GOT access `docs/design/CODE-MODELS.md` leaves to a later slice),
or a configuration that compiles it without `-fpic`/`-fPIC` (`make
CFLAGS.core=`, not tried). All its units are
compiled with `-g`, which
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
calls the theorem does not cover; that is an exclusion to record. In
the survey build it was also an intake gap: the host glibc declares
`_longjmp` with GNU's `__noreturn__` attribute, which the frontend
records and the intake refused on a retained declaration
(`Slice.checkFunction`, under `functions`); the admission of `noreturn`
functions (docs/design/SLICES.md, *`_Noreturn` functions*) has cleared
that, and the exclusion of the nonlocal transfer itself stays. `_longjmp` is POSIX's interface, not C17's;
C17 7.13.2.1 specifies the analogous `longjmp`.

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
enumerated or `va_list` parameters, among others), bounds 36 (all `bounds.params`, cleared by #776),
varargs-defs 16 (its `printf` family).

Its default threaded resolver calls pthreads directly (13 `pthread_*`
imports). The sequential compiler entry can compile those calls as
foreign calls once their ordinary intake prerequisites land: the saved
replay of `lib/curl_threads.c` refuses `pthread_create`'s function
pointer parameter and the conversion of `curl_thread_create_thunk` to a
pointer (C17 6.3.2.1p4) with `slice.type`, fn-ptr's F3a and F3b. Then,
before and after milestone 10, the program runs as an
empirical test, outside the theorems once a second thread has
observable activity (a foreign helper thread with no observable effect
leaves the run inside the thread premise; `docs/design/CONCURRENCY.md`,
6.1). Milestone 10's concurrent entry,
which a theorem covering the threads needs, refuses every unit
reference to a `pthread_*` name (the 2026-12-17 pthread ruling); #371
lifts the POSIX part only, and GNU `_np` names stay refused
(`docs/COMPLETENESS.md`). `--disable-threaded-resolver` removes the resolver's threads, not every
`pthread_*` reference: with POSIX threads detected and the survey's two
atomics macros unset, `curl_global_init` still calls
`pthread_mutex_lock` and `pthread_mutex_unlock` (`easy_lock.h`), so
that configuration still meets the concurrent entry's `pthread_*` gate;
and it is not *the multithreaded application*. curl's test suite
(`tests/runtests.pl`) needs perl, python for some servers, and curl's
own test servers and helpers, which are C programs (`tests/server`, for
example `sws`); the record says which of those `lean-cc` builds and which
are host tools, and which tests the TLS-disabled configuration skips.

### 3.5 Redis 7.2

Built with `MALLOC=libc` (no jemalloc) and without TLS. 108 of the 146
units (the Makefile's deleted `<stdatomic.h>` probe, `foo.c`, is left out) are compiled with `-g` (`DEBUG=-g -ggdb` in `src/Makefile`), and
98 with `-Werror=deprecated-declarations` (`WARN`); at the run
`lean-cc` refused both (`-g` until milestone 11, accepted since its
D1b3a; `-Werror=NAME` with C input until lean-c-frontend can make a
warning an error). The bundled hiredis's
seven compiles also pass a bare `-Werror` from its own `WARNINGS`
(`deps/hiredis/Makefile`), which `WARN=` does not remove, and are
compiled with `-fPIC` although Redis builds hiredis's `static` target
(`deps/Makefile`); its `alloc.c` forms the addresses of external
functions (`malloc`, `free` and the rest of `hiredisAllocFns`, C17
6.3.2.1p4), which F3a's PIC address guard refuses, so hiredis also
needs that address in a PIC compile or a non-PIC build of it with a
non-PIE executable link (not tried). Past them: aggregates 89,
fn-ptr 80, provenance 63, enums-abi 52, functions 44, floats 42, bounds
26, and atomics in 11 units: `atomicvar.h` selects C11 atomics, the
`__atomic` builtins or the `__sync` builtins, and otherwise stops with
`#error`, so Redis has no build without atomics. Redis creates its
background I/O and job threads with direct `pthread_*` calls (18
imports): built through the sequential entry as curl's are, once the
same function-pointer prerequisites land (`bio.c` passes its thread
function to `pthread_create` the same way), and needing #371 for the
concurrent entry's coverage, and beyond #371 the admission of GNU
`pthread_setname_np` or a configuration without it: on Linux
`redis_set_thread_title` expands to it (`src/config.h`), in the
background workers too. Its test suite is Tcl
(`runtest`), which searches `PATH` for exactly `tclsh8.5`, `tclsh8.6`
or `tclsh8.7` and exits otherwise: the host's, or the interpreter built
from RC-3's Tcl 8.6 record, checked and exposed as `tclsh8.6`; Tcl headers and a library are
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
260 of 1,320 units compile (the replay's one configure probe, `conf<PID>-<PPID>-1.c`, which `configure` deletes on exit, is left out), and the rest need aggregates 555, bounds
491 (432 with only `bounds.params`, cleared by #776, 3), inline assembly 478 (system calls), volatile 377, abi-domain 273,
unsupported 270 (`long double`, which PLAN.md excludes), floats 265,
functions 189, void-ptr 178, attributes 166 (`weak`, `alias`), complex
46, and a few more (section 5.1).

musl needs a profile of its own, beyond the unblockers. A C library
defines the reserved names and the library functions that `lean-cc`'s
semantics and link checks treat as the environment's (`memcpy`,
`malloc`), and the test programs then link against it rather than
glibc. Every test executable's link against that musl build, not the
host's C library, is checked (*Testing* item 6). For a shared
`libc.so` the driver refuses what a libc build's link uses today: its
checked `-shared` link refuses `-nostdlib`, `-nostartfiles`, startup
objects other than gcc's default ones and user linker scripts
(`sharedRefusal`, `Driver/Build.lean`; `docs/DRIVER.md`), and every
linker option outside its list (`sharedLdOptions`). musl's `libc.so`
rule always passes `-nostdlib -shared -Wl,-e,_dlstart`, and the entry
option `-e` is outside that list; the surveyed `configure` also selected
`-Wl,--sort-section,alignment`, `-Wl,--sort-common`,
`-Wl,--exclude-libs=ALL` and `-Wl,--dynamic-list=./dynamic.list`
(`LDFLAGS_AUTO`), all outside it too, which a configuration might
drop where `-e` cannot be. Those refusals are the `-shared` path's
only: an executable's link may use a
linker script of its own and still pass the image check (the
`own-dropfnote` case of `tests/link-image.sh`), so what a test
executable's link against musl needs is a matter for D3's
arrangement, not a listed refusal. Whether the tests link a static archive or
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

Four gates. First, `configure` with `CC=lean-cc` fails (section 4.3).
Second, with gcc's
configuration, 336 of 398 units stop before the
intake
at `#error "no available pyatomic implementation for this
platform/compiler"`: CPython 3.15 requires C11 atomics or GCC's atomic
builtins and has no fallback. Atomics (milestone 9) therefore gate
CPython entirely; its threads are created with direct `pthread_*`
calls, which the concurrent entry admits only after #371, for the
POSIX names; the surveyed configuration also calls GNU
`pthread_getattr_np` (`Python/ceval.c`, `HAVE_PTHREAD_GETATTR_NP`),
`pthread_getname_np` (`Python/traceback.c`, `Modules/_threadmodule.c`)
and `pthread_setname_np` (`_threadmodule.c`), in units that read the
thread-local `_Py_tss_tstate`, and these stay refused after #371, so the
build also needs their admission or a configuration that omits them (milestone 10 covers the admitted subset of the C11 calls:
`mtx_timedlock`, `cnd_timedwait`, `thrd_sleep`, `thrd_detach` and
`tss_delete` among others are refused, `docs/design/CONCURRENCY.md`). The other 15
`frontend` units: 12 initialise with incompatible pointer types
(`conv.incompatible-pointer`, a constraint violation gcc 11 accepts
as an extension, warning only under `-Wpedantic`, not with the build's
recorded `-std=c11 -Wall -Wextra`, as the limited-API modules do), two SIMD units
(`Hacl_Hash_Blake2s_Simd128.c`, `Hacl_Hash_Blake2b_Simd256.c`: vector
types and their builtins) and `_ctypes_test.c` (`#pragma pack`,
unsupported attributes). Its build also passes `-fno-strict-overflow`
(refused by design: it implies `-fwrapv` and `-fwrapv-pointer`), `-g`
and `-fno-omit-frame-pointer` (refused at the run until the backend has
them; `-g` accepted since milestone 11's D1b3a), and
a few units ask for `-msse3`, `-msse4.1`, `-msse4.2` or `-mavx2`
(beyond the baseline target); a `lean-cc` configure would have to drop
or not select each. Third, behind the atomics: `Python/pystate.c` defines `_Py_tss_tstate`,
`_Py_tss_gilstate` and `_Py_tss_interp` with `_Py_thread_local`, GNU
`__thread` once the driver defines `__STDC_NO_THREADS__` (CPython
defines `WITH_THREAD` unconditionally), and the sequential intake
refuses thread-local objects (C17 6.2.4p4), so CPython also needs
milestone 9's TLS lowering, milestone 10's concurrent admission, and
the checked TLS link (4.4). Through the concurrent
entry a unit's stream calls are refused too (`docs/design/CONCURRENCY.md`,
*streams*), and `pystate.c` calls `fprintf(stderr, …)` (C17 7.21.6.1)
whether or not a run reaches it, so CPython's build needs that gate
lifted (the stream model of `docs/design/CONCURRENCY-STDIO.md`, #430,
implemented), not only #371; and that model still refuses formatted
output with a `%s` conversion (`docs/design/CONCURRENCY-STDIO.md`),
which `Python/import.c`, a unit with a thread-local object of its own
(`pkgcontext`), writes in its `-X importtime` `fprintf` whether or not
a run enables it (C17 7.21.6.1p8), so the build needs that admission
too, or a configuration that removes the call. Fourth, the default build makes extension
modules shared objects (`math` among them, `Modules/Setup.stdlib`),
and `mathmodule.c` reads `PyExc_ValueError`, an object the interpreter
defines: a foreign object, which the first checked shared-object
profile refuses (`docs/design/CODE-MODELS.md`, D3, *Foreign objects are
refused first*), so those modules need that profile's GOT access to
foreign objects; and they are compiled with `-fPIC`, where
`mathmodule.c` passes external functions as pointers (`FUNC1D(sin, sin,
…)` gives `sin` to `math_1`, C17 6.3.2.1p4), which F3a's PIC address
guard refuses before any link, so they need that address in a PIC
compile too. A configuration that builds them into the interpreter
avoids both (not tried).

### 3.8 The generated-C bootstrap

Every one of the 107 sampled emitted units stops at `lean.h`'s atomics (its
reference counts, `_Atomic` and `__atomic_fetch_sub`), as the tracker's
`lean-*` rows show. PLAN.md, *Testing* item 4, lists the rest:
milestone 14's prerequisites for `lean.h` and Lean's emitted C, and
floating-point pointers (`lean_float_array_uget` and `uset` dereference
`double *`), which are in the intake since #869. Ordinary string literals in expressions, which item 4 also
names, are in the intake now (`docs/C-SEMANTICS.md`, *String
literals*). The bootstrap is last.

## 4. Gaps beyond the language

### 4.1 Driver options real builds pass

| Option | Who passes it | `lean-cc` today | Where it is fixed |
|---|---|---|---|
| `-g` | Redis (`DEBUG`), SQLite's `configure` (default `CFLAGS`), CPython (`OPT`); Meson's default build type | accepted since M11 D1b3a: levels 1 and 2 give line tables (no variable locations yet; `-g3` refused) | milestone 11 (D1b3a, line tables; D2, variable locations). Before D1b3a, by D1 (a), each build turned it off with its own control: Meson `-Ddebug=false` (as `tests/build-systems` does), Redis `make DEBUG=`, SQLite `CFLAGS` given explicitly, CPython `OPT` in `configure`'s environment |
| `-Werror=NAME` | Redis (`WARN`), CPython, a gcc-configured musl | refused with C input (the frontend cannot make warnings errors) | D2 (a): a lean-c-frontend request |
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
flags (`fetestexcept`, C17 7.6.2.5), sets another rounding mode, or
needs `#pragma STDC FENV_ACCESS ON` (7.6.1p2, 7.6.3) is classified by
the premises as written, not restated here: the floating-point
premises of `docs/TRUST.md` (the status flags and control bits at
transfers between compiled and foreign code), the floating profile of
`docs/PROFILE.md`, *Floating point* (compiled code entered with the
default control bits; `FENV_ACCESS` not implemented), and the intake's
pragma and `slice.fenv` refusals (`docs/design/FLOATS.md`,
`docs/C-SEMANTICS.md`). A pass of a test whose code asks for
environment access the compiler does not implement is not evidence. For the flag tests and the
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

`BoolInit` checks the initialisers of the initialised objects of
`p.globals`, which have static or thread storage duration (so a
`_Thread_local` object whose initialiser the scanner refuses stops
here, before the intake's TLS refusal; one it passes reaches that
refusal if the other pre-intake checks, such as the visibility check,
pass too), whose type is an integer type of the AST (`.int`) or an array
of one (not an enumerated type), or a structure or union or an array of
them (`Driver/BoolInit.lean`), and has three scanners. A `_Bool` object's initialiser refuses every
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

Autoconf's own probes are C programs, and four of them failed under
`lean-cc` before fn-ptr F3a (#752); three still do, and the fourth
still does under a PIC compile (its row), so a project configured with `CC=lean-cc` is
misconfigured or stops:

| Probe | The program's construct | Unblocker | Effect |
|---|---|---|---|
| `AC_PROG_CC`'s C99 test (Autoconf 2.71) | `int dynamic_array[ni.number];`, a variable length array, unconditionally | vla (milestone 9) | the compiler is reported as not C99; Expat's `configure` then stops ("Expat requires a C99 compiler"), and others carry on |
| `AC_C_CONST` | an uninitialised automatic structure | aggregates (PR A, #718) | `const` is defined away, and configure carries on |
| `AC_CHECK_FUNCS` (Autoconf 2.71) | `char f ();` called as `f ()` | functions (unprototyped declarations) | every function is reported missing, and configure carries on |
| the undeclared-builtins check of `AC_CHECK_DECLS` (Autoconf 2.70 on) | `(void) ac_decl;`, a function designator converted and discarded | fn-ptr (F3a, #752) for a PIE or non-PIE compile; pic (the GOT, #859) under `-fPIC` | before F3a, `configure` stopped: "cannot make CC report undeclared builtins" (curl, CPython), hiding the probes after it. Since F3a an explicit PIE compile (`-fPIE`) passes it, and since PR #1336 (the non-PIE guard moved to the link; the GOT stays on #859) a `-fno-pie` compile, or an unflagged one where the host GCC's default is not PIE, does too (the probe only compiles; a dynamically linked non-PIE link of the address, with no lean-cc unit of the executable defining the function, would meet `[driver.fn-addr-nopie]`); `-fPIC` gets `[driver.fn-addr-pic]` (`int fclose(void *); int main(void) { (void)fclose; return 0; }`): the driver's address scan is conservative, though no address is emitted |

Expat's row was checked on the current main's `lean-cc`: its configure
is Autoconf 2.71's, and the first refusal in the decisive check, the
C99 test, is its VLA (`profile.vla`). The `__STDC_NO_VLA__` the profile
defines does not help, since 2.71's test does not consult it. The same
test also defines a variadic function with automatic `va_list`
objects, `va_copy` and `va_arg` (of a `double` too), and a flexible
`double` array member it subscripts (a pointer to a floating type, in
the slice since #869), which the VLA hides: with the VLA replaced by a fixed array, the
`va_list` declarations get `slice.type` and `slice.init`. So the
milestone 5 Autoconf project needs the VLA slice and those (RC-13 with
its automatic `va_list` objects and floating part, and RC-10; the
floating pointers are in since #869; a partial list: the pinned probe
also passes an unnamed `double` argument, #868, and has other refusals,
docs/TESTING.md's inventory of it), or Expat regenerated with an Autoconf whose C99 test avoids
the VLA, a change to the pinned record whose whole replacement test
would need its own check. The toy Autoconf project
(`tests/build-systems/autoconf`) calls `AC_PROG_CC`, whose C99 test
fails there too without stopping it, and none of the other three (its
checks are hand-written link probes), which is why its configure
passes. musl's hand-written `configure` passes. Redis has
no configure.

### 4.4 The C library surface

The projects call into glibc and the host's Tcl through foreign calls.
The image check validates the executable's reference to each imported
function it calls through the PLT (its slot and relocation; an imported
object such as `environ` is reached otherwise, through a copy
relocation), not which definition the trusted
dynamic loader then selects (interposition can change that without
changing the checked image; `docs/design/LINKING.md`), so the premise
that the definition is compatible with the declaration stays
(`docs/TRUST.md`). It compares the INTEGER and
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
`modf`'s `double *` is a pointer to a floating type, which the intake
admits since #869 (`docs/design/FLOATS.md`, section 17), as the
bootstrap needs as well (3.8). The builtin forms (`__builtin_floor` and the like) are a separate
unblocker, `math-builtins`.

Threads and signals are not milestone 10's alone. Milestone 10's
concurrent entry covers units that use the admitted subset of the C11
thread calls (CONCURRENCY.md's refusals include `cnd_timedwait` and
`thrd_sleep`) and refuses a unit referencing any `pthread_*` name (#371
lifts that for the POSIX names; GNU `_np` names stay refused); the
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

The map covers the survey's unblockers and the work sections 3 and 4
assign to them; a gap with an unblocker of its own outside the survey's
top list (`math-builtins`, #536, 4.4) and the measured compile time
(3.2, RC-16) are named where they are found, not here. The third column is what exists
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
| fn-ptr | 4 | F3a #752; F3b-i #782 (plan #712 for the rest of F3b); #727 (documentation and raw-lowering follow-ups of F2) | inih, zlib, SQLite, Lua, curl, Redis, Autoconf | the largest by diagnostics in SQLite after aggregates |
| aggregates | 4 (structs) | PRs A #718, B #771 (structure assignment), C #778 (arrays of arrays); plan #709 | all | bit-field members and expressions and `const` and flexible array members are beyond #709 (RC-9, RC-10) |
| floats | 4 (floats) | S2b2b is PR #800 (open, now against main), then S3 | SQLite, Lua, Redis, curl, musl, CPython | also gates the `<math.h>` imports |
| enums-abi | 4 | semantics merged (#205, #219, #220) | curl (139 units), Redis, zlib, CoreMark | RC-11 |
| abi-domain | 4 | the ABI relation's C side merged (decision 50, #284) | curl (63), musl (273), Redis (22), CPython (8), zlib (2), SQLite (11 diagnostics) | its cases fall to other PRs: enumerated parameters to RC-11's second part, `va_list` parameters to RC-13's, aggregate parameters and results to milestone 4's slice of structures and unions passed under the ABI (PLAN.md), which must widen `AbiMatch`'s domain (`SigCovered` covers scalar parameters and `RetCovered` scalar or `void` results, `VerifiedCCSpec/C/AbiDomain.lean`; decision 50's PRs through C3 leave them outside it), musl's `long double` to its PLAN.md exclusion (Redis's `llroundl` is pending, 4.4) |
| bounds | — | PR #776 merged (846ab347b: `Bounds.maxParams` 22, the incoming stack loads, an accept fixture in which GCC-compiled code calls its definitions of 14 and 22 parameters, and the 23-parameter refusal); the link model's arity gate of six fixed INTEGER parameters on a checked foreign callee stays (`LinkError.arity`, decision 50's C3); issue #361 for the alignment conversions | the survey's `bounds.params` refusals (SQLite, zlib, curl, Redis, CPython) are cleared by #776 (3); what stays: the two pointer-conversion checks, to a pointee taken as larger and to a stricter-aligned structure or union (musl, Redis, SQLite's `sqlite3.c`, `shell.c` and testfixture, zlib, CPython; counts in 3), the testfixture's calls to the foreign Tcl `Tcl_GetIndexFromObjStruct` (seven parameters) and host zlib `deflateInit2_` (eight, from `zipfile.c`) for RC-8, and musl's volatile globals | RC-8: checked calls out to GCC definitions of more than six INTEGER parameters, past the arity gate, which needs decision 50's C3 (and #552 for the legacy boundary premise); the alignment conversions (C17 6.3.2.3p7) stay with #361, outside RC-8 |
| varargs-defs | 4 (varargs) | source semantics merged (#161: variadic definitions, `va_start`, `va_arg`, `va_copy`) | SQLite, zlib, curl, Redis, Lua, musl | RC-13 |
| volatile | 4 (volatile) | semantics merged (#162; `docs/C-SEMANTICS.md`, *Volatile accesses*) | SQLite, musl | RC-14 |
| void-ptr | 4 | retired: #808 admitted the identity pointer casts of object pointers, its last refusals in the collected programs; `void *` and #440's conversions merged | none (historically inih, SQLite, zlib, Redis, musl, CPython) | none; inih's function-pointer identity cast is fn-ptr work after F3b-i (#782; plan #712) |
| jumps | 4 (`goto`) | issue #72 | SQLite, Redis, curl, musl | |
| provenance | — | issue #361 | Redis (63), musl, CPython, SQLite, Expat | |
| d72-unions | — | issues #435 (member addresses), #455 (member-aware access tracking) | SQLite (159 `slice.union-addr`, 11 `slice.union-unseq`), Redis, curl, musl, Lua | D4 |
| d72-sequencing | — | issue #319 (`slice.builtin-rmw`), issue #786 (`slice.call-order`) | Lua, Redis, SQLite (13, all `slice.call-order`), zlib, curl, musl | the survey met `slice.call-order` (#786, C17 6.5.2.2p10), which #319 does not cover |
| functions | 4 | semantics merged for a call without a prototype, checked against the definition (`docs/C-SEMANTICS.md`), and for a return from a function declared `_Noreturn` (#176); the intake admits `_Noreturn` functions (docs/design/SLICES.md, *`_Noreturn` functions*) and functions without a prototype the unit defines, of any linkage, called directly or from another unit through a prototype (PR B, `gcdkr.c`, then `powkr.c`; docs/design/SLICES.md, *Functions without a prototype*); declarations without a prototype (#1153) and the rest of the intake work for calls without a prototype remain | Autoconf (4.3), Redis (44 units), musl and CPython; in the survey also Lua (the `__noreturn__` `_longjmp`, 3.3), zlib's test programs and SQLite's `speedtest1.c` and testfixture (`exit`, `abort`, `Tcl_ExitThread`, 3.1, 3.2), for `_Noreturn` alone, which the admission of `_Noreturn` functions has cleared | RC-7 for unprototyped calls, and the intake work for a K&R definition after a prototype (`int f(int); int f(x) int x; { return x; }`); the admission of `_Noreturn` (C17 6.7.4p8) is separate from the exclusion of the nonlocal transfer itself (7.13.2.1) |
| gnu-ext | 4 | statement-expression semantics merged (#174; the survey does not say what share of the 104 that construct is) | SQLite's shell (104 diagnostics) and `speedtest1.c` (2: glibc's `assert` expansion), Redis (9), curl (2) | no PR here yet |
| attributes | 4 | linkage-attribute semantics merged (#171); intake and checked linking remain | musl (166: `weak`, `alias`), Redis (1) | D3 for musl |
| pragma | 4 | the no-op step of a retained function-body pragma merged (#176, `Step.pragmaS`); no `FENV_ACCESS` semantics | Redis (7: `#pragma` in a function body; 7: floating operations under `FENV_ACCESS ON`), musl | `FENV_ACCESS` is not implemented: those refusals stay (4.1) |
| pic (visibility) | 6 | issue #245 (parts a and b merged) | Lua (`internal`), Redis's bundled Lua (15, 4.1, #787), musl (`hidden` library names) | RC-12, D3 |
| driver | — | issue #54; RC-1 is PR #795 | `driver.bool-init` in 8 projects, `driver.folded-rem` in Redis and musl, `driver.overflow-check` in CPython (4.2) | RC-1, RC-2 |
| atomics | 9; 10 | semantics merged (#165), concurrency design merged (#149) | SQLite (relaxed load and store), Redis, CPython, the bootstrap | RC-15 is the first, sequential subset |
| asm | 9 | issue #23 | musl (system calls) | |
| tls, vla, complex | 9 (TLS: 9 for lowering, 10 for admission) | semantics merged for TLS (#156), VLAs and `alloca` (#157) and complex (#167), lowering and admission remaining; vla issue #26 | musl (complex 46, vla 10), Redis (vla 4), CPython, Expat's configure (4.3) | |
| unsupported | — (the tracker's category: `long double`, `__int128`, `_BitInt`, other targets) | the source model's wide-integer conversions, `unsigned __int128` to `double` among them (#176), merged; the intake refuses the types | musl (270, `long double`), SQLite (13, `__int128`), Redis (5, `long double`) | PLAN.md excludes musl's `long double` code only; SQLite's `__int128` is a current intake restriction, avoided by building with `-DSQLITE_DISABLE_INTRINSIC` (recorded as the configuration); Redis's `llroundl` needs a PLAN.md exclusion or a patch (4.4) |
| frontend | — | lean-c-frontend | CPython (351: 336 the pyatomic `#error`, 15 others, 3.7), musl (11: x87 asm constraints, an incomplete tentative definition) | the pyatomic units go with atomics; the 15 others and musl's 11 need routing (`conv.incompatible-pointer` is a constraint violation, refusing it is allowed) |
| hardening-debug | 11 | stack-clash S1a merged (#792, `StackProbed`) and S1b1 (#834, the register classifier and how `%rsp` moves); `-g` line tables (D1b3a; variable locations D2) | `-g` (4.1) | |
| codegen-settings | — | none | CPython (`-fno-omit-frame-pointer`) | |

### 5.2 By milestone

* **Milestone 4** (language slices): fn-ptr F3a (#752) and F3b; aggregates A to C,
  then bit-fields and member forms; enums; varargs definitions;
  volatile; unprototyped calls; `goto` (void-ptr was retired by #808). These are
  most of every project's list.
* **Milestone 5** (driver for real builds): configuring under
  `CC=lean-cc` (4.3, RC-6), narrowing `BoolInit` (RC-1) and the other two pre-passes (RC-2), and the
  named projects: Expat (Autoconf),
  zlib (CMake) and inih (Meson). Expat's configure needs the VLA slice
  (4.3); curl's and CPython's configure are additional coverage, not the
  named Autoconf project.
* **Milestone 6** (visibility, 5.1's `pic (visibility)` row): the
  visibility forms (RC-12), which Lua's `internal` needs.
* **Milestone 9**: atomics, first under the sequential semantics
  (SQLite's single-threaded build needs only relaxed `__atomic_load_n`
  and `__atomic_store_n`; its testfixture's threadsafe build also a
  fence, 3.2),
  then the rest for Redis, CPython and `lean.h`; inline assembly for
  musl, whose own thread pointer (`__init_tp`, `__get_tp`) is inline
  assembly, not a `_Thread_local` object; TLS for CPython; VLAs and
  complex for musl and CPython, and VLAs for Expat's
  configure (whose C99 test also needs varargs definitions with automatic
  `va_list` objects and flexible array members, the floating pointers
  being in since #869, 4.3; a partial list, as there).
  TLS needs milestone 10 as well: a `_Thread_local` object is admitted
  only by the concurrent entry, even in a one-thread run
  (`docs/design/CONCURRENCY.md`, 6.1).
* **Milestone 10** and after. Three things are separate. (1) The builds
  and the test suites as empirical checks, for configurations whose
  units pass the sequential intake (no `_Thread_local` object, 4.4):
  these wait for neither milestone 10 nor #371. CPython has none (3.7):
  its build waits for the concurrent entry, and there for the stream
  gate's removal (with `%s` formatted output), GNU `pthread_getattr_np`,
  `pthread_getname_np` and `pthread_setname_np`
  and #371. Through the sequential
  entry, now and after milestone 10, the `pthread_*` calls are foreign
  calls, and no theorem covers an execution once a thread the units can
  observe has started. (2) Coverage of the threads by the
  concurrent entry, whose intake refuses direct `pthread_*` calls: #371
  removes that gate for Redis, curl's threaded resolver and CPython if
  the names they reference are all POSIX ones (the survey's import
  counts do not establish that; a GNU `_np` name stays refused), and
  whole-project coverage also needs every unit to pass the
  concurrent profile's other refusals (its stream-operation gate, for
  one, `docs/design/CONCURRENCY.md`). (3) The concurrent image guarantee,
  which PLAN.md gives its own follow-up after milestone 10. Each
  project's record says which of these its run has.
* **Milestone 11**: `-g` (4.1; line tables since D1b3a), and the hardening options. Of the
  surveyed builds only the bootstrap passes one by default
  (`-fstack-clash-protection`, accepted today under decision 62:b's
  dated exception).

### 5.3 Decisions

*Decided 2026-12-20 (ledger 165, Kim: "a"):* each recommendation below
is accepted: D1 (a), D2 (a), D3 as a design document of its own, and D4
routed separately (member addresses to #435 first, then the access guard
to #455). The plan was written on these, so nothing else in it changes.
The musl design document (D3) and the frontend request (D2) are the
follow-ons: D3 is `docs/design/MUSL.md`, and D2 is lean-c-frontend#473.

* **D1. `-g` before milestone 11** (decided: a). (a) The builds turn `-g`
  off with each build system's control (4.1), recorded as an exclusion
  (recommended: it is what the driver's rule allows today, and it needs
  no change); (b) accept `-g` and emit no debug information, which the
  driver's rule forbids (an accepted setting is carried out).
* **D2. `-Werror=NAME`** (decided: a). (a) A lean-c-frontend request to
  make named warnings errors (recommended); (b) the builds drop the
  options (Redis `WARN=`), recorded as an exclusion, until it lands.
* **D3. The musl profile** (decided: a design document of its own). How a C library is built by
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
* **D4. Union members** (decided: routed separately; decision 72's `slice.union-addr` and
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
aggregates A to C, floats) are not repeated here. For each PR the plan
fixes the goal, the guarantee, the trust status, the dependencies and
the required test cases; where a case depends on a guard's or gate's
exact scope, the plan cites where that scope is written, and the PR
works from the citation.

**Toward the first M12 project compiling (SQLite).** inih comes first,
from owned work (3.0). The first project milestone 12 names that
can compile is SQLite. RC-15 and RC-1 are the routes for the refusals
observed at its first two stages (RC-1's effect on them is that PR's
result; RC-2 concerns Redis, musl and CPython); RC-7 to RC-11, RC-13
and RC-14, with the owned fn-ptr, aggregates and floats work, are the
first tranche of its intake list; the rest is under *After these*.

**Trust.** A PR that changes `VerifiedCCSpec` is TRUSTED: the intake
grows in place (`docs/design/SLICES.md`), so widening it or changing
the semantics changes what the theorem statements of
`VerifiedCCSpec/Correctness.lean` say, by their own premises
(`docs/TRUST.md`); either is trusted review. That is
RC-7 to RC-11 and RC-13 to RC-15, each part of a split PR included.
RC-1, RC-2 and RC-12 change the driver, which PLAN.md lists in the
trusted base: RC-1 and RC-2 relax guards that stand in for the
frontend's elaboration (`docs/TRUST.md`, `docs/C-SEMANTICS.md`,
*Restrictions of the supported domain*), and RC-12 widens what the
driver admits and emits. Their obligation is that each unit they newly
admit elaborates to an AST, and is compiled, with its source's
meaning; their review is a trusted-base review under PLAN.md, and a PR
among them that reaches `VerifiedCCSpec` is TRUSTED too. RC-3 to RC-6
(the tracker and the tests) and RC-16 (a report) are none of these.

**Decision 72.** `docs/C-SEMANTICS.md` lists, as *Less defined than
C17* rows and *Known imprecisions*, cases the model gets wrong that a
current refusal keeps out, each naming that refusal; the table is a
selected index and the prose entries in place are the authoritative
list (the flexible-array compatibility entry, for one, names the varargs
refusals). A PR that lifts or narrows a refusal finds every row and
every in-place entry that names it and, for each, corrects
the model or keeps a targeted refusal, with a test of the defined case
it admits and of the case it still refuses. Rows this survey's PRs are
known to meet are listed with them; the PR's own search is the
authority.

| PR | Goal | Depends on | Review |
|---|---|---|---|
| RC-1 | Driver: `BoolInit`'s integer-object scanner admits the identifiers real code writes there that cannot bring a pointer in (enumeration constants, integer typedef names, tags, `offsetof` members), keeping `_Bool`, the `typeof` spellings, typedef names of `_Bool` and every pointer-forming token refused (`Driver/BoolInit.lean`; PR #795) | none | less than a day |
| RC-2 | Driver: the same for `FoldedRem` (kim-em/lean-c-frontend#66) and `Overflow` (kim-em/lean-c-frontend#71), one PR each if they differ in size | none | a day each |
| RC-3 | Tracker: a `tests/MANIFEST` record for Tcl 8.6.16, the collector's support for a row reading a second record, and SQLite's testfixture units as a row | none | a day |
| RC-4 | Tracker: Redis 7.2.17 and curl 8.24.0 records and rows | none | a day |
| RC-5 | Tracker: musl 1.2.5 and CPython 3.15.3 records and rows | RC-4's pattern | a day |
| RC-6 | Build systems: the toy Autoconf project gains `AC_C_CONST`, `AC_CHECK_FUNCS` and `AC_CHECK_DECLS`; then curl's and CPython's `configure` under `CC=lean-cc` as nightly checks | none for the toy probes; RC-4's and RC-5's records for the nightly checks; for their finished verdicts, RC-7 (curl's pthread probes) and, for CPython's float word order, support for `AX_C_FLOAT_WORDS_BIGENDIAN`'s indexed static `double[]` (beyond floats S3) or a recorded `ax_cv_c_float_words_bigendian` setting | a day |
| RC-7 | Intake: calls with no arguments through a declaration without a prototype (`char f (); … f ()`; C17 6.5.2.2p6, 6.7.6.3p14), as Autoconf 2.71 writes them | none | a day; may split |
| RC-8 | Bounds: what #776 (merged, 846ab347b: `Bounds.maxParams` 22, the incoming stack loads, GCC-compiled code calling definitions of up to 22 parameters, and the 23-parameter refusal) leaves: checked calls out to GCC definitions of 7 to 22 INTEGER-class parameters, which the link model's arity gate (`LinkError.arity`, decision 50's C3) still refuses, the counterpart of #743's calls out | decision 50's C3 and #552 | a day; may split into intake and ABI |
| RC-9 | Aggregates D: non-volatile bit-field members of the types C17 6.7.2.1p5 requires, and their expressions, through the intake (`BitField.lean` exists) | #709's PR A | a day |
| RC-10 | Aggregates E: flexible array members (C17 6.7.2.1p18) in one PR; `const` members in another | #709's PR A; for `const`, its semantics (C17 6.7.3p6) | a day each |
| RC-11 | Enums: objects of enumerated types and their conversions, then their passing (two PRs), with the frontend's recorded compatible type (C17 6.7.2.2p4) | none | a day each |
| RC-12 | Visibility: `visibility("internal")`, after checking what the x86-64 psABI and GCC make of it | none | less than a day |
| RC-13 | Varargs: automatic `va_list` objects and definitions with `va_start`, integer and pointer `va_arg`, `va_end` and `va_copy`; then `va_list` parameters; floating `va_arg` after floats S3 | floats S3 for the last part | a day each |
| RC-14 | Volatile through the intake (semantics: `docs/C-SEMANTICS.md`, *Volatile accesses* and its access-kind subsections, read-modify-write included), by access kind | none | a day each |
| RC-15 | Atomics A1 (milestone 9): relaxed `__atomic_load_n` and `__atomic_store_n` of naturally aligned integers and pointers under the sequential semantics, with feature detection that advertises only what is admitted | a lean-c-frontend profile option and repin | a day here, after the frontend |
| RC-16 | Compile time: profile where `sqlite3.c`'s 6.5 minutes go, with `lean-cc --time-report=FILE` (one `frontend+slice` bucket, `Driver/Main.lean`) and a sampling profiler for the breakdown inside it, under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`, on the patched scratch copy until the unit compiles; a report, no optimisation | none | less than a day |

Required test cases:

* **RC-1.** Through the driver and the intake, and through a checked
  link with the value compared with GCC's where it compiles: integer
  typedef casts, enumerators and `offsetof` members, admitted; a
  builtin name, an object's name (`(unsigned long)&a`) and a pointer
  formed from a literal, refused by the driver (`driver.bool-init`),
  before the intake; a direct and a nested conversion to `_Bool` in an
  ordinary integer
  initialiser, written and through a typedef name and a chained one,
  still refused (C17 6.5.6p8); the typed-only reference of
  `docs/TRUST.md` (`_Bool b = s;`), still refused, as a control.
* **RC-2.** A defined folded `%`, its value compared with GCC's, and an
  unevaluated one, admitted; `INT_MIN % -1` (C17 6.5.5p6) still
  refused; a constant overflow in a system header (6.6p4) still
  refused; the existing fixtures of the removed passes (`tests/run.sh`)
  updated to their intended verdicts.
* **RC-3 to RC-5.** Each row's records added to the hosted tracker's
  fetch step (`.github/workflows/tracker.yml`). A row compiles each
  source with the tracker's flags and the row's `defs` and `incs`
  (`scripts/tracker/programs.toml`); the collector records option
  refusals too (as it did Quake's `-fcommon` before Q7 PR 5), so RC-3 to RC-5 leave the
  survey flags `lean-cc` refuses (4.1) out of their `lean-cc`
  invocations; a project
  whose units need different flags is several rows. RC-3's tests: the
  SQLite rows collected alone after fetching both records into a clean
  cache, and a Tcl input modified after the fetch, rejected before
  generation or compilation; its generation step makes the headers the
  testfixture units include, with a `tclsh`. curl's row names its
  configuration header patch (3.4); musl's leaves out the options
  `lean-cc` refuses and records what it keeps (3.6). The scratch
  patches (SQLite's atomics, musl's `hidden`) are not rows.
* **RC-6.** One configure per probe, each asserting its own outcome.
  A probe whose configure finishes asserts its cached result and its
  definition in the generated header (`AC_C_CONST`'s empty `#define
  const` for a cached `no`, and no such definition for `yes`; for a
  function probe the `HAVE_*` macro's presence or absence). A probe answered `no` also asserts the rejected
  invocation: its diagnostic id where `lean-cc` refused it, or the
  unresolved symbol and the failed link where it reached the linker
  (an absent function's probe, which has no id). The present-function
  control asserts a successful link, a cached `yes` and the `HAVE_*`
  definition: from RC-6 on under Autoconf 2.72's `char f (void);` (or,
  if `lean-cc` refuses that probe, its refusal id, recorded as a gap),
  and under 2.71's `char f ();` after RC-7 (before it, the refusal id).
  `AC_CHECK_DECLS` has a staged verdict: until F3a lands its configure
  stops, and the test asserts the fatal outcome, the deciding
  diagnostic and that no header was generated; once F3a admits the
  discarded function designator (C17 6.3.2.1p4), it asserts that
  configure finishes and that the header defines the macro as 1 for a
  declared name and 0 for an undeclared one. `AC_CHECK_FUNCS` is
  tested with a present and an absent function, under each supported
  Autoconf's probe form. The toy project's existing positive harness
  is unchanged.
  The nightly checks assert their known stop until F3a lands, and then
  the next known stop until each one's own prerequisite lands: curl's
  default threaded configuration stops at `Threaded resolver enabled
  but no thread library found` while both pthread probes (a call
  through `char pthread_create ();`) fail, until RC-7; CPython's, with
  IPv6 off (`--disable-ipv6`, recorded: with IPv6 on, as the surveyed
  gcc build has it, the `getaddrinfo` probe is fatal earlier, on its
  uninitialised `struct addrinfo` and `getnameinfo`'s seven parameters,
  aggregates and the link model's arity gate, decision 50's C3), stops
  at `Unknown float word ordering` (`AX_C_FLOAT_WORDS_BIGENDIAN`, a
  static `double[]` indexed, which floats S3 still excludes) until that
  probe compiles and answers, or a recorded
  `ax_cv_c_float_words_bigendian` setting answers it. Only then do
  they assert the finished configure, its header and the deciding
  probes, the atomics among them (3.4, section 7).
* **RC-7.** The typed layer, the lowering and the image check's
  prototypes change with the intake (`Typed.funTypeOk`,
  `ImageCheck.protosOf`); how the call meets the link's arity gates and
  metadata comparison is the PR's design (decision 50's C3,
  `docs/TRUST.md`), keeping the checked-prototype completion PLAN.md
  requires for the Lean runtime. Autoconf's probe stays link-only (a
  call through `char f ()` to an incompatible definition is undefined,
  C17 6.2.7p2, 6.5.2.2p6 and p9); the running interop test uses a
  compatible `char f (void)` definition.
* **RC-8.** Checked calls out to GCC definitions of 6, 7 and 22
  INTEGER parameters, callers included (`Bounds.checkNode`); the
  existing seven-INTEGER contract fixture (`tests/link-image.sh`,
  refused with `LinkError.arity`) keeps its inputs and takes the new
  verdict once C3 lifts the arity gate. #776's calls-in fixture
  (`tests/intake/accept-env/stack-params.c`) and its 23-parameter
  refusal are not repeated.
* **RC-9.** Fixtures that tell `_Bool`, signed and unsigned fields
  apart and include an unnamed zero-width field; a volatile field and
  an enumerated one still refused. Known rows: overlapping union
  members with bit-fields under unsequenced access.
* **RC-10.** Flexible members: the direct decay admitted and defined;
  the indirect decays the model can get wrong (`docs/C-SEMANTICS.md`)
  either defined or refused by a targeted check. `const` members: an
  initialised read, and a store through a cast, undefined in the
  semantics or refused. #537's GNU initialiser is a separate item.
* **RC-11.** The first part evaluates `((enum E)0 - 1) > 0` for an
  enumeration with a negative enumerator and one without (C17 6.3.1.1p2,
  6.3.1.8); the passing part adds GCC interop in both directions with
  both.
* **RC-12.** The emitted symbol's visibility compared with GCC's; a
  conflicting redeclaration against the driver's existing guard
  (`Driver/VisAttr.lean`).
* **RC-13.** A GCC interop fixture whose integer and pointer arguments
  cross from registers to the stack, and a `va_copy` advanced
  independently (C17 7.16.1.1 to 7.16.1.3); for the parameter part, a
  partly consumed list forwarded to a `v` function; for the floating
  part, `double` arguments from both the register-save area and the
  overflow area. Known rows: an ended list (`va_end`).
* **RC-14.** The observed accesses' exact sequence (C17 5.1.2.3p6,
  6.7.3p7). Known rows: an omitted volatile member's zeroing, volatile
  bit-fields, a union member overlapping a volatile one.
* **RC-15.** On both preprocessing paths (the frontend's, and the host
  `gcc -E` that `lean-cc -E` runs), the feature queries
  (`__has_extension(c_atomic)`, `__has_builtin`, `__STDC_NO_ATOMICS__`,
  C17 6.10.8.3) answer as the partial profile documents; the relaxed
  load and store compile; a non-relaxed order and an unsupported width
  are refused at their own checks.

After these, `sqlite3.c`, `shell.c` and `speedtest1.c` are expected to
stop at what this list leaves: the part of the 3,907 aggregate
diagnostics (aggregates or members outside the slice; 3.2) that no PR
here addresses, d72-unions (D4), provenance and the alignment
conversions (#361), jumps (#72) (the identity pointer casts were
admitted by #808, which retired void-ptr), `slice.call-order` (#786), the abi-domain cases
the PRs above leave, the gnu-ext of `shell.c` (104) and `speedtest1.c`
(2), and
`__int128` unless
built with `-DSQLITE_DISABLE_INTRINSIC`. Then come the backend, the
links and the image checks, the shell's tests, `speedtest1`'s run with
its named query script, and the testfixture's Tcl suite, with its
exclusions recorded. The protocol compile-time measurement is
independent of these: it can be taken once unpatched `sqlite3.c`
compiles to an object under the benchmark's defines (3.2), and nothing
in milestone 12 waits for it.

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
* The musl profile's content (D3: its own design document) and the
  union members' semantics (D4: #435, then #455).
* Performance targets: milestone 8's. The protocol compile-time
  measurement starts when unpatched `sqlite3.c` compiles to an object
  with `lean-cc -c` under the benchmark's defines; RC-16 is a profile, not that measurement.
