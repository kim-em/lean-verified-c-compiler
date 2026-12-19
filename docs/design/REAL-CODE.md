# Real code at scale (milestone 12): plan

Status: **plan; milestone 12 has not started.** This document says which
real projects milestone 12 builds, what each needs from `lean-cc`, how
close each is, how its gaps map onto the software tracker's unblockers
(`scripts/tracker/unblockers.toml`, `docs/TRACKER.md`) and onto
milestones 4, 5, 9 and 10, and which pull requests come first. It
changes no code and no rule. PLAN.md (*Milestones*, item 12; *Testing*,
items 3, 4 and 9) stays the authority; where this document and PLAN.md
differ, PLAN.md wins and this document is wrong.

## 1. What milestone 12 asks

PLAN.md's milestone 12 names musl, Redis or curl, CPython, SQLite's Tcl
suite and the generated-C bootstrap test: building musl through
`lean-cc` and running libc-test, and running the other projects' test
suites through `lean-cc`. *Testing* item 3 (real programs) gives the
full list and the rule: each must build with `CC=lean-cc` and pass its
own tests, recording which objects `lean-cc` produced, which tests ran
and which exclusions apply. Besides milestone 12's names, item 3 lists
Lua 5.4 with its official test suite, zlib with `make test`, an
Autoconf, a CMake and a Meson project (milestone 5 pins expat, zlib and
inih for these, `docs/TESTING.md`, *Build systems*), and the frontend
plan's larger applications. Item 3 also fixes musl's exclusions: its
`long double` code, its assembly sources and its nonlocal control
transfer. Item 4 is the bootstrap: the emitted C of `lean-cc` and of the
Lean libraries it uses, compiled by `lean-cc`, and a Lean stage built
the same way. Item 9 sets the compile-time target on `sqlite3.c`, at
most 3x `gcc -O1`. Item 7 (zero fallbacks) holds throughout: a project
outside the intake fails, and nothing falls back to another compiler.

So the milestone is done when each project below builds with
`CC=lean-cc`, every C object in it is `lean-cc`'s (but the recorded
exclusions), its tests pass, and the records PLAN.md asks for exist.

## 2. How the gaps were measured

The numbers here are a snapshot, taken on 2026-12-19 with `lean-cc`
built at main `33330ef68` (#706), on the shared development host (not
the pinned benchmark machine). For each project:

1. it was configured and built with the host gcc (11.5) through a
   wrapper that logged every compiler invocation (working directory and
   arguments);
2. each logged compile of one C source (`-c`, or one source of a
   compile-and-link line, which became its own `-c`) was replayed with
   `lean-cc -c` and the same arguments. When `lean-cc` refused an option,
   the refusal was recorded, the option removed (for `-g`, every `-g`
   option), and the compile run again;
3. each diagnostic was classified with the tracker's own rules
   (`generate.classify_all` over `unblockers.toml`), as the tracker
   page classifies its rows.

Configure was also run with `CC=lean-cc` for curl, CPython and musl,
and the Redis build with `CC=lean-cc` (section 4.3).

What this measures, and what it does not:

* A unit stops at its first refusing stage: the driver's pre-passes,
  then lean-c-frontend, then the intake (`Slice`, `Bounds`, `Names`).
  What a later stage would refuse is not seen. Where a first stage hid
  the rest, the source was patched in a scratch copy to look past it,
  and the patch is named where its numbers are used. No unit of these
  projects reached lowering, the link or the linked-image check, so
  none of those stages is measured.
* "Units" counts distinct (directory, source) compiles. A unit that
  `lean-cc` compiles may be one whose code the configuration removes
  (curl's other TLS back ends, for one), so a compiled count overstates
  progress.
* An unblocker's count is the number of units with at least one of its
  diagnostics at the first refusing stage. A unit whose only unblocker
  is X is one that X alone stops *at that stage*, not one that compiles
  once X lands (the tracker's *only blocker* has the same caveat,
  `docs/TRACKER.md`, *Unblockers*).
* The survey's scripts and the fetched sources are not in this
  repository. The tracker rows of section 6 (RC-3 to RC-5) make the
  same measurement repeatable from `programs.toml`, with each project a
  `tests/MANIFEST` record. Until then, these numbers are only this
  snapshot.

Versions: inih r58, zlib 1.3.1, SQLite 3.55.0 (and its testfixture
against Tcl 8.6.16), Lua 5.4.9 (the pinned records); Redis 7.2.17 (the
last 7.2 release, BSD-3-Clause, PLAN.md *Licence manifest*), curl 8.24.0,
musl 1.2.5, CPython 3.15.3; Lean `v4.38.0-rc1` (`lean-toolchain`) for
the bootstrap, whose emitted C was the 107 `.c` files under
`.lake/build/ir` of this checkout, compiled with Lake's `leanc`-style
flags (`docs/DRIVER.md`, *Lean's Lake*).

## 3. The projects, closest first

| # | Project | Units `lean-cc` compiles | Most common unblockers (units) | Beyond the unblockers |
|---|---|---|---|---|
| 0 | inih r58 (`ini.c`) | 0/1 | fn-ptr (23 diagnostics), aggregates (1) | none |
| 1 | zlib 1.3.1, library and `make test`'s `example.c`, `minigzip.c` | 3/17 | aggregates 10, fn-ptr 8, void-ptr 7, bounds 6, enums-abi 5 | none |
| 2 | SQLite 3.55.0: `sqlite3.c`, `shell.c`, `speedtest1.c` | 0/3 | see 3.2 | the `driver` pre-pass, atomics, compile time |
| 2a | SQLite's testfixture (90 units with `sqlite3.c`) | 12/90 | fn-ptr 77, bounds 46, aggregates 37, floats 35, provenance 20 | `-g` (every unit), Tcl |
| 3 | Lua 5.4.9 (33 units) | 0/33 | pic 18, fn-ptr 12, floats 11, aggregates 9, d72-sequencing 5 | `setjmp`/`longjmp` |
| 4 | curl 8.24.0, libcurl and the tool | 78/238 | enums-abi 139, aggregates 136, fn-ptr 104, abi-domain 63, bounds 36 | configure (4.3) |
| 5 | Redis 7.2.17 with its bundled dependencies | 9/147 | aggregates 89, fn-ptr 80, provenance 63, enums-abi 52, functions 44, floats 42 | `-g`, `-Werror=…`, atomics, threads |
| 6 | musl 1.2.5 | 79/1321 (260 past `hidden`) | pic 1068; past `hidden`: aggregates 555, bounds 491, asm 478, volatile 377 | a libc profile (3.6) |
| 7 | CPython 3.15.3 | 5/398 | frontend 351 (a `#error`, 3.7) | atomics, configure, `-g` |
| 8 | the generated-C bootstrap | 0/107 | atomics 107 | milestone 14's prerequisites |

The order is by how much stands between the project and a build, using
what the first stages show and what is known to be behind them; a
project with fewer, smaller, already-owned gaps is closer. Each row in
more detail:

### 3.0 inih

`ini.c` needs function-pointer parameters, indirect calls and the
function-pointer casts (`(ini_reader)fgets`, and the same-type
`.cast` of `ini_reader_string`), which are fn-ptr F3a (#752) and F3b,
and one uninitialised automatic structure, aggregates PR A (#718).
PLAN.md (milestone 5) already lists exactly these, and the Meson build
test switches to success when they land, pinned to `-no-pie` until the
PIC slice. **inih is the first real project expected to compile**, and
nothing in this plan is needed for it beyond the work already owned.

### 3.1 zlib

The library and the two test programs: aggregates (the `z_stream` and
`gz_state` structures: assignment, uninitialised locals,
multidimensional arrays: #709's PRs A to C), fn-ptr (the `zalloc` and
`zfree` members: F3b), void-ptr (identity pointer casts, 62), bounds
(a definition and calls of eight parameters; conversions from
`struct internal_state *` to the stricter-aligned `struct inflate_state
*`), enums-abi (assignments and promotions of enumerated values),
and one variadic definition (`gzprintf`, varargs-defs). `make test` runs
`example` and `minigzip` on a fixed input; zlib needs no libc beyond
stdio, `malloc` and file I/O.

### 3.2 SQLite

SQLite is the milestone's centre: the amalgamation is a benchmark
(`sqlite-speedtest1`), the compile-time target's input, the
reproducibility test's input (*Testing* item 8) and, with its Tcl
suite, a milestone 12 project. `sqlite3.c` is one unit, and its first
stages hide its intake:

1. **Atomics.** With `-DSQLITE_THREADSAFE=0` it still uses
   `__atomic_load_n` and `__atomic_store_n` (relaxed) for `AtomicLoad`
   and `AtomicStore`, selected by `GCC_VERSION>=4007000 ||
   __has_extension(c_atomic)`. lean-c-frontend's elaboration profile
   refuses both (`profile.atomics`, 38 diagnostics). The documented
   `-DSQLITE_DISABLE_INTRINSIC` sets `GCC_VERSION` to 0 but does not
   help: the frontend's preprocessor defines `__has_extension` and
   answers 1 for `c_atomic`, although its profile refuses atomics
   (checked with a two-line probe). The host preprocessor that `lean-cc
   -E` runs (gcc 11) has no `__has_extension`, so `lean-cc -E` and
   `lean-cc -c` see different code here.
2. **The `driver` pre-pass.** With the atomic test patched out (scratch
   copy), the driver's check of static integer initialisers
   (`driver.bool-init`, `Driver/BoolInit.lean`) refuses two
   initialisers that cast to a typedef name:
   `24405875*(sqlite3_int64)8640000` and `MASKBIT64(…)`, which expands
   to `((u64)1)<<(n)`.
3. **The intake.** With both patched, the unit reaches the intake in
   about 6.5 minutes on the loaded shared host (gcc `-O1` compiles it in
   10 s there; neither is a protocol measurement) and gets 10,539
   diagnostics: aggregates 6,327 (structures with a member outside the
   slice, 3,907, a message that covers incomplete, packed, flexible,
   over-aligned, `const` and `volatile` members among others; array
   decays, 689; uninitialised structures, 324; bit-field expressions,
   556),
   fn-ptr 2,334 (members, parameters, null function pointers, indirect
   calls), floats 623, bounds 412 (definitions and calls of 7 to 11
   parameters; structure-pointer conversions to a stricter alignment),
   volatile 273, d72-unions 170 (addresses of union members), varargs-defs
   164 (SQLite's own `printf`), void-ptr 89 (identity pointer casts),
   jumps 78 (backward `goto` over uninitialised objects), provenance 67,
   unsupported 13, d72-sequencing 13, abi-domain 11.

`shell.c` (1,691 diagnostics) and `speedtest1.c` (131) need the same
kinds, and `shell.c` also gnu-ext (104). The testfixture adds 87 test
units, all compiled with `-g`, which SQLite's `configure` puts in its
default `CFLAGS`, and a link against the host
`libtcl8.6` (foreign code, whose calls the external-call rules cover).
Its 12 compiling units are small test helpers.

The compile time is a gap of its own: reaching the intake's refusal
(preprocessing, elaboration and the intake, no backend) took about 37x
gcc's whole compile here, against the 3x target. Milestone 8 owns the
target; this plan only records that the first real measurement can be
taken once `sqlite3.c` reaches the backend.

### 3.3 Lua

18 of the 33 units stop at the driver's visibility check
(`driver.visibility`, under `pic`): `luaconf.h` defines `LUAI_FUNC` as
`__attribute__((visibility("internal"))) extern` for GCC on ELF, and the
driver admits only `default` and `hidden`. The others need fn-ptr (the
`lua_CFunction` tables), floats (`lua_Number`), aggregates, d72-sequencing
(calls against the accesses around them) and three `driver.bool-init`
casts (`~(Instruction)0`, `opmode(…)`'s `lu_byte`, `~(utfint)0`). Lua
raises errors with `_setjmp`/`_longjmp` (`LUAI_THROW` on POSIX), which
PLAN.md compiles as external calls outside the theorem (*Language
scope*, *Not supported*), so its test suite runs through calls the
theorem does not cover; that is an exclusion to record, not a gap.

### 3.4 curl

Built without TLS, compression, IDN, PSL, HTTP/2 and LDAP, and with
`HAVE_ATOMIC` and `HAVE_STDATOMIC_H` taken out of gcc's configuration
header, as a configure under `lean-cc` would find (`_Atomic` is refused)
and as curl supports. curl's own code is enum-heavy (`CURLcode`,
`CURLoption`): enums-abi 139 units and 16,123 diagnostics. Then
aggregates 136, fn-ptr 104 (callbacks), abi-domain 63, bounds 36,
varargs-defs 16 (its `printf` family). Its default threaded resolver
uses pthreads (13 `pthread_*` imports), which compile as foreign calls;
the theorem for the threads is milestone 10's. curl's test suite
(`tests/runtests.pl`) needs perl and its own test servers.

### 3.5 Redis 7.2

Built with `MALLOC=libc` (no jemalloc) and without TLS. 108 of the 147
units are compiled with `-g`, and 98 with `-Werror=deprecated-declarations`;
`lean-cc` refuses both (`-g` until milestone 11; `-Werror=NAME` with C
input until lean-c-frontend can make a warning an error). Past them:
aggregates 89, fn-ptr 80, provenance 63, enums-abi 52, functions 44,
floats 42, bounds 26, and atomics in 11 units: `atomicvar.h` selects C11
atomics, the `__atomic` builtins or the `__sync` builtins, and otherwise
stops with `#error`, so Redis has no build without atomics. Redis is multithreaded (its
background I/O and job threads) and its test suite is Tcl
(`runtest`), which the Tcl build of the SQLite row can serve.

### 3.6 musl

Configured with `CC=lean-cc`, musl's `configure` drops the options
`lean-cc` refuses (`-ffreestanding`, `-nostdinc`, `-frounding-math` and
eight `-Werror=…`), which a gcc configuration passes to every unit.
1,068 units then stop at the driver's visibility checks: musl declares
its internal functions `hidden` (`src/include/features.h`), and many of
them are names of the C library, whose hidden visibility the driver
refuses (`driver.hidden-library`). With `hidden` defined away (scratch
copy), 260 of 1,321 units compile, and the rest need aggregates 555,
bounds 491, inline assembly 478 (system calls), volatile 377, abi-domain
273, unsupported 270 (`long double`, which PLAN.md excludes), floats 265,
functions 189, void-ptr 178 and attributes 166 (`weak`, `alias`).

musl needs a profile of its own, beyond the unblockers: a C library
defines the reserved names and the library functions that `lean-cc`'s
semantics and link checks treat as the environment's (`memcpy`, `malloc`,
the `__*_chk` builtins), and the test programs then link against it
rather than glibc. That profile is a design question for milestone 12
itself (section 5, item D3), not an intake slice.

### 3.7 CPython

Two gates before any intake. First, `configure` with `CC=lean-cc` fails
(section 4.3). Second, with gcc's configuration, 336 of 398 units stop
at `#error "no available pyatomic implementation for this
platform/compiler"`: CPython 3.15 requires C11 atomics or GCC's atomic
builtins and has no fallback. Atomics (milestone 9, with milestone 10
for its threads) therefore gate CPython entirely. Its build also passes
`-fno-strict-overflow` (refused by design: it implies `-fwrapv`),
`-g` and `-fno-omit-frame-pointer` (refused until the backend has them),
and a few units ask for `-msse3`, `-msse4.1`, `-msse4.2` or `-mavx2`
(beyond the baseline target); a `lean-cc` configure would drop or not
select each.

### 3.8 The generated-C bootstrap

Every one of the 107 emitted units stops at `lean.h`'s atomics (its
reference counts, `_Atomic` and `__atomic_fetch_sub`), as the tracker's
`lean-*` rows show. PLAN.md, *Testing* item 4, lists the rest
(milestone 14's prerequisites for `lean.h`, ordinary string literals and
floating-point pointers), so the bootstrap is last.

## 4. Gaps beyond the language

### 4.1 Driver options real builds pass

| Option | Who passes it | `lean-cc` today | Where it is fixed |
|---|---|---|---|
| `-g` | Redis, SQLite's testfixture, CPython; Meson's default build type | refused: no debug information (milestone 11) | milestone 11. Until then the builds pass `CFLAGS` without `-g`, recorded as an exclusion |
| `-Werror=NAME` | Redis, CPython, a gcc-configured musl | refused with C input (the frontend cannot make warnings errors) | a lean-c-frontend request (D2) |
| `-ffreestanding`, `-nostdinc` | a gcc-configured musl | refused with C input | the musl profile (D3) |
| `-frounding-math` | a gcc-configured musl | refused by design (floating semantics follow Annex F with the default MXCSR) | not planned: musl under `lean-cc` is built without it, and its rounding-mode tests are outside the theorem |
| `-fno-strict-overflow` | CPython | refused by design | not planned: CPython's configure drops it when refused |
| `-fno-omit-frame-pointer` | CPython 3.15 | refused until the backend keeps a frame pointer (`codegen-settings`) | the `codegen-settings` unblocker |
| `visibility("internal")` | Lua | refused (`driver.visibility`) | RC-12 |

### 4.2 The driver's pre-passes

`Driver/BoolInit.lean`, `Driver/FoldedRem.lean` and `Driver/Overflow.lean`
are stopgaps for three lean-c-frontend defects (issue #54). All three
frontend issues are closed (kim-em/lean-c-frontend#68 on 2026-12-16, #66
and #71 on 2026-12-17), and #68's fix (`ad84c0b`) is in the pinned
frontend `92db4912`. The pre-passes refuse real code in many projects:
`driver.bool-init` in CoreMark, Lua (3 units), Expat, the Linux row,
`sqlite3.c`, curl, musl (4) and Redis's bundled Lua; `driver.folded-rem`
in Redis (9 units) and musl (2). Each `driver.bool-init` site looked at
(CoreMark, Lua, Expat, `sqlite3.c`, curl and musl) is a cast to a
typedef name of an integer type (`(ee_u16)0xd4b0`, `(sqlite3_int64)`,
`(uint32_t)`), an enumeration constant (curl's `CURL_LOCK_DATA_COOKIE`,
musl's `INT`) or an `offsetof` member designator (musl's
`__strerror.h`): the identifiers an integer initialiser's allowlist
excludes. RC-1 and RC-2 check each stopgap against the pinned frontend,
and remove or narrow it.

### 4.3 Configuring under `CC=lean-cc`

Autoconf's own probes are C programs, and three of them fail under
`lean-cc` today, so a project configured with `CC=lean-cc` is
misconfigured or stops:

| Probe | The program's construct | Unblocker | Effect |
|---|---|---|---|
| `AC_C_CONST` | an uninitialised automatic structure | aggregates (PR A, #718) | `const` is defined away |
| `AC_CHECK_FUNCS` (Autoconf 2.71) | `char f ();` called as `f ()` | functions (unprototyped declarations) | every function is reported missing |
| the undeclared-builtins check of `AC_CHECK_DECLS` (Autoconf 2.70 on) | `(void) ac_decl;`, a function designator converted and discarded | fn-ptr (F3a, #752) | `configure` stops: "cannot make CC report undeclared builtins" (curl, CPython) |

The toy Autoconf project (`tests/build-systems/autoconf`) uses none of
these, which is why its configure passes. musl's hand-written
`configure` passes. Redis has no configure.

### 4.4 The C library surface

The projects call into glibc through foreign calls, whose contracts and
ABI classes the image check uses (Floats S2b1, per-class contracts).
From the gcc builds' undefined symbols: Redis imports 312 symbols (18
`pthread_*`, 13 from `<math.h>`), curl 120 (13 `pthread_*`), CPython
1,179 (33 `pthread_*`, 35 from `<math.h>`, `__sigsetjmp`). Math imports
pass and return `double`, so floats S3 gates them. The `pthread_*` and
signal imports compile as foreign calls; their concurrent behaviour is
milestone 10's (decision 44's concurrency entry). `setjmp` and signals
stay outside the theorem (PLAN.md, *Language scope*).

### 4.5 Test suites

| Project | Suite | Needs |
|---|---|---|
| zlib | `make test` (`example`, `minigzip`) | nothing else |
| SQLite | the Tcl suite, through `testfixture` | Tcl 8.6 (headers to compile, the library to link; the host's or a pinned record) |
| Lua | the official test suite (`lua-5.4.x-tests`) | a full interpreter build (`lua.c` with the standard libraries), a pinned record |
| curl | `tests/runtests.pl` | perl and curl's test servers (python) |
| Redis | `runtest` | Tcl (`tclsh` 8.5 or later) |
| musl | libc-test | a pinned libc-test record and a musl-linked test build |
| CPython | `regrtest` | the built interpreter |

## 5. The gap list, mapped

Every gap above is one of these. The third column is what exists
today: open PRs (STATUS.md, *Work in flight*), merged semantics-first
PRs, and the issues `unblockers.toml` names.

### 5.1 Tracker unblockers

| Unblocker | Milestone | So far | Needed by | Notes |
|---|---|---|---|---|
| fn-ptr | 4 | F3a #752, F3b next (#712) | inih, zlib, SQLite, Lua, curl, Redis, Autoconf | the largest by diagnostics in SQLite after aggregates |
| aggregates | 4 (structs) | PRs A #718, B and C (#709) | all | bit-field members and expressions, flexible array members and `const` members are beyond #709 (RC-9, RC-10) |
| floats | 4 (floats) | S2b2b, then S3 (no PRs yet) | SQLite, Lua, Redis, curl, musl, CPython | also gates the `<math.h>` imports |
| enums-abi | 4 | semantics merged (#205, #219, #220) | curl (139 units), Redis, zlib, CoreMark | RC-11 |
| bounds | — | issue #361 | SQLite (definitions with 7 to 11 parameters), zlib, curl, Redis, musl | RC-8 (incoming stack arguments) |
| varargs-defs | 4 (varargs) | none | SQLite, zlib, curl, Redis, Lua | RC-13 |
| volatile | 4 (volatile) | semantics merged (#162; `docs/C-SEMANTICS.md`, *Volatile accesses*) | SQLite, musl | RC-14 |
| void-ptr | 4 | none open (`void *` and #440's conversions merged) | SQLite (identity casts), zlib, Redis | |
| jumps | 4 (`goto`) | issue #72 | SQLite, Redis, curl | |
| provenance | — | issue #361 | Redis, Expat, SQLite | |
| d72-unions | — | issues #455, #435 | SQLite (170), Redis, curl, Lua | a semantics question (D4) |
| d72-sequencing | — | issue #319 | Lua, Redis, zlib | |
| functions | 4 | none | Autoconf (4.3), Redis (44 units), musl | RC-7 |
| gnu-ext | 4 | none | SQLite's shell (104) | |
| pic (visibility) | 6 | issue #245 (parts a and b merged) | Lua (`internal`), musl (`hidden` library names) | RC-12, D3 |
| driver | — | issue #54 | 8 projects (4.2) | RC-1, RC-2 |
| atomics | 9; 10 | semantics merged (#165), concurrency design merged (#149) | SQLite (relaxed load and store), Redis, CPython, the bootstrap | RC-15 is the first, sequential subset |
| asm | 9 | issue #23 | musl (system calls) | |
| tls, vla, complex | 9 | complex semantics merged (#167); vla issue #26 | musl, CPython | |
| hardening-debug | 11 | none | `-g` (4.1) | |
| codegen-settings | — | none | CPython (`-fno-omit-frame-pointer`) | |

### 5.2 By milestone

* **Milestone 4** (language slices): fn-ptr F3b; aggregates A to C,
  then bit-fields and member forms; enums; varargs definitions;
  volatile; the rest of void-ptr; unprototyped calls; `goto`. These are
  most of every project's list.
* **Milestone 5** (driver for real builds): configuring under
  `CC=lean-cc` (4.3, RC-6), the pre-pass removals (RC-1, RC-2), the
  visibility forms (RC-12), and the Autoconf (curl), CMake (zlib) and
  Meson (inih) builds as the named projects.
* **Milestone 9**: atomics, first under the sequential semantics
  (SQLite needs only relaxed `__atomic_load_n` and `__atomic_store_n`),
  then the rest for Redis, CPython and `lean.h`; inline assembly for
  musl; TLS and complex for musl and CPython.
* **Milestone 10**: the theorem for Redis's, curl's and CPython's
  threads. Their builds do not wait for it (the threads are foreign
  calls), but their test suites run code the sequential theorem does not
  cover, which the record must say.
* **Milestone 11**: `-g` (4.1), and the hardening options real
  distributions pass, which none of these builds does by default.

### 5.3 Decisions needed (for the coordinator to route to Kim)

* **D1. `-g` before milestone 11.** (a) The builds pass `CFLAGS`
  without `-g`, recorded as an exclusion (recommended: it is what the
  driver's rule allows today, and it needs no change); (b) accept `-g`
  and emit no debug information, which the driver's rule forbids
  (an accepted setting is carried out).
* **D2. `-Werror=NAME`.** (a) A lean-c-frontend request to make named
  warnings errors (recommended); (b) the builds drop the options,
  recorded as an exclusion, until it lands.
* **D3. The musl profile.** How a C library is built by `lean-cc`: its
  definitions of reserved and library names, their hidden visibility,
  `weak` and `alias`, and the test programs linked against it. A design
  of its own, before any musl PR.
* **D4. Addresses of union members** (decision 72, `slice.union-addr`):
  SQLite and Lua take them routinely. A semantics question, outside
  this plan's PRs.

These are listed for routing; none blocks RC-1 to RC-6.

## 6. Pull requests

Each is about a day's review or less. The "RC" numbers are this plan's
names, in order; independent ones can run in parallel. The language
PRs that other plans own (fn-ptr, aggregates A to C, floats) are not
repeated here.

**Toward the first M12 project compiling (SQLite).** inih comes first,
from owned work alone (3.0). The first project milestone 12 names is
SQLite: RC-1, RC-2 and RC-15 clear its first two stages, and RC-7 to
RC-10 and RC-13, RC-14, with the owned fn-ptr, aggregates and floats
work, are its intake list (3.2).

| PR | What | Depends on | Review |
|---|---|---|---|
| RC-1 | Driver: `BoolInit` against the pinned frontend. Check, with tests, which of the pre-pass's cases the pinned frontend (`92db4912`, #68's fix) now keeps unfolded or checks itself; remove the pre-pass if all, otherwise admit what is now checked (typedef-name casts, enumeration constants and `offsetof` designators in integer initialisers, as section 4.2 lists) and keep the rest | none | less than a day |
| RC-2 | Driver: the same for `FoldedRem` (#66) and `Overflow` (#71), one PR each if they differ in size | none | a day each |
| RC-3 | Tracker: SQLite's testfixture units as a row (with `-g` left out, D1), and a Tcl record for its headers | none | a day |
| RC-4 | Tracker: Redis 7.2.17 and curl 8.24.0 rows, configured by generation steps with the host gcc as their builds configure them | none | a day |
| RC-5 | Tracker: musl 1.2.5 (configured with `CC=lean-cc`) and CPython 3.15.3 rows | RC-4's pattern | a day |
| RC-6 | Build systems: the toy Autoconf project gains `AC_C_CONST`, `AC_CHECK_FUNCS` and `AC_CHECK_DECLS`, each expected to fail on its named refusal until it lands; curl's and CPython's `configure` under `CC=lean-cc` as nightly checks | none (it switches to success with #718, F3a and RC-7) | a day |
| RC-7 | Intake: calls through a declaration without a prototype, with no arguments (`char f (); … f ()`; C17 6.5.2.2p6, 6.7.6.3p14), as Autoconf 2.71 writes them (TRUSTED) | none | a day |
| RC-8 | Bounds: definitions with up to 22 parameters (incoming stack arguments), the counterpart of #743's calls out (TRUSTED where the ABI relation changes) | none | a day; may split into intake and ABI |
| RC-9 | Aggregates D: bit-field members and their expressions through the intake (the semantics, `BitField.lean`, exists) | #709's PR A | a day |
| RC-10 | Aggregates E: flexible array members (#537) and `const` members | #709's PR A | a day |
| RC-11 | Enums: objects of enumerated types and their conversions (its underlying type, `unsigned int` or `int` as GCC chooses), then their passing (two PRs) | none | a day each |
| RC-12 | Visibility: `visibility("internal")`. GCC documents it as `hidden` with a further processor-specific meaning; whether the x86-64 psABI adds one, and what GCC emits, is checked first | none | less than a day |
| RC-13 | Varargs definitions: `va_start`, `va_arg` of integers and pointers, `va_end`; floating `va_arg` after floats S3 | floats S3 for the second part | a day each |
| RC-14 | Volatile through the intake (the semantics landed in #162) | none | a day; may split by access kind |
| RC-15 | Atomics A1 (milestone 9): relaxed `__atomic_load_n` and `__atomic_store_n` of integers and pointers under the sequential semantics, and `__has_extension(c_atomic)` agreeing with the profile | a lean-c-frontend profile option and repin | a day here, after the frontend |

After these, SQLite's units are expected to stop at d72-unions (D4),
provenance and jumps, which their own issues carry, and then at the
backend, where the link, the image check, `speedtest1`'s run and the
first compile-time measurement follow. The testfixture then runs the
Tcl suite, with its exclusions recorded.

**The first independent PR is RC-1**: it depends on nothing in flight,
it touches only the driver, and it removes a refusal from eight of the
projects above.

## 7. What this plan does not decide

* The order of the language PRs that other plans own (fn-ptr, aggregates
  A to C, floats): this plan only says which projects wait for them.
* Whether Redis or curl is milestone 12's large multithreaded
  application: both are surveyed; curl is closer by the counts (its
  gaps are fewer kinds, and it needs no atomics configured under
  `lean-cc`), Redis's test suite is easier to run (Tcl only). The choice
  can wait until RC-4's rows show both on the page.
* The musl profile (D3) and union-member addresses (D4).
* Performance targets: milestone 8's; the measurements start when
  `sqlite3.c` reaches the backend.
