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
Lean stage is built from its emitted C the same way, and **Lean's test
suite runs on it**. Lean's runtime and native components stay in the
execution chain (the test is evidence of robustness, not a verified
bootstrap), so the inventory item 4 asks for keeps them.

Three further items hold for every build here. Item 6: each linked
executable or shared object passes the linked-image check, and a build
counts only when that check ran and passed; a link the driver completes
with the check skipped (a lazy-binding link, `-z lazy`, is one,
`docs/DRIVER.md`) does not count. Item 7: zero fallbacks, zero
validator rejections and zero malformed certificates, so a project
outside the intake fails and nothing falls back to another compiler.
Item 9: the compile time of `sqlite3.c` is at most 3x `gcc -O1`'s.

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
2. each logged compile of one C source (`-c`, or one source of a
   compile-and-link line, which became its own `-c`) was replayed with
   `lean-cc -c` and the same arguments. When `lean-cc` refused an option,
   the refusal was recorded, the option removed (for `-g`, every `-g`
   option), and the compile run again;
3. each diagnostic was classified with the tracker's own rules
   (`generate.classify_all` over `unblockers.toml`), as the tracker
   page classifies its rows.

Configure was also run with `CC=lean-cc` for curl, CPython, musl and
Expat, and the Redis build with `CC=lean-cc` (section 4.3).

What this measures, and what it does not:

* `lean-cc -c` runs its stages in this order: the driver's option
  checks; preprocessing and lean-c-frontend's elaboration; the driver's
  checks on the elaborated unit (`Driver/Overflow.lean`,
  `Driver/FoldedRem.lean`, `Driver/BoolInit.lean` and the visibility
  checks); the intake (`Slice`, `Bounds`, `Names`); then lowering,
  emission and assembly. A unit stops at its first refusing stage, and
  what a later stage would refuse is not seen: a frontend refusal
  (`profile.atomics`, say) hides the driver's checks after it. Where an
  early stage hid the rest, the source was patched in a scratch copy to
  look past it, and the patch is named where its numbers are used.
* A unit `lean-cc` compiled went through lowering, emission and
  assembly to an object; no refused unit did. The replay links nothing,
  so the link and the linked-image check are not measured for any
  project.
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
  repository. The tracker rows of section 6 (RC-3 to RC-5) make part of
  this measurement repeatable from `programs.toml`, within what a row
  can express (section 6, *The tracker rows*). The other numbers, the
  patched ones in particular, remain only this snapshot.

Versions: inih r58, zlib 1.3.1, SQLite 3.55.0 and Lua 5.4.9 (pinned
records in `tests/MANIFEST`); Redis 7.2.17 (the last 7.2 release,
BSD-3-Clause, PLAN.md *Licence manifest*), curl 8.24.0, musl 1.2.5,
CPython 3.15.3 and Tcl 8.6.16, fetched for the survey and not pinned
(RC-3 pins Tcl, RC-4 and RC-5 the others); Lean `v4.38.0-rc1`
(`lean-toolchain`) for the bootstrap, whose emitted C was the 107 `.c`
files under `.lake/build/ir` of this checkout, compiled with Lake's
`leanc`-style flags (`docs/DRIVER.md`, *Lean's Lake*).

## 3. The projects, closest first

| # | Project | Units `lean-cc` compiles | Most common unblockers (units) | Beyond the unblockers |
|---|---|---|---|---|
| 0 | inih r58 (`ini.c`) | 0/1 | fn-ptr and aggregates (the one unit)¹ | none |
| 1 | zlib 1.3.1, the library and `make test`'s `example.c` and `minigzip.c` | 3/17 | aggregates 10, fn-ptr 8, void-ptr 7, bounds 6, enums-abi 5 | the shared library (PIC) for `testshared` |
| 2 | SQLite 3.55.0: `sqlite3.c`, `shell.c`, `speedtest1.c` | 0/3 | see 3.2 | the `driver` checks, atomics, compile time |
| 2a | SQLite's testfixture: `sqlite3.c` again and 89 test and extension units | 12/90 | fn-ptr 77, bounds 46, aggregates 37, floats 35, provenance 20 | `-g` (every unit), Tcl |
| 3 | Lua 5.4.9 (33 units) | 0/33 | pic 18, fn-ptr 12, floats 11, aggregates 9, d72-sequencing 5 | `setjmp`/`longjmp` |
| 4 | curl 8.24.0, libcurl and the tool | 78/238 | enums-abi 139, aggregates 136, fn-ptr 104, abi-domain 63, bounds 36 | configure (4.3), direct `pthread_*` calls |
| 5 | Redis 7.2.17 with its bundled dependencies | 9/147 | aggregates 89, fn-ptr 80, provenance 63, enums-abi 52, functions 44, floats 42 | `-g`, `-Werror=…`, atomics, direct `pthread_*` calls |
| 6 | musl 1.2.5 | 79/1321 (260 past `hidden`) | pic 1068; past `hidden`: aggregates 555, bounds 491, asm 478, volatile 377 | a libc profile (3.6) |
| 7 | CPython 3.15.3 | 5/398 | frontend 351 (336 of them the pyatomic `#error`, 3.7) | atomics, configure, `-g` |
| 8 | the generated-C bootstrap | 0/107 | atomics 107 | milestone 14's prerequisites |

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
PLAN.md (milestone 5) lists exactly these. The Meson harness today
accepts a build or a clean refusal and, on a successful build, asks for
inih's tests to be added (`tests/build-systems/run.sh`); the gate that
then requires a successful build and inih's own tests against untouched
pinned baselines is milestone 14's (#245's entry there). Until the PIC
slice the inih test executables are pinned to `-no-pie`. PLAN.md's
coverage qualification carries over: inih's file-based tests call
`fgets` through `ini_reader`, whose stream parameter is `void *`, not
`FILE *`, a call through an incompatible function type (C17 6.3.2.3p8,
6.5.2.2p9), so passing them does not claim theorem coverage of that
call. **inih is the first real project expected to compile**, and
nothing in this plan is needed for it beyond the work already owned.

### 3.1 zlib

The survey compiled the 15 library sources, `example.c` and
`minigzip.c` once each, with the flags the benchmark record uses
(`-O1 -std=gnu17 -DHAVE_UNISTD_H -D_LARGEFILE64_SOURCE=1`, static). They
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
exit test keeps every variant `configure` enables; `testshared` needs
the PIC slice's `-shared` link (milestone 6), and the variants are
separate compiles of the same sources. The CMake build test's `ctest`
(`tests/build-systems`) is a separate check.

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
   #\_\_\_). The host preprocessor that `lean-cc -E` runs (gcc 11) has
   no `__has_extension`, so `lean-cc -E` and `lean-cc -c` see different
   code here.
2. **The driver's checks.** With the atomic test patched out (scratch
   copy), the driver's check of static integer initialisers
   (`driver.bool-init`, `Driver/BoolInit.lean`) refuses two
   initialisers that cast to a typedef name:
   `24405875*(sqlite3_int64)8640000` and `MASKBIT64(…)`, which expands
   to `((u64)1)<<(n)`.
3. **The intake.** With both patched, the unit reaches the intake and
   gets 10,539 diagnostics: aggregates 6,327 (structures with a member
   outside the slice, 3,907, a message that covers incomplete, packed,
   flexible, over-aligned, `const` and `volatile` members among others;
   array decays, 689; uninitialised structures, 324; bit-field
   expressions, 556), fn-ptr 2,334 (members, parameters, null function
   pointers, indirect calls), floats 623, bounds 412 (definitions and
   calls of 7 to 11 parameters; structure-pointer conversions to a
   stricter alignment), volatile 273, d72-unions 170 (159 addresses of
   union members, `slice.union-addr`; 11 unsequenced accesses through
   overlapping members, `slice.union-unseq`), varargs-defs 164 (SQLite's
   own `printf`), void-ptr 89 (57 identity pointer casts, 32 other
   pointer conversions), jumps 78 (backward `goto` over uninitialised
   objects), provenance 67 (36 conversions of computed pointers, 31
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
once unpatched `sqlite3.c` compiles to an object with `lean-cc -c`;
lowering starting is not enough, since a unit refused there has no
object to time.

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
calls the theorem does not cover; that is an exclusion to record, not a
gap.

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
imports). The concurrency intake planned for milestone 10 refuses every
unit reference to a `pthread_*` name (`docs/design/CONCURRENCY.md`,
the 2026-12-17 pthread ruling; lifting it is #371), so after milestone
10 these units still need #371, or a configuration without them:
`--disable-threaded-resolver`, which leaves curl without threads and so
not *the multithreaded application*. curl's test suite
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
imports), which need #371 as curl's do. Its test suite is Tcl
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
(`driver.hidden-library`). With `hidden` defined away (scratch copy),
260 of 1,321 units compile, and the rest need aggregates 555, bounds
491, inline assembly 478 (system calls), volatile 377, abi-domain 273,
unsupported 270 (`long double`, which PLAN.md excludes), floats 265,
functions 189, void-ptr 178, attributes 166 (`weak`, `alias`), complex
46, and a few more (section 5.1).

musl needs a profile of its own, beyond the unblockers. A C library
defines the reserved names and the library functions that `lean-cc`'s
semantics and link checks treat as the environment's (`memcpy`,
`malloc`), and the test programs then link against it rather than
glibc. The checking builtins are a separate matter: `__builtin___memcpy_chk`
is a compiler builtin, which `lean-cc` lowers to a call of
`__memcpy_chk`, an environment function with a glibc contract
(`docs/C-SEMANTICS.md`), and musl 1.2.5 exports no `__*_chk` functions;
so the profile inventories musl's actual exports and says how the
checking builtins are handled under it (C17 7.1.3 reserves the names
without requiring any of them). That profile is a design question for
milestone 12 itself (section 5.3, D3), not an intake slice.

### 3.7 CPython

Two gates before any intake. First, `configure` with `CC=lean-cc` fails
(section 4.3). Second, with gcc's configuration, 336 of 398 units stop
at `#error "no available pyatomic implementation for this
platform/compiler"`: CPython 3.15 requires C11 atomics or GCC's atomic
builtins and has no fallback. Atomics (milestone 9) therefore gate
CPython entirely, and its threads, created with direct `pthread_*`
calls, need #371 (milestone 10 covers the C11 calls only). The other 15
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

Every one of the 107 emitted units stops at `lean.h`'s atomics (its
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
| `-frounding-math` | a gcc-configured musl | refused by design: the floating profile fixes the rounding mode (the default MXCSR control bits) and does not support `#pragma STDC FENV_ACCESS` (`docs/PROFILE.md`, *Floating point*) | not planned; see below |
| `-fno-strict-overflow` | CPython | refused by design (it implies `-fwrapv` and `-fwrapv-pointer`) | not planned |
| `-fno-omit-frame-pointer` | CPython 3.15 | refused until the backend keeps a frame pointer (`codegen-settings`) | the `codegen-settings` unblocker |
| `-fstack-clash-protection` | the bootstrap (`leanc`'s flags) | accepted under the dated exception (decision 62:b, `docs/DRIVER.md`) | milestone 11 (the hardening options) |
| `visibility("internal")` | Lua | refused (`driver.visibility`) | RC-12 |
| `visibility("hidden")` before `extern` on a data declaration (`LUAI_DATA`: `__attribute__((visibility("hidden"))) extern const TValue luaO_nilobject_;`) | Redis's bundled Lua 5.1 (15 units) | refused (`driver.visibility`); why this placement is refused is not analysed here | to be routed with #245 |

musl under `lean-cc` is built without `-frounding-math`. That says
nothing about which libc-test cases run: those that change the rounding
mode or read the floating-point environment (C17 7.6.1p2) run as
empirical checks like the rest, outside the theorem, and PLAN.md lists
no exclusion for them. An exclusion beyond PLAN.md's would go through
PLAN.md.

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

`BoolInit` has three scanners. A `_Bool` object's initialiser refuses
every identifier; another integer object's skips the operands of
`sizeof` and the alignment operators and refuses every other
identifier; a structure's or union's refuses the `_Bool`-related
keywords and typedef names. Each `driver.bool-init` site looked at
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
is Autoconf 2.71's, and the decisive check is the C99 test's VLA
(`profile.vla`). The `__STDC_NO_VLA__` the profile defines does not
help, since 2.71's test does not consult it. So the milestone 5
Autoconf project needs the VLA slice, or Expat regenerated with an
Autoconf whose C99 test honours `__STDC_NO_VLA__`, which would be a
change to the pinned record. The toy Autoconf project
(`tests/build-systems/autoconf`) uses none of these probes, which is why
its configure passes. musl's hand-written `configure` passes. Redis has
no configure.

### 4.4 The C library surface

The projects call into glibc and the host's Tcl through foreign calls.
The image check checks their interface shape: the symbols, and the
argument and result ABI classes derived from the prototypes (Floats
S2b1, per-class contracts). It does not establish their behaviour:
that a foreign routine keeps the memory and callback contract the
theorem assumes is the environment's premise (`docs/TRUST.md`).

From the gcc builds' undefined symbols: Redis imports 312 symbols (18
`pthread_*`), curl 120 (13 `pthread_*`), CPython 1,179 (33 `pthread_*`,
`__sigsetjmp`). The `<math.h>` imports, by project:

* Redis: `asin`, `ceil`, `cos`, `floor`, `log`, `pow`, `round`, `sin`,
  `sqrt` (`double` in and out); `ceilf`, `floorf`, `roundf` (`float`);
  `lround`, `llrint` (a `double` in, an integer result); `llroundl`
  (`long double`, outside PLAN.md's scope, so that code must be
  configured away or recorded as excluded).
* CPython: 32 `double` functions such as `atan2`, `fma`, `fmod` and
  `hypot`, and `frexp` (writes an `int *`), `ldexp` (an `int`
  argument) and `modf` (writes a `double *`).
* curl: none.

These are ordinary calls, gated by floats S3 and the classes above; the
builtin forms (`__builtin_floor` and the like) are a separate
unblocker, `math-builtins`.

Threads and signals are not milestone 10's alone. Milestone 10's
theorem covers units that use the C11 thread calls; a unit referencing
any `pthread_*` name is refused (#371 lifts that), so the direct
`pthread_*` calls of Redis, curl and CPython need #371 whatever
milestone 10 delivers. Signal handlers stay outside the model after
milestone 10 too (`docs/design/CONCURRENCY.md`, *Not modelled*; C17
7.14.1.1), as do `setjmp` and `longjmp` (PLAN.md, *Language scope*):
Redis and CPython install handlers, and their records say so.

### 4.5 Test suites

| Project | Suite | Needs |
|---|---|---|
| zlib | `make test`: `teststatic`, `testshared`, and `test64` where configure enables it | the PIC slice's `-shared` link for `testshared` |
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

Every unblocker the survey met, with the units it stops (the first
refusing stage only; musl past `hidden`):

| Unblocker | Milestone | So far | Needed by | Notes |
|---|---|---|---|---|
| fn-ptr | 4 | F3a #752; F3b next (plan #712); #727 (documentation and raw-lowering follow-ups of F2) | inih, zlib, SQLite, Lua, curl, Redis, Autoconf | the largest by diagnostics in SQLite after aggregates |
| aggregates | 4 (structs) | PRs A #718, B and C (#709) | all | bit-field members and expressions and `const` and flexible array members are beyond #709 (RC-9, RC-10) |
| floats | 4 (floats) | S2b2b, then S3 (no PRs yet) | SQLite, Lua, Redis, curl, musl, CPython | also gates the `<math.h>` imports |
| enums-abi | 4 | semantics merged (#205, #219, #220) | curl (139 units), Redis, zlib, CoreMark | RC-11 |
| abi-domain | 4 | the ABI relation's C side merged (decision 50, #284) | curl (63), musl (273), Redis (22), CPython (8), zlib (2), SQLite (11 diagnostics) | its cases fall to other PRs: enumerated parameters to RC-11's second part, `va_list` parameters to RC-13's, aggregate parameters and results to decision 50's ABI PRs, `long double` to the exclusions |
| bounds | — | issue #361 | SQLite (definitions with 7 to 11 parameters), zlib, curl, Redis, musl | RC-8 |
| varargs-defs | 4 (varargs) | none | SQLite, zlib, curl, Redis, Lua, musl | RC-13 |
| volatile | 4 (volatile) | semantics merged (#162; `docs/C-SEMANTICS.md`, *Volatile accesses*) | SQLite, musl | RC-14 |
| void-ptr | 4 | none open (`void *` and #440's conversions merged) | SQLite (57 identity casts, 32 other conversions), zlib, Redis, musl, CPython | no PR here: the identity cast is small and unowned (section 6, *After these*) |
| jumps | 4 (`goto`) | issue #72 | SQLite, Redis, curl, musl | |
| provenance | — | issue #361 | Redis (63), musl, CPython, SQLite, Expat | |
| d72-unions | — | issues #435 (member addresses), #455 (member-aware access tracking) | SQLite (159 `slice.union-addr`, 11 `slice.union-unseq`), Redis, curl, musl, Lua | D4 |
| d72-sequencing | — | issue #319 (`slice.builtin-rmw`); `slice.call-order` has no issue | Lua, Redis, SQLite (13, all `slice.call-order`), zlib, curl, musl | the survey met `slice.call-order`, which #319 does not cover: an issue for it is needed (C17 6.5.2.2p10) |
| functions | 4 | none | Autoconf (4.3), Redis (44 units), musl, CPython | RC-7 |
| gnu-ext | 4 | none | SQLite's shell (104 diagnostics), Redis (9), curl (2) | no PR here yet |
| attributes | 4 | none | musl (166: `weak`, `alias`), Redis (1) | D3 for musl |
| pragma | 4 | none | Redis (7: `#pragma` in a function body; 7: `FENV_ACCESS`), musl | `FENV_ACCESS` stays refused (4.1) |
| pic (visibility) | 6 | issue #245 (parts a and b merged) | Lua (`internal`), Redis's bundled Lua (15, 4.1), musl (`hidden` library names) | RC-12, D3 |
| driver | — | issue #54 | 8 projects (4.2) | RC-1, RC-2 |
| atomics | 9; 10 | semantics merged (#165), concurrency design merged (#149) | SQLite (relaxed load and store), Redis, CPython, the bootstrap | RC-15 is the first, sequential subset |
| asm | 9 | issue #23 | musl (system calls) | |
| tls, vla, complex | 9 | complex semantics merged (#167); vla issue #26 | musl (complex 46, vla 10), Redis (vla 4), CPython, Expat's configure (4.3) | |
| unsupported | — (PLAN.md, *Not supported*) | none: exclusions | musl (270, `long double`), SQLite (13, `__int128`), Redis (5) | musl's `long double` is a recorded exclusion; SQLite's `__int128` goes with `-DSQLITE_DISABLE_INTRINSIC`, recorded as the configuration |
| frontend | — | lean-c-frontend | CPython (351: 336 the pyatomic `#error`, 15 others, 3.7), musl (11: x87 asm constraints, an incomplete tentative definition) | the pyatomic units go with atomics; the 15 others and musl's 11 need routing (`conv.incompatible-pointer` is a constraint violation, refusing it is allowed) |
| hardening-debug | 11 | none | `-g` (4.1) | |
| codegen-settings | — | none | CPython (`-fno-omit-frame-pointer`) | |

### 5.2 By milestone

* **Milestone 4** (language slices): fn-ptr F3b; aggregates A to C,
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
  musl; TLS, VLAs and complex for musl, CPython and Expat's configure.
* **Milestone 10** and after. Three things are separate. (1) The builds
  and the test suites as empirical checks: these wait for neither
  milestone 10 nor #371 beyond the intake's own refusals; until
  milestone 10 lands no `pthread_*` refusal exists, and the threads are
  foreign calls whose code no theorem covers. (2) Direct `pthread_*`
  calls once milestone 10's intake refuses them: #371, for Redis, curl's
  threaded resolver and CPython. (3) The concurrent image guarantee,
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
  `alias`, the checking builtins (3.6), and the test programs linked
  against it. Recommended: a design document of its own
  (`docs/design/`) before any musl PR, starting from an inventory of
  musl 1.2.5's exports.
* **D4. Union members** (pending; decision 72's `slice.union-addr` and
  `slice.union-unseq`). SQLite and Lua take member addresses routinely;
  an unsequenced pair of accesses through overlapping members is a
  different question (C17 6.5p2 against 6.5.3.2p1 and 6.7.2.1p6).
  Recommended: route them separately, member addresses to #435 first
  (159 of SQLite's 170) and the unsequenced accesses to #455.

None blocks RC-1 to RC-6.

## 6. Pull requests

Each is about a day's review or less. The "RC" numbers are this plan's
names; the *Depends on* column gives the order, and independent ones
can run in parallel. The language PRs that other plans own (fn-ptr,
aggregates A to C, floats) are not repeated here.

**Toward the first M12 project compiling (SQLite).** inih comes first,
from owned work alone (3.0). The first project milestone 12 names that
can compile is SQLite. RC-1, RC-2 and RC-15 clear its first two stages;
RC-7 to RC-11, RC-13 and RC-14, with the owned fn-ptr, aggregates and
floats work, are the first tranche of its intake list; the rest is
under *After these*.

| PR | What | Depends on | Review |
|---|---|---|---|
| RC-1 | Driver: `BoolInit`'s integer-object scanner against the pinned frontend (`92db4912`, #68's fix). Probe what the frontend now keeps, folds and refuses, and narrow the scanner to the identifiers whose initialisers the frontend checks or the intake refuses on its own (the typedef-name casts, enumeration constants and `offsetof` designators of 4.2), keeping typedef names of `_Bool` refused; the `_Bool` object's and the aggregate scanners are unchanged. The tests take each case through the driver and the intake, and through a checked link where it compiles: the positive typedef, enumerator and `offsetof` cases; a direct and a nested conversion to `_Bool` (`int x = (_Bool)(a + 100);` for `int a[2]`, C17 6.5.6p8), still refused; and the typed-only reference to an undefined hidden object (`_Bool b = s;`, `docs/TRUST.md`), still refused. Whether this clears the eight projects' sites is that PR's result | none | less than a day |
| RC-2 | Driver: the same for `FoldedRem` (#66) and `Overflow` (#71), one PR each if they differ in size | none | a day each |
| RC-3 | Tracker: SQLite's testfixture units as a row, and a `tests/MANIFEST` record for Tcl 8.6.16 (its headers for the row; its interpreter for Redis's suite, 3.5) | none | a day |
| RC-4 | Tracker: Redis 7.2.17 and curl 8.24.0 records and rows, each configured by a generation step with the host gcc | none | a day |
| RC-5 | Tracker: musl 1.2.5 and CPython 3.15.3 records and rows | RC-4's pattern | a day |
| RC-6 | Build systems: the toy Autoconf project gains `AC_C_CONST`, `AC_CHECK_FUNCS` (of a present and an absent function) and `AC_CHECK_DECLS`; curl's and CPython's `configure` under `CC=lean-cc` as nightly checks | none | a day |
| RC-7 | Intake: calls through a declaration without a prototype, with no arguments (`char f (); … f ()`; C17 6.5.2.2p6, 6.7.6.3p14), as Autoconf 2.71 writes them (TRUSTED) | none | a day; may split |
| RC-8 | Bounds: definitions, declarations and calls with fixed prototypes of up to 22 parameters (incoming stack arguments), the counterpart of #743's calls out (TRUSTED where the ABI relation changes) | none | a day; may split into intake and ABI |
| RC-9 | Aggregates D: non-volatile bit-field members of the integer types, and their expressions, through the intake (the semantics, `BitField.lean`, exists) | #709's PR A | a day |
| RC-10 | Aggregates E: flexible array members (C17 6.7.2.1p18) in one PR; `const` members in another, after their semantics | #709's PR A; for `const`, the semantics | a day each |
| RC-11 | Enums: objects of enumerated types and their conversions, then their passing (two PRs) | none | a day each |
| RC-12 | Visibility: `visibility("internal")`. GCC documents it as `hidden` with a further processor-specific meaning; whether the x86-64 psABI adds one, and what GCC emits, is checked first | none | less than a day |
| RC-13 | Varargs: definitions with `va_start`, integer and pointer `va_arg`, `va_end` and `va_copy`; then `va_list` parameters (forwarding to a `v` function); floating `va_arg` after floats S3 | floats S3 for the last part | a day each |
| RC-14 | Volatile through the intake (the semantics landed in #162), by access kind | none | a day each |
| RC-15 | Atomics A1 (milestone 9): relaxed `__atomic_load_n` and `__atomic_store_n` of integers and pointers under the sequential semantics, with honest feature detection | a lean-c-frontend profile option and repin | a day here, after the frontend |
| RC-16 | Compile time: profile where `sqlite3.c`'s 6.5 minutes go (preprocessing and elaboration, the driver's checks, the intake, and the proof-free compile path once reached), with `lean-cc`'s `--time-report` and a sampling profiler, under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`, on the patched scratch copy until the unit compiles; a report, no optimisation | none | less than a day |

What each PR's tests must include, where the one-line description is
not enough:

* **The tracker rows (RC-3 to RC-5).** A row compiles each source with
  the tracker's own level and standard plus the row's common `defs`
  and `incs` (`scripts/tracker/programs.toml`), and its generation step
  runs with `CC` the host gcc. So a row measures the language blockers
  of the project's sources under its gcc configuration, not its own
  command lines: the option refusals (`-g`, `-Werror=…`) and the
  retries of section 2 are not in it, and stay in 4.1 and in RC-6's
  and the build-system checks. A project whose units need different
  flags is several rows (Redis: `src`, `hiredis`, the bundled Lua and
  the small dependencies; curl: libcurl and the tool), each row's
  `defs` taken from the logged build. Generation steps: SQLite's
  testfixture needs none beyond the Tcl headers; curl's runs
  `configure` and then removes `HAVE_ATOMIC` and `HAVE_STDATOMIC_H`
  (the patch of 3.4, named in the row) until RC-6 shows what a
  `lean-cc` configure writes; musl's runs `configure` and writes the
  generated headers, its row passing musl's include directories and
  flags without `-nostdinc` and `-ffreestanding` (as 3.6 says, not
  musl's own build, until D3). The scratch patches (SQLite's atomics,
  musl's `hidden`) are not rows: those numbers stay this snapshot's.
* **RC-6.** `AC_C_CONST` and `AC_CHECK_FUNCS` record `no` and let
  configure finish, while `AC_CHECK_DECLS` stops it, so one exit status
  cannot carry three verdicts. Each probe gets its own configure (or
  its own assertion on `config.log` and the generated header): the
  cached result, the header's definition, and the rejected `lean-cc`
  invocation with its diagnostic id. The gcc control configure and the
  header comparison the harness already has stay. The absent function
  tells a link failure (the right `no`) from an intake refusal (a wrong
  one).
* **RC-7.** Admitting the call is more than the intake: the typed
  layer (`Typed.funTypeOk`) requires a prototype and the lowering proof
  uses it, and the image check's prototypes (`ImageCheck.protosOf`)
  omit unprototyped declarations; each changes. Autoconf's probe is
  link-only: calling a foreign definition through `char f ()` with a
  different return type, or with parameters, is undefined (C17 6.2.7p2,
  6.5.2.2p6 and p9), so it stays a link test, and the running interop
  test uses a compatible `char f (void)` definition.
* **RC-8.** `Bounds.checkNode` checks the callee's type at each call,
  so a seven-parameter definition is useless with its callers still
  refused. Tests: 6, 7, 22 and 23 parameters (the last still refused),
  in both interop directions with GCC, for each admitted class.
* **RC-9.** Only non-volatile fields of the types C17 6.7.2.1p5
  requires (`_Bool`, `signed int`, `unsigned int`, plain `int`), as
  far as `BitField.lean` models them. Volatile fields (no read and
  write rules yet, C17 6.7.3p7), enumerated fields (no value rule) and
  the other implementation-defined field types (6.7.2.1p5) stay
  refused, and the aggregate and ABI paths of admitted fields are
  covered.
* **RC-10.** A store through a cast to a `const` member is undefined
  (C17 6.7.3p6), and the memory model can treat the member as writable
  today, which is why it is refused: the `const` member PR needs that
  semantics first. Flexible array members (6.7.2.1p18) have their own
  type gate. The nonempty static GNU initialiser of a flexible member
  is #537's (`flexible-init`), a separate item.
* **RC-11.** GCC chooses an enumeration's compatible type (C17
  6.7.2.2p4), and a packed one can be `unsigned char`. The PR uses the
  frontend's recorded choice, or is scoped to unpacked `int`-width
  enumerations with the rest refused.
* **RC-13.** zlib's `gzprintf` passes its list to `gzvprintf`, and
  SQLite's `sqlite3_vmprintf` takes a `va_list` parameter: these are
  `abi-domain` until the `va_list` parameter part, which also decides
  whether a `va_list` function is an entry foreign code may call. The
  floating part includes the caller's vector-register count (`%al`)
  before `va_arg` of a `double` is claimed end to end (C17 7.16,
  7.16.1).
* **RC-14.** Each PR states the access kinds it admits and keeps the
  others refused: the zeroing of an omitted volatile member, which can
  become a plain store today, and volatile bit-fields among them. The
  tests check the observed accesses' width and order (C17 5.1.2.3p6,
  6.7.3p7).
* **RC-15.** The pin's `c_atomic` advertises `_Atomic` and the Clang
  atomic builtins wholesale; turning it on for two relaxed builtins
  would send another project's configure into code the compiler still
  refuses. The PR defines what the partial slice advertises (and keeps
  `__STDC_NO_ATOMICS__` while `_Atomic` is refused, C17 6.10.8.3), and
  tests a supported and a refused probe through both preprocessing
  paths (the frontend's, and the host `gcc -E` that `lean-cc -E` runs).

After these, `sqlite3.c`, `shell.c` and `speedtest1.c` are expected to
stop at what this list leaves: d72-unions (D4), provenance (#361),
jumps (#72), the identity pointer casts and other void-ptr conversions,
`slice.call-order` (an issue to open), the abi-domain cases the PRs
above leave, `shell.c`'s gnu-ext (104), and `__int128` unless built
with `-DSQLITE_DISABLE_INTRINSIC`. Then come the backend and, once
unpatched `sqlite3.c` compiles to an object, the protocol compile-time
measurement, which waits for nothing else. Then the links and the image
checks, the shell's tests, `speedtest1`'s run with its named query
script, and the testfixture's Tcl suite, with its exclusions recorded.

**The first independent PR is RC-1**: it depends on nothing in flight,
it touches only the driver, and it may remove a refusal from eight of
the projects above.

## 7. What this plan does not decide

* The order of the language PRs that other plans own (fn-ptr, aggregates
  A to C, floats): this plan only says which projects wait for them.
* Whether Redis or curl is milestone 12's large multithreaded
  application. Both are surveyed. In the surveyed configuration curl is
  closer by the counts (its gaps are fewer kinds, and with the patched
  header it needs no atomics), and Redis's test suite is easier to run
  (Tcl only); both need #371 for their threads. A native `lean-cc`
  configure of curl may choose differently, so the choice waits for
  RC-6's result and RC-4's rows.
* The musl profile (D3) and union members (D4).
* Performance targets: milestone 8's. The protocol compile-time
  measurement starts when unpatched `sqlite3.c` compiles to an object
  with `lean-cc -c`; RC-16 is a profile, not that measurement.
