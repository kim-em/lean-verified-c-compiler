# The musl profile (milestone 12, D3): design

Status: **design; nothing here is built yet.** This document answers
decision D3 of the milestone 12 plan (`docs/design/REAL-CODE.md`,
section 5.3, decided 2026-12-20): how `lean-cc` builds a C library, musl
1.2.5, and how the test programs are linked against it and checked. It
changes no code and no rule. PLAN.md stays the authority (*Testing*,
items 3 and 6; *Milestones*, item 12). Where this document and PLAN.md
differ, PLAN.md wins and this document is wrong. Each question below
ends in a recommendation. A recommendation becomes a rule only through
the pull request that implements it, and a recommendation that needs a
PLAN.md change is marked as such and goes through Kim.

Snapshot base: `main` at `cd4865425` (2026-12-21). musl: the release
tarball `musl-1.2.5.tar.gz`, SHA-256
`a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4`. The
inventory below was measured on x86-64 Linux with the host's gcc and
musl's own `configure` (no options but `--prefix`) and `make`. RC-5
(`docs/design/REAL-CODE.md`, section 6) pins the same tarball for the
tracker's survey row.

## 1. What PLAN.md asks

* *Testing*, item 3: "musl libc, with the test programs linked against
  the musl `lean-cc` built. Its `long double` code, assembly sources and
  nonlocal control transfer are excluded, and the exclusions are
  recorded." Each real program must also say which objects `lean-cc`
  produced, which tests ran and which exclusions apply.
* *Milestones*, item 12: "building musl through `lean-cc` and running
  libc-test".
* *Testing*, item 6: every compiled program's linked image is checked,
  as part of the delivery path. A test program linked against a
  `lean-cc`-built musl is such a program, and so is a shared `libc.so`
  if one is built.

So the deliverable is a musl built with `CC=lean-cc` (minus the three
recorded exclusions), and libc-test's programs, compiled by `lean-cc`
and linked against it, with each link checked and the results recorded.

## 2. Inventory of musl 1.2.5 on x86-64

Measured with `nm -D --defined-only lib/libc.so`, `readelf -s` over
`lib/libc.a`'s members, and the source tree.

**Exports of `libc.so`.** 1,647 defined dynamic symbols:

| Kind | Count |
|---|---|
| functions, strong (`T`) | 1,414 |
| functions, weak (`W`) | 200 |
| objects, weak (`V`) | 10 |
| objects in `.bss` (`B`) | 14 |
| objects in `.data` (`D`) | 6 |
| objects, read-only (`R`) | 3 |

128 addresses carry more than one exported name (266 names in all).
musl makes such names with its `weak_alias` macro, used 295 times under
`src/`. 134 exported names begin with `__`, a spelling C17 7.1.3p1
reserves for every use. No exported name ends in `_chk`: musl 1.2.5
defines none of glibc's checking functions.

**Names `lean-cc` treats as the library's.** At least 659 of the 1,647
exports are names `ImageCheck.libraryName` recognises, counting its
`reservedName`, `libraryNames` and `mathNames` parts only (not
`Ast.libcBuiltinNames`, so this is a lower bound). Of the 379 names in
`libraryNames`, 271 are musl exports. Most of the others are macros or
generic functions that C17 does not require to be external symbols (the
`atomic_*` names), Annex K's interfaces, which musl does not provide,
and the linker's symbols (`_end`, `_start`).

**Internal names and visibility.** `src/include/features.h` defines:

```c
#define weak __attribute__((__weak__))
#define hidden __attribute__((__visibility__("hidden")))
#define weak_alias(old, new) \
	extern __typeof(old) new __attribute__((__weak__, __alias__(#old)))
```

58 headers under `src/` use `hidden`. Over `libc.a`'s 1,345 members, the
defined global or weak symbols have default visibility 1,663 times and
hidden visibility 339 times.

**Assembly sources (x86-64).** musl's build takes an architecture
directory's file in place of the generic file of the same base name.
Under `src/*/x86_64/` there are 30 assembly sources:

| Directory | Files | What they are |
|---|---|---|
| `src/math/x86_64` | 15 (`__invtrigl.s`, `acosl.s`, …, `truncl.s`) | all `long double` functions |
| `src/string/x86_64` | 3 (`memcpy.s`, `memmove.s`, `memset.s`) | have generic C files in `src/string` |
| `src/setjmp/x86_64` | 2 (`setjmp.s`, `longjmp.s`) | nonlocal control transfer |
| `src/signal/x86_64` | 2 (`sigsetjmp.s`, `restore.s`) | nonlocal control transfer; the signal return trampoline |
| `src/thread/x86_64` | 4 (`__set_thread_area.s`, `__unmapself.s`, `clone.s`, `syscall_cp.s`) | thread start and cancellation points |
| `src/process/x86_64` | 1 (`vfork.s`) | `vfork` |
| `src/ldso/x86_64` | 2 (`dlsym.s`, `tlsdesc.s`) | the dynamic linker |
| `src/fenv/x86_64` | 1 (`fenv.s`) | the floating-point environment |

`crt/x86_64` adds `crti.s` and `crtn.s`. The 18 C files in
`src/math/x86_64` (`fabs.c`, `sqrt.c`, `lrint.c`, `fma.c`, …) each use
inline assembly. Their generic counterparts in `src/math` are plain C.
Five headers in `arch/x86_64` contain inline assembly: `atomic_arch.h`,
`crt_arch.h`, `pthread_arch.h`, `reloc.h` and `syscall_arch.h`. Every
system call goes through `syscall_arch.h`; the plan's survey counts 478
units in the inline-assembly class, described there as system calls
(`docs/design/REAL-CODE.md`, 3.6).

**Build flags.** `configure`'s `tryflag` puts into `CFLAGS_C99FSE`
`-std=c99`, `-nostdinc`, `-ffreestanding` (or, failing that,
`-fno-builtin`), `-fexcess-precision=standard` and `-frounding-math`,
each where the compiler accepts it. Into `CFLAGS_AUTO` it puts eight
`-Werror=` names:
`implicit-function-declaration`, `implicit-int`, `pointer-sign`,
`pointer-arith`, `int-conversion`, `incompatible-pointer-types`,
`discarded-qualifiers` and `discarded-array-qualifiers`. Its probes also
try clang's `-Werror=unknown-warning-option`,
`-Werror=unused-command-line-argument` and
`-Werror=ignored-optimization-argument` (`CFLAGS_TRY`), which gcc
rejects and `tryflag` then drops.

## 3. The questions

### 3.1 `-ffreestanding` and `-nostdinc`

Today `lean-cc` refuses both with C input. `-ffreestanding` is refused
because lean-c-frontend predefines `__STDC_HOSTED__` as 1, so the unit
checked would not be the one asked for (`Driver/Frontend.lean`).
`-nostdinc` is refused with the other preprocessor options the frontend
does not take. musl needs both: its headers are the only ones it may see,
and it is a freestanding implementation's library (C17 4p6), so
`__STDC_HOSTED__` must be 0 while it is built.

* (a) A lean-c-frontend request: a hosted/freestanding option that sets
  `__STDC_HOSTED__` and drops the hosted predefined macros, and an
  option that stops searching the system include directories. The
  driver maps `-ffreestanding` and `-nostdinc` onto them and stops
  refusing them.
* (b) Build musl hosted, with the host's headers searched after musl's,
  as the plan's survey did. This is not musl's own build, the units can
  see glibc's headers, and `__STDC_HOSTED__` is wrong.

**Recommended: (a).** It is the only option that builds musl's own
translation units. It is a frontend request in the D2 (a) pattern
(lean-c-frontend#473 for `-Werror=NAME`). Under `-ffreestanding` GCC
still assumes `memcpy`, `memmove`, `memset` and `memcmp` exist (GCC's
manual), so freestanding does not change 3.3's question.

### 3.2 Hidden visibility on library names

The driver refuses explicit hidden visibility on an external declaration
of a name `ImageCheck.libraryName` recognises (`driver.hidden-library`),
and the image check refuses a hidden definition of such a name
(`hiddenCallTarget`). This is because GCC can emit a call to such a name
on its own, with a default-visibility undefined symbol, and in a PIE GNU
ld then localises a hidden definition (`docs/design/LINKING.md`;
`docs/COMPLETENESS.md`, *Refused: hidden visibility on a library or
reserved name*). The rule is about calls GCC makes on its own: none of
the `lean-cc`-compiled code is involved. musl hides many such names (its
internal `__`-prefixed helpers are reserved names), and with `hidden`
left in place 1,068 of the survey's units stop at this check.

* (a) Keep the rule for programs, and give the musl build a profile in
  which it does not apply to the library's own units. This is justified
  only if the library is built without GCC-emitted calls of those names:
  every object in it is `lean-cc`'s, the assembly sources are excluded,
  and `lean-cc`'s back end emits no library call of its own. A search of
  `VerifiedCC/` for the strings `"memcpy"` and `"memset"` finds them
  only in `ImageCheck`'s name lists; the implementing PR must establish
  this for every library name. The image check still checks the library's
  link (3.6).
* (b) Build musl with `hidden` defined away, as the survey's scratch copy
  did. The hidden symbols then become default and exported. That changes
  musl's ABI (the 339 hidden definitions of `libc.a`'s members become
  default ones, interposable in a shared build), and it is not musl's own source.

**Recommended: (a)**, restated as a precise rule in the implementing PR.
The rule says which units the profile covers (those of the library's
own build, selected by a driver option, not by name), and keeps
`hiddenCallTarget` for any foreign object linked in. A foreign object
could be gcc-assembled code (3.5), and its calls are GCC's.

### 3.3 Definitions of library and reserved names

musl defines the names `lean-cc`'s semantics treats as the
environment's. A call to a function no unit defines is an external call
whose contract the environment supplies (`docs/C-SEMANTICS.md`,
*External contracts*; `docs/TRUST.md`). Once musl is compiled by
`lean-cc`, `memcpy`, `malloc` and the rest are compiled units' functions,
and a call to them from a test program resolves to a definition in the
link, not to the environment.

Three things follow, and the implementing PRs must settle each.

1. **Builtins and the library function.** The frontend elaborates
   `__builtin_memcpy` to a node with its own rule (`Red.memcpy`), and a
   plain call to `memcpy` to an ordinary call. Inside musl,
   `src/string/memcpy.c` is an ordinary definition. A program that uses
   both forms has one rule for the builtin and the compiled definition
   for the call. That is consistent only if the builtin never lowers to a
   call of the symbol `memcpy` that the library defines. The design PR
   for the profile must state the lowering of each builtin the frontend
   keeps (`Ast.libcBuiltinNames`).
2. **Reserved names.** C17 7.1.3p2 makes it undefined for a program to
   define a reserved identifier. The implementation may (musl is part of
   the implementation). So the profile is a statement about which
   translation units are the implementation's: the same driver option as
   3.2 (a).
3. **The checking builtins.** The frontend turns
   `__builtin___memcpy_chk` into a call of `__memcpy_chk`
   (`docs/C-SEMANTICS.md`, *The checking functions*), and musl exports no
   `__*_chk` function. A test program that uses a checking builtin then
   has an undefined reference under musl. GCC with glibc's headers emits
   such calls through `_FORTIFY_SOURCE`, and musl 1.2.5's headers do not
   implement it (no header under `include/` mentions it). So a test program built against musl's headers emits none
   unless its source calls the builtin directly. Recommended: refuse the
   checking builtins in a unit compiled against the musl profile, with a
   diagnostic naming the missing symbol. The refusal is checked by a
   test and recorded, and C17 7.1.3 reserves the names without requiring
   any of them.

### 3.4 `weak` and `alias`

musl's `weak_alias` (295 uses) and `weak` definitions are central:
`libc.so` exports 210 weak symbols, and 128 addresses carry several
names. The linkage-attribute semantics has merged (#171,
`docs/C-SEMANTICS.md`, `Linked.funAliasDef` and the weak-definition
rules). The intake and checked linking for them remain the `attributes`
unblocker (`scripts/tracker/unblockers.toml`; the plan counts 166 musl
units). That unblocker is a prerequisite of the musl build, not a part of
this profile, and its PRs are milestone 4's.

### 3.5 The excluded sources

PLAN.md excludes musl's `long double` code, assembly sources and
nonlocal control transfer, and asks that the exclusions be recorded. For
each excluded source the build either omits the function, uses a
substitute, or links a foreign object.

| Source | Recommended treatment | Effect on tests |
|---|---|---|
| `src/math/x86_64/*.s` (15, `long double`) | omitted with the rest of musl's `long double` code (which `lean-cc` refuses anyway; PLAN.md's exclusion) | libc-test's `long double` math tests omitted, recorded |
| `src/math/x86_64/*.c` (18, inline assembly) | the generic C files in `src/math` instead (musl's own fallback) | none expected; the generic files are musl's portable implementations |
| `src/string/x86_64/{memcpy,memmove,memset}.s` | the generic C files in `src/string` | none expected |
| `setjmp.s`, `longjmp.s`, `sigsetjmp.s` | foreign objects, assembled by the host's toolchain from musl's sources | tests of `setjmp`/`longjmp` run, but a pass is not evidence for `lean-cc` (the transfer is outside the semantics, PLAN.md *Language scope*); recorded as such |
| `restore.s`, `clone.s`, `__set_thread_area.s`, `__unmapself.s`, `syscall_cp.s`, `vfork.s` | foreign objects, as above | signal and thread tests run as foreign-backed |
| `dlsym.s`, `tlsdesc.s` (the dynamic linker) | omitted with the dynamic linker (3.6) | `dlopen` tests omitted |
| `fenv.s` | a foreign object | the floating-environment tests follow `docs/design/REAL-CODE.md`, 4.1 (classified by the premises, not restated here) |
| `crti.s`, `crtn.s`, `crt_arch.h`'s `_start` | foreign objects | none |

Swapping the arch-specific C files for the generic ones changes which of
musl's sources are built, so the record lists every substituted file.
Whether substituting counts as "excluding" (and so needs no PLAN.md
change) is for Kim. It is marked as such in the implementing PR.

The inline assembly of `syscall_arch.h` and `atomic_arch.h` is not an
assembly source, and it cannot be substituted: every system call and
every atomic operation uses it. `lean-cc` does not yet admit inline
assembly (the `asm` unblocker, milestone 9, issue #23). The options:

* (i) exclude the units that make system calls, which is most of musl's
  I/O, processes, time and threads;
* (ii) wait for milestone 9's inline-assembly slice, if it covers
  `syscall_arch.h`'s and `atomic_arch.h`'s sequences;
* (iii) one foreign object, built by the host toolchain from
  `syscall_arch.h`'s inline functions turned into out-of-line
  definitions (and the atomics likewise), called by the
  `lean-cc`-compiled units through ordinary external calls, whose
  contract is the environment's.

**Recommended: (ii) if milestone 9's slice covers these sequences when
the musl build is reached, else (iii).** (iii) keeps every C unit of musl
`lean-cc`'s. Its cost is a small patch to musl's internal headers,
recorded with the exclusions. Whether that patch is acceptable is for
Kim, because it changes musl's sources.

### 3.6 The library's form

* (a) A static archive, `libc.a`, with the test programs linked
  statically. The executable's link is the checked link. The dynamic
  linker (`ldso/`, `dlsym.s`, `tlsdesc.s`) is not built.
* (b) A shared `libc.so` as well. Its own link must be checked (PLAN.md,
  *Testing*, item 6), and the driver's checked `-shared` link refuses what
  musl's `libc.so` rule passes: `-nostdlib`, `-Wl,-e,_dlstart`, and the
  linker options outside `sharedLdOptions`
  (`docs/design/REAL-CODE.md`, 3.6). The library is also its own
  dynamic linker, which the image check does not model.

**Recommended: (a) first.** It needs no change to the shared-object
path, and it checks every test program's link, which is what PLAN.md
asks. (b) is a later step with its own design, once the shared-object
slices allow the options musl needs.

### 3.7 The test programs' checked link

libc-test (maintained apart from musl, with no releases, so the record
pins a commit) builds its tests with the C compiler and links them against
the C library under test. Under `CC=lean-cc` each test executable is
compiled from `lean-cc` units (the test) and linked against the
`lean-cc`-built `libc.a` (3.6 (a)), plus the foreign objects of 3.5. Each
link is the driver's ordinary checked executable link. The library's
members carry their `lean-cc` notes, so the pre-scan and the map check
(`docs/DRIVER.md`, *The check after the link*) account for them, and the
foreign objects are foreign code.

A test executable must also not link the host's glibc. The link uses
musl's `crt1.o` and `libc.a` and no default libraries. The driver's
executable link today adds gcc's default startup files and libraries, so
the profile needs a driver option selecting musl's (the same option as
3.2 (a), now in the link), and a check that no glibc object is in the
image: every input of the link is a `lean-cc` unit or one of the
recorded foreign objects of 3.5 (MUSL-6). The driver has no such check
today: it links foreign objects as foreign code, whatever they are.

What libc-test's results show:

* A test whose code and whose library paths are all `lean-cc`'s is
  evidence for `lean-cc`.
* A test that reaches a foreign object (3.5) runs, and its result is
  recorded as foreign-backed.
* A test of a feature outside the semantics (`setjmp`, signals, the
  floating-point environment's flags, threads beyond milestone 10's
  entry) runs and is recorded, but its pass is not evidence.

The record lists every test with its class.

## 4. Prerequisites outside the profile

| Need | Where it is fixed |
|---|---|
| `weak` and `alias` intake and checked linking | the `attributes` unblocker, milestone 4 (3.4) |
| aggregates, bounds, volatile, function pointers, enums | their unblockers (`docs/design/REAL-CODE.md`, 3.6 and 5.1) |
| `-ffreestanding`, `-nostdinc` | a lean-c-frontend request (3.1 (a)) |
| musl's eight `-Werror=` names | lean-c-frontend#473 (D2 (a)), through `--capabilities` |
| `-frounding-math` | refused by design. musl is built without it, and the floating-environment tests are classified as in `docs/design/REAL-CODE.md`, 4.1 |
| threads | milestone 10 and #371 for coverage (`docs/design/REAL-CODE.md`, 4.4) |
| inline assembly (`syscall_arch.h`, `atomic_arch.h`) | the `asm` unblocker, milestone 9 (3.5 (ii)), or the foreign object of 3.5 (iii) |

## 5. Pull requests

Each is about a day's review or less. None is opened by this document.

1. **MUSL-1: the profile option, design only.** A `docs/DRIVER.md`
   section naming the option that marks a build as the implementation's
   (3.2 (a), 3.3), what it changes (the hidden-library rule for its own
   units, the definitions of reserved names, the startup files and
   libraries of its links), and what it keeps.
2. **MUSL-2: the frontend requests.** File the freestanding and
   `-nostdinc` request (3.1 (a)) with lean-c-frontend, and add it to the
   pin queue.
3. **MUSL-3: the excluded-sources manifest.** A checked-in list of
   musl 1.2.5's excluded and substituted files (3.5), read by the
   tracker's musl record (RC-5), with a test that the list matches the
   tarball's tree.
4. **MUSL-4: the syscall and atomic foreign object** (3.5 (iii)), only
   if milestone 9's slice does not cover the sequences. The patch, its
   build with the host toolchain, and its recorded interface, after Kim
   rules on patching musl's internal headers.
5. **MUSL-5: the driver option** (MUSL-1's rule), with tests for the
   hidden-library exemption on profile units only, and for the
   refusal of checking builtins (3.3).
6. **MUSL-6: the checked static link against musl** (3.6 (a), 3.7): the
   startup files and libraries, no glibc in the image, and a small test
   program linked against a `lean-cc`-built subset of musl.
7. **MUSL-7: libc-test under the profile.** The pinned commit, the run,
   and the per-test record (3.7).

MUSL-5 and later wait for the `attributes` unblocker and for the
frontend's freestanding support. MUSL-1 to MUSL-3 do not.

## 6. What this document does not decide

* Whether substituting musl's generic C files counts as excluding the
  arch-specific ones (3.5): for Kim, through PLAN.md if needed.
* Whether a patch to musl's internal headers for the syscall object is
  acceptable (3.5): for Kim.
* A shared `libc.so` (3.6 (b)): a later design.
* The floating-environment tests' treatment beyond what
  `docs/design/REAL-CODE.md`, 4.1 already says.
