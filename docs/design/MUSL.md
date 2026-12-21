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
and linked against it, with each link checked. The in-scope tests must
pass (*Testing*, item 3: each project passes its own tests). Each
exclusion, each test outside the in-scope set and each test's evidence
class (3.7) is recorded.

## 2. Inventory of musl 1.2.5 on x86-64

Measured with `nm -D --defined-only lib/libc.so`, `readelf -s` over
`lib/libc.a`'s members, and the source tree.

**Exports of `libc.so`.** 1,647 defined dynamic symbols:

| Kind | Count |
|---|---|
| strong text symbols (`T`; all functions but `_dlstart`, which is untyped) | 1,414 |
| functions, weak (`W`) | 200 |
| objects, weak (`V`) | 10 |
| objects in `.bss` (`B`) | 14 |
| objects in `.data` (`D`) | 6 |
| objects, read-only (`R`) | 3 |

128 addresses carry more than one exported name (266 names in all).
musl makes most of them with its `weak_alias` macro, invoked 296 times
under `src/` (the macro's definition not counted), and some with several
labels in an assembly source (`setjmp`, `_setjmp` and `__setjmp` in
`setjmp.s`). 134 exported names begin with `__`, a spelling C17 7.1.3p1
reserves for every use. No exported name ends in `_chk`: musl 1.2.5
defines none of glibc's checking functions.

**Names `lean-cc` treats as the library's.** At least 659 of the 1,647
exports are names `ImageCheck.libraryName` recognises, counting its
`reservedName`, `libraryNames` and `mathNames` parts only (not
`Ast.libcBuiltinNames`, so this is a lower bound). Of the 379 names in
`libraryNames`, 271 are musl exports. Most of the others are the
`atomic_*` names (generic functions and macros that C17 7.17.1p6 does
not require to be external symbols, and the two fences of 7.17.4, which
are functions but which musl, having no `<stdatomic.h>`, leaves to the
compiler), Annex K's interfaces, which musl does not provide, the
linker's symbols (`_end`) and the startup objects' (`_start`, from
`crt1.o`).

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
| `src/math/x86_64` | 15 (`__invtrigl.s`, `acosl.s`, …, `truncl.s`) | all `long double` functions; four are placeholders that only keep the generic C file out: `__invtrigl.s` is empty, and `ceill.s`, `expm1l.s` and `truncl.s` hold one comment each (their functions are in `floorl.s` and `exp2l.s`) |
| `src/string/x86_64` | 3 (`memcpy.s`, `memmove.s`, `memset.s`) | have generic C files in `src/string` |
| `src/setjmp/x86_64` | 2 (`setjmp.s`, `longjmp.s`) | nonlocal control transfer |
| `src/signal/x86_64` | 2 (`sigsetjmp.s`, `restore.s`) | nonlocal control transfer; the signal return trampoline |
| `src/thread/x86_64` | 4 (`__set_thread_area.s`, `__unmapself.s`, `clone.s`, `syscall_cp.s`) | thread start and cancellation points |
| `src/process/x86_64` | 1 (`vfork.s`) | `vfork` |
| `src/ldso/x86_64` | 2 (`dlsym.s`, `tlsdesc.s`) | the dynamic linker |
| `src/fenv/x86_64` | 1 (`fenv.s`) | the floating-point environment |

`crt/x86_64` adds `crti.s` and `crtn.s`. The 18 C files in
`src/math/x86_64` (`fabs.c`, `fabsf.c`, `fabsl.c`, `fma.c`, `fmaf.c`,
`fmodl.c`, `llrint.c`, `llrintf.c`, `llrintl.c`, `lrint.c`, `lrintf.c`,
`lrintl.c`, `remainderl.c`, `remquol.c`, `rintl.c`, `sqrt.c`, `sqrtf.c`,
`sqrtl.c`) contain inline assembly. Eight of them are `long double`
functions. `fma.c` and `fmaf.c` use it only under `__FMA__` or
`__FMA4__` and otherwise include the generic file, and the generic
`fma.c` reaches inline assembly again through `a_clz_64`
(`atomic_arch.h`). A file that contains assembly is therefore not the
same as a unit whose translation reaches it. The implementing PRs count
the latter, headers included.

Five top-level headers in `arch/x86_64` contain inline assembly:
`atomic_arch.h`, `crt_arch.h`, `pthread_arch.h` (`__get_tp`, which reads
`%fs:0`), `reloc.h` and `syscall_arch.h`. The public header
`arch/x86_64/bits/io.h` (port I/O) is a sixth. Two C units have
assembly of their own: `src/env/__libc_start_main.c` (a compiler
barrier) and `src/string/explicit_bzero.c` (a memory barrier). The C
system call wrappers go through `syscall_arch.h`'s inline functions.
`syscall_cp.s`, `vfork.s` and `__set_thread_area.s` issue `syscall`
themselves. The plan's survey counts 478 units whose first refusal is
of the inline-assembly class, which covers explicit register variables
and every other inline assembly as well as system calls
(`docs/design/REAL-CODE.md`, 3.6).

**Build flags** (the ones this design depends on, not the full list).
`configure`'s `tryflag` puts into `CFLAGS_C99FSE` `-std=c99`,
`-nostdinc`, `-ffreestanding` (or, failing that, `-fno-builtin`),
`-fexcess-precision=standard`, `-frounding-math`,
`-fno-strict-aliasing` and `-Wa,--noexecstack`, each where the compiler
accepts it. `CFLAGS_MEMOPS` gets `-fno-tree-loop-distribute-patterns`,
for `memcpy.o`, `memmove.o`, `memcmp.o` and `memset.o` only: it keeps
GCC from turning their loops into calls of themselves. Into `CFLAGS_AUTO` it puts eight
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

Today `lean-cc` refuses both on every path that elaborates C (compile,
`-fsyntax-only`); `-E` on C runs the host preprocessor, which honours
them, so a configure probe that only preprocesses can pass where a
compile probe fails. `-ffreestanding` is refused because
lean-c-frontend predefines `__STDC_HOSTED__` as 1, so the unit checked
would not be the one asked for (`Driver/Frontend.lean`). `-nostdinc` is
refused with the other preprocessor options the frontend does not take.
C17 does not require a library's own sources to be translated
freestanding, but musl's build asks for both, and building what musl's
build asks for is the point: musl's headers must be the only ones its
units see, and `__STDC_HOSTED__` (C17 6.10.8.1) is 0 in that
translation.

* (a) A lean-c-frontend request: a hosted/freestanding option that sets
  `__STDC_HOSTED__` (and stops including `stdc-predef.h`, which GCC's
  hosted mode adds), and an option that stops searching the system
  include directories. The driver maps `-ffreestanding` and `-nostdinc`
  onto them and stops refusing them. `-nostdinc` alone does not isolate
  the search: `CPATH` and `C_INCLUDE_PATH` add directories, so the
  profile also fixes the search to musl's `include`, `arch/x86_64`,
  `arch/generic`, `src/include`, `src/internal` and its generated
  `obj/include`, with those variables refused or cleared, and the
  checked compile and the recorded replay (`Driver/CUnit.lean`) use the
  same search.
* (b) Build musl hosted, with the host's headers searched after musl's,
  as the plan's survey did. This is not musl's own build, the units can
  see glibc's headers, and `__STDC_HOSTED__` is wrong.

**Recommended: (a).** It is the only option that builds musl's own
translation units. It is a frontend request in the D2 (a) pattern
(lean-c-frontend#473 for `-Werror=NAME`). Under `-ffreestanding` GCC
still assumes `memcpy`, `memmove`, `memset` and `memcmp` exist (GCC's
manual), so freestanding does not change 3.3's question.

### 3.2 Hidden visibility on library names

Three checks refuse hidden visibility on a name `ImageCheck.libraryName`
recognises:

1. the driver, before the intake, on an explicitly hidden external
   declaration (`driver.hidden-library`);
2. the compile, after emission, on an emitted symbol of such a name
   made hidden, by `-fvisibility=hidden` say
   (`CUnit.hiddenLibrarySymbol`);
3. the image check, on a hidden definition of such a name, counting
   names made hidden by a reference too (`hiddenCallTarget`).

The reason is the calls GCC makes on its own. GCC can emit a call to
such a name with a default-visibility undefined symbol, and in a PIE
GNU ld then localises a hidden definition (`docs/design/LINKING.md`;
`docs/COMPLETENESS.md`, *Refused: hidden visibility on a library or
reserved name*). musl hides many such names (its internal
`__`-prefixed helpers are reserved names), and with `hidden` left in
place 1,068 of the survey's units stop at the first check.

Two further rules apply to every hidden symbol, library name or not.
The source link's premise `C.Linked.WF.visDef`
(`VerifiedCCSpec/C/LinkAttrs.lean`, decided by `CLinkCheck.visDefB`)
requires a hidden declaration that a unit uses to be defined by a
checked unit. The image check requires a checked strong definition of
a hidden symbol. 3.5's foreign objects break both rules. They define
hidden symbols that `lean-cc` units call: `__clone`,
`__set_thread_area`, `__syscall_cp_asm`, `__restore_rt`,
`__fesetround`, `__cp_begin`, `__cp_end`, `__cp_cancel` and
`__sigsetjmp_tail`. `vfork.s` also jumps to the hidden `__syscall_ret`,
which a `lean-cc` unit defines.

* (a) Keep the three checks for programs, and give the musl build a
  profile in which they do not apply to the library's own units. Such
  a unit is selected by a driver option, not by its name, and its
  `lean-cc` note records the role. The exemption holds only in the
  profile's static non-PIE link (3.6 (a)), where the PIE localisation
  behind the rule does not arise. It is justified for `lean-cc`'s
  objects only if `lean-cc`'s back end emits no library call of its
  own. A search of `VerifiedCC/` for the strings `"memcpy"` and
  `"memset"` finds them only in `ImageCheck`'s name lists, and the
  implementing PR must establish this for every library name. The
  foreign objects' references are explicit in musl's assembly sources,
  not GCC's own calls. The manifest (MUSL-3) lists each one and each
  hidden symbol the objects define, and the exemption covers exactly
  those. The two hidden-definition rules still refuse the foreign
  definitions. So (a) also needs one of:
  * (a1) a recorded patch to musl that drops `.hidden` (and the
    `hidden` declarations in `src/internal`) for those nine symbols, so
    they are default-visibility foreign definitions. In a static
    executable this changes nothing at run time;
  * (a2) a change to `visDef` and to the image check that admits a
    hidden definition from a recorded foreign object. That changes a
    trusted premise, so it is a TRUSTED PR and its statement waits for
    Kim.
* (b) Build musl with `hidden` defined away, as the survey's scratch copy
  did. The symbols whose visibility comes from the macro become default
  and exported. That changes musl's ABI (most of the 339 hidden
  definitions in `libc.a`'s members, interposable in a shared build),
  and it is not musl's own source. The assembly sources' literal
  `.hidden` directives are unaffected, so (b) still meets the foreign
  definitions problem above.

**Recommended: (a) with (a1)**, restated as a precise rule in MUSL-1.
(a1) is the smaller change and touches no trusted premise. Like 3.5
(iii), it is a patch to musl's sources, which needs Kim's ruling.

### 3.3 Definitions of library and reserved names

musl defines the names `lean-cc`'s semantics treats as the
environment's. A call to a function no unit defines is an external call
whose contract the environment supplies (`docs/C-SEMANTICS.md`,
*External contracts*; `docs/TRUST.md`). Once musl is compiled by
`lean-cc`, `memcpy`, `malloc` and the rest are compiled units'
functions. What a call means then depends on the definition the link
selects (C17 6.9p5), not on the name:

* a `lean-cc` definition: an ordinary call of compiled code;
* a recorded foreign definition (`fegetround`, from `fenv.s`, 3.5): an
  external call, with the contract the manifest records for it;
* no definition, or only a weak reference: the link's existing rules
  (an undefined reference fails the link; an unresolved weak reference
  follows `docs/C-SEMANTICS.md`'s weak rules).

Four things follow, and the implementing PRs must settle each.

1. **Builtins and the library function.** The frontend gives
   `__builtin_memcpy` a node of its own (`Builtin.memcpy`, rule
   `Red.memcpy`), which the back end lowers inline, as a `copy` of the
   constant size (`VerifiedCC/Compile/Lower.lean`), and never as a
   call. The other string and memory builtins
   (`Ast.libcBuiltinNames`) elaborate as ordinary calls of the library
   function, which under musl resolve to musl's definition like any
   other call. MUSL-1 lists the nodes the frontend keeps, the builtins
   that become ordinary calls, and the checking builtins (item 4), and
   confirms that no kept node lowers to a call.
2. **The library's C17 contract.** A test program's call of a musl
   function is checked against musl's compiled body, not against C17's
   description of the function. For example, `memcpy(NULL, NULL, 0)`
   is undefined by C17 7.24.1p2 and 7.1.4p1, but a byte-loop body runs
   it without an access. Being more defined than C17 is allowed
   (decision 72). So `lean-cc`'s theorem shows that the image behaves as
   musl's C source does. It is not evidence that musl meets C17's
   library clauses: libc-test is that evidence, and its results are
   classed as in 3.7. A call that reaches a body the semantics cannot
   run yet is refused at intake, like any other unit.
3. **Reserved names.** C17 7.1.3p1 reserves identifiers by context:
   those beginning with `__` or `_` and a capital for every use, and the
   library's external names for external linkage. 7.1.3p2 makes it
   undefined for a program to declare or define them in a reserved
   context. The implementation may, and musl is part of the
   implementation. The driver's `Names` predicate
   (`VerifiedCCSpec/Frontend/Names.lean`) already admits many `__`
   identifiers and keeps a separate private namespace. So the profile
   changes one thing: it lets the units the profile option selects
   (3.2 (a)) define the library's external names and the reserved
   names that musl exports. The compiler's and linker's own names stay
   reserved. MUSL-1 lists both sets.
4. **The checking builtins.** The frontend turns
   `__builtin___memcpy_chk` into a call of `__memcpy_chk`
   (`docs/C-SEMANTICS.md`, *The checking functions*), and musl exports no
   `__*_chk` function. GCC with glibc's headers emits such calls through
   `_FORTIFY_SOURCE`. musl 1.2.5's headers do not implement it (no
   header under `include/` mentions it), so they introduce no such call.
   One appears only if a test's source calls the builtin, or names
   `__memcpy_chk` itself. Either way the musl-only link then fails on an
   undefined reference, which is the link's ordinary rule and needs
   nothing new. Recommended: also refuse the checking builtins when a
   unit is compiled in the profile's application role (3.7). That is a
   per-unit compile diagnostic naming the missing symbol, so a
   separately compiled object is refused before its link. The refusal
   is checked by a test and recorded. C17 7.1.3 reserves the names
   without requiring any of them.

### 3.4 `weak` and `alias`

musl's `weak_alias` (296 invocations) and `weak` definitions are
central: `libc.so` exports 210 weak symbols, and 128 addresses carry
several names. The linkage-attribute semantics has merged (#171,
`docs/C-SEMANTICS.md`, `Linked.funAliasDef` and the weak-definition
rules). The intake and checked linking for them remain the `attributes`
unblocker (`scripts/tracker/unblockers.toml`; the plan counts 166 musl
units). That unblocker is a prerequisite of the musl build, not a part of
this profile, and its PRs are milestone 4's. The semantics as merged
describes a dynamic non-PIE link (`VerifiedCCSpec/C/LinkAttrs.lean`). A
static archive adds member selection. `__syscall_cp_c` is a weak alias
in `src/thread/__syscall_cp.c` and has a strong definition in
`pthread_cancel.o`, and which one the image gets depends on whether
`pthread_cancel.o` is extracted. Weak references to linker-defined
symbols also resolve differently in a static link. So the prerequisite
includes the static link's rules, with a test for a weak definition
alone and one for the extracted strong member.

### 3.5 The excluded sources

PLAN.md excludes musl's `long double` code, assembly sources and
nonlocal control transfer, and asks that the exclusions be recorded. For
each excluded source the build either omits the function, uses a
substitute, or links a foreign object. MUSL-3's manifest lists every
one. Its test compares the build's effective x86-64 inputs with the
manifest, not the tarball's file list: an override removed must not
quietly select a generic file that is itself excluded.

**`long double` beyond the math library.** `long double` is not only in
`src/math`'s `l` functions and `src/complex`'s 22 `long double` units.
Seven other units use it internally for ordinary entry points:
`src/internal/floatscan.c` (`__floatscan`, behind `strtod`, `strtof`
and `scanf`'s floating conversions), `src/stdlib/strtod.c`,
`src/stdlib/wcstod.c`, `src/locale/strtod_l.c`, `src/stdio/vfprintf.c`
and `src/stdio/vfwprintf.c` (`fmt_fp`, behind every floating `printf`
conversion) and `src/stdio/vfscanf.c`. The verified intake refuses
`long double` values (PLAN.md, *Language scope*, dated note of 21 Dec
2026). Omitting these units with the rest of the `long double` code
would remove `printf`, `scanf` and `strtod`, and with them most of
libc-test's stdio and conversion tests. The options:

* (i) omit them, and record every test that then fails to link;
* (ii) a recorded patch to these seven units that computes in `double`
  and drops only the `long double` entry points (`strtold`, `wcstold`,
  `strtold_l` and the `L` length modifier), which go with PLAN.md's
  exclusion;
* (iii) admit `long double` in the intake, which is outside milestone
  12's scope and needs a PLAN.md change.

**For Kim: (ii) is recommended.** It keeps the ordinary APIs and stays
within PLAN.md's exclusion. Like (a1) and (iii) below, it patches musl's
sources. Tests of the dropped entry points are recorded as omitted under
the `long double` exclusion.

| Source | Recommended treatment | Effect on tests |
|---|---|---|
| `src/math/x86_64/*.s` (15, `long double`, four of them placeholders) and the generic `long double` files they and the eight `long double` C overrides would otherwise leave selected | omitted, as `long double` code | libc-test's `long double` math tests omitted, recorded |
| `src/math/x86_64/{fabsl,fmodl,llrintl,lrintl,remainderl,remquol,rintl,sqrtl}.c` | omitted, as `long double` code (not substituted) | as above |
| `src/math/x86_64/{fabs,fabsf,llrint,llrintf,lrint,lrintf,sqrt,sqrtf}.c` | the generic C files in `src/math` (musl's own fallback) | see below for `lrint` and `sqrt` |
| `src/math/x86_64/{fma,fmaf}.c` | the generic files, which use `#pragma STDC FENV_ACCESS ON` and so are refused by the intake (`slice.fenv`); built by the host's gcc as foreign objects until `FENV_ACCESS` is implemented | `fma` tests foreign-backed |
| `src/string/x86_64/{memcpy,memmove,memset}.s` | the generic C files in `src/string` | see below |
| `setjmp.s`, `longjmp.s`, `sigsetjmp.s`, and the C units that use the transfer (`src/signal/siglongjmp.c`, `src/signal/sigsetjmp_tail.c`, `src/time/timer_create.c`) | foreign objects, built by the host's toolchain from musl's sources | see below |
| `restore.s`, `clone.s`, `__set_thread_area.s`, `__unmapself.s`, `syscall_cp.s`, `vfork.s` | foreign objects, as above | signal, thread and process tests foreign-backed |
| `dlsym.s`, `tlsdesc.s` (members of `libc.a` too) | foreign objects | `dlsym` tests foreign-backed |
| the top-level `ldso/` (the dynamic linker proper) and `rcrt1.o`, `Scrt1.o` | not built (3.6) | see below |
| `fenv.s` | a foreign object | 3.7 |
| `crti.s`, `crtn.s`, and all of `crt1.o` (`crt_arch.h`'s `_start` and `crt/crt1.c`'s `_start_c`) | foreign objects | every test's startup is foreign (3.7) |

Swapping the arch-specific C files for the generic ones changes which of
musl's sources are built, so the record lists every substituted file.
Whether substituting counts as "excluding" (and so needs no PLAN.md
change) is for Kim. It is marked as such in the implementing PR. The
substitutes have cases of their own:

* **`lrint` and `llrint`.** On x86-64 the generic files convert
  `rint`'s result with a C cast. For an out-of-range value
  (`llrint(0x1p63)`) the cast is undefined (C17 6.3.1.4p1). C17
  7.12.9.5p2 makes the library call's value unspecified, with a
  possible domain or range error. A test of an out-of-range value is
  therefore outside the substitute's defined domain. It is recorded as
  such, not as evidence, and the in-range tests are ordinary.
* **`sqrt` and `sqrtf`.** The generic files raise the floating-point
  status flags on purpose. A test that reads those flags is classed as
  in 3.7.
* **`memcpy`, `memmove` and `memset`.** The generic files have a
  `__GNUC__` branch (word accesses through a `__may_alias__` type and
  address arithmetic on integers) and a plain branch. The manifest
  records which branch the frontend's predefined macros select. MUSL-6
  tests aligned and unaligned copies, a copy of stored pointers
  (provenance), zero-length calls with valid pointers, and both
  directions of an overlapping `memmove` (C17 6.5p7, 7.24.1p2,
  7.24.2.1, 7.24.2.2). `CFLAGS_MEMOPS`'s flag guards against a GCC
  transformation that `lean-cc` does not make (3.2 (a)). The PR states
  whether `lean-cc` accepts it or the build leaves it out.
* **Nonlocal transfer.** `setjmp.h` declares `setjmp` with GCC's
  `returns_twice` attribute, and C17 7.13.1.1p4 and 7.13.2.1p3 restrict
  the calling context and the locals after the jump. Nothing in
  `lean-cc` honours a second return, so a `lean-cc` unit that calls
  `setjmp` is not one PLAN.md's theorem covers ("`setjmp`/`longjmp` and
  signals compile as external calls outside the theorem"). The musl
  units that use the transfer are therefore foreign (the table). The
  `setjmp`, `sigsetjmp` and `vfork` tests are built by the host's gcc
  against musl's headers and linked against the `lean-cc`-built
  library, and recorded as outside the evidence (3.7). Thread
  cancellation leaves a system call through `__cp_cancel`, and is
  treated the same.
* **The dynamic linker.** `libc.a` keeps `src/ldso`'s static stubs
  (`dlopen` and `dlsym` that fail). Tests that need a shared object to
  load are omitted. That is an omission by capability, not by source,
  so each such test is listed in the record and the list goes to Kim
  (through PLAN.md if it is not covered by the three exclusions).
  Tests of the static failure path run as ordinary tests.

**Inline assembly in headers and units.** It is not an assembly source,
and substitution does not remove it. `syscall_arch.h` carries every
system call, `atomic_arch.h` every atomic operation and barrier, and
`pthread_arch.h`'s `__get_tp` the thread pointer, which `__pthread_self`
reads in ordinary library code. `__libc_start_main.c` and
`explicit_bzero.c` each have an empty `asm` used as a barrier.
`crt_arch.h` goes with `crt1.o`, and `reloc.h` with the dynamic linker.
`bits/io.h` is reached only by programs that include `<sys/io.h>`.
`lean-cc` does not yet admit inline assembly (the `asm` unblocker,
milestone 9, issue #23). The options:

* (i) exclude the units that reach it, which is most of musl;
* (ii) wait for milestone 9's inline-assembly slice. It must cover the
  sequences and their constraints (`syscall_arch.h` binds operands to
  named registers), with PLAN.md's per-block contracts (*Inline
  assembly*);
* (iii) one foreign object, built by the host toolchain from a recorded
  patch to `src/internal` and `arch/x86_64`. The patch turns
  `syscall_arch.h`'s, `atomic_arch.h`'s and `__get_tp`'s inline
  functions into out-of-line definitions and replaces the two empty
  barriers by a call of an out-of-line no-op, which is an equally
  strong barrier for `lean-cc`. The `lean-cc`-compiled units call these
  definitions as ordinary external calls, whose contract is the
  environment's.

Either way, the boundary has three things to settle:

* **Arity.** `__syscall6` passes seven INTEGER arguments (the number
  and six operands), and `mmap` uses it. `__syscall_cp_asm`
  (`syscall_cp.s`) takes eight. The link model refuses a checked call
  to a foreign callee of more than six (`LinkError.arity`). So both
  need RC-8 (`docs/design/REAL-CODE.md`, section 6), and MUSL-4 tests a
  six-operand system call and a cancellation-point call.
* **Memory and control effects.** The wrappers pass pointers as `long`
  (`__scc`). `read` lets the environment write through such an address,
  and `mmap` returns a fresh range that musl casts back to a pointer.
  The contract must say how these meet `docs/TRUST.md`'s premises on
  foreign code's accesses, provenance and lifetimes. It must also tell
  ordinary returns from calls that create threads (`clone`), do not
  return (`exit_group`) or transfer control (`rt_sigreturn`), which are
  foreign-backed and outside the evidence.
* **Atomics.** Each atomic definition's contract gives its width,
  alignment and value effect. `a_barrier` is a compiler barrier, which
  an opaque external call already is for `lean-cc`. In a
  single-threaded test that sequential contract suffices. What another
  thread may observe is milestone 10's memory model (C17 5.1.2.4,
  7.17), and threaded tests are classed as in 3.7.

**Recommended: (ii) if milestone 9's slice covers these sequences when
the musl build is reached, else (iii).** (iii) keeps every C unit of musl
that does not use the nonlocal transfer `lean-cc`'s. Its cost is the
recorded patch. Whether that patch is acceptable is for Kim, because it
changes musl's sources.

### 3.6 The library's form

* (a) A static archive, `libc.a`, with the test programs linked
  statically. The executable's link is the checked link (3.7). The build
  is configured with `--disable-shared` and builds only `crt1.o`,
  `crti.o` and `crtn.o` of the startup objects (musl's default list also
  has `rcrt1.o` and `Scrt1.o`, which need `ldso/dlstart.c`). `src/ldso`'s
  static stubs stay in the archive, and so do the two assembly members
  `dlsym.s` and `tlsdesc.s` (3.5). The top-level `ldso/`, the dynamic
  linker proper, is not built.
* (b) A shared `libc.so` as well. Its own link must be checked (PLAN.md,
  *Testing*, item 6), and the driver's checked `-shared` link refuses what
  musl's `libc.so` rule passes: `-nostdlib`, `-Wl,-e,_dlstart`, and the
  linker options outside `sharedLdOptions`
  (`docs/design/REAL-CODE.md`, 3.6). Beyond the options, musl's rule
  links its own objects and `LIBCC` in place of gcc's startup files,
  and the checked shared path's rules on which inputs it accepts and
  how foreign ones are admitted (`Driver/Build.lean`,
  `Driver/CheckImage.lean`) do not cover them. The library is also its
  own dynamic linker, which the image check does not model.

**Recommended: (a) first.** It needs no change to the shared-object
path, and it checks every test program's link, which is what PLAN.md
asks. (b) is a later step with its own design, once the shared-object
slices allow the options, inputs and loader startup musl needs.

### 3.7 The test programs' compile and checked link

libc-test (maintained apart from musl, with no releases, so the record
pins a commit) builds its tests with the C compiler and links them
against the C library under test. Under `CC=lean-cc` each test
executable is compiled from `lean-cc` units (the test) and linked
against the `lean-cc`-built `libc.a` (3.6 (a)) and the foreign objects
of 3.5.

**The compile.** Each test unit is compiled separately (`-c`), so
choosing musl at link time does not choose musl's headers. The profile
option therefore has two roles, recorded in each unit's `lean-cc` note:

* the *implementation* role, for musl's own units, with 3.2 (a)'s and
  3.3's exemptions;
* the *application* role, for the tests, with none of them. The search
  is musl's installed `include` directory and nothing else (3.1 (a)'s
  isolation), and the checking builtins are refused (3.3).

The note also records the freestanding setting and the search, so that
a replay (`Driver/CUnit.lean`) rebuilds each unit as it was compiled.
A link that mixes the roles replays each unit with its own settings.
A unit compiled without the option has the application role's checks,
plus the host's headers. In the profile's link (below) such a unit is
refused.

**The link is not one the driver checks today.** A hosted link with
`-static` is not checked: `uncheckedReason` (`Driver/Build.lean`)
exempts it, and `-fvcc-require-image-check` refuses it. The checked
static link, `-nostdlib`, is the freestanding one. It links the driver's
own `_start`, requires a checked `int main(void)`, and checks that
startup's call and return. musl's `crt1.o` has a `_start` of its own,
which calls `__libc_start_main` with `argc`, `argv` and `main`,
initialises TLS and the library, and leaves through `exit`. Adding it
to the freestanding link would give two `_start`s, and keeping only
the driver's would skip musl's initialisation. So MUSL-6 adds a third
checked link mode, the profile's static link. It has no driver
startup and no default libraries. Its inputs are musl's `crt1.o`,
`crti.o` and `crtn.o`, the `lean-cc` units, the `lean-cc`-built
`libc.a` and the recorded foreign objects. The pre-scan, the staging
and the publication (`docs/DRIVER.md`, *The check after the link*)
treat it alike. The image check reads it with musl's startup as a
recorded foreign entry, including the hidden weak boundary symbols
`__libc_start_main.c` uses (`__init_array_start` and the like), whose
binding the check must model. C17 5.1.2.2.1 and 5.1.2.2.3 are the
hosted startup and termination this replaces.

**No glibc in the image.** The rule is over the link map's
contributing inputs, not over pathnames: every contributing object and
every selected archive member, startup objects included, is a
`lean-cc` unit (by its note) or one of the recorded foreign objects. An
archive is not trusted because some of its members are noted. The image
is static, with no `PT_INTERP` and no `DT_NEEDED`. The driver has no
such check today: it links foreign objects as foreign code, whatever
they are. The check is for ordinary build mistakes (a stray host
object), not a defence against hostile inputs.

**What libc-test's results show.** Each test's record has three
independent fields:

1. whether its image was checked (it must be, in the profile's link);
2. which foreign code it reaches beyond the startup. `crt1.o`'s startup
   and 3.5's always-linked objects are recorded once for the whole run,
   not per test, as the environment every test has;
3. whether it exercises a feature outside the semantics: `setjmp`,
   signals, the floating-point environment's flags or modes, threads
   beyond milestone 10's entry, or a value outside a substitute's
   domain (3.5).

A pass is evidence for `lean-cc` when field 1 holds, field 2 is empty
and field 3 is not set. A pass with field 2 or field 3 set is recorded
as foreign-backed or outside the evidence, and both may apply at once.
The record lists every test of the pinned suite, run or not. For a
test that did not run it gives the exclusion or omission that covers
it (3.5).

**The floating-environment tests** (`docs/design/REAL-CODE.md`, 4.1).
A test that only reads the default rounding mode is an ordinary
`lean-cc` test. A test that reads the status flags (`fetestexcept`,
C17 7.6.2.5), sets another rounding mode, or uses
`#pragma STDC FENV_ACCESS ON` (7.6.1, 7.6.3) is refused by `lean-cc`'s
intake when it is under the pragma. Without the pragma, it enters
compiled library code under a non-default mode, which
`docs/PROFILE.md`'s premise keeps out of the theorem. Such a test is
built by the host's gcc, with the application role's headers, and
linked through the profile's checked link as a foreign object. Its
result is recorded with field 3 set: it shows that the
`lean-cc`-built library links and runs with it, and is not evidence for
`lean-cc`. No test is excluded, so no PLAN.md change is needed.

## 4. Prerequisites outside the profile

| Need | Where it is fixed |
|---|---|
| `weak` and `alias` intake and checked linking, with the static archive's rules (3.4) | the `attributes` unblocker, milestone 4 |
| checked calls out to foreign callees of seven or eight INTEGER arguments (`__syscall6`'s outlined form, `__syscall_cp_asm`, 3.5) | RC-8 (`docs/design/REAL-CODE.md`, section 6; decision 50's C3) |
| the other lanes musl's units reach: `aggregates`, `volatile`, `fn-ptr`, `enums-abi`, `abi-domain`, `varargs-defs` (`printf`'s family, the variadic `__clone` declaration), `floats` (the math substitutes), `provenance`, `jumps`, `complex`, `vla`, `tls`, and the pointer-conversion checks of issue #361 | their unblockers (`docs/design/REAL-CODE.md`, 3.6 and 5.1). The survey records only each unit's first refusal, so MUSL-3's manifest is re-surveyed against the selected units once these lift, and a decision-72 guard that is narrowed gets REAL-CODE.md's defined-case and remaining-refusal tests |
| `-ffreestanding`, `-nostdinc` | a lean-c-frontend request (3.1 (a)) |
| musl's eight `-Werror=` names | lean-c-frontend#473 (D2 (a)), through `--capabilities` |
| `-frounding-math` | refused by design. musl is built without it, and the floating-environment tests are as in 3.7 |
| threads | milestone 10 and #371 for coverage (`docs/design/REAL-CODE.md`, 4.4) |
| inline assembly (`syscall_arch.h`, `atomic_arch.h`, `pthread_arch.h`'s `__get_tp`, the two empty barriers; 3.5) | the `asm` unblocker, milestone 9 (3.5 (ii)), or the foreign object of 3.5 (iii) |

## 5. Pull requests

Each is about a day's review or less. None is opened by this document.

1. **MUSL-1: the profile option, design only.** A `docs/DRIVER.md`
   section naming the option and its two roles (3.7). For the
   implementation role it states what changes: the three hidden-library
   checks for its own units, in the static link only, and the foreign
   symbols the manifest lists (3.2 (a)); the reserved and library names
   it may define (3.3); the inventory of kept builtin nodes, builtins
   that become calls, and checking builtins (3.3). For the application
   role it states the header search and the checking-builtin refusal.
   For both it states what the unit note records and how a separate
   compile and a replay keep the role.
2. **MUSL-2: the frontend requests.** File the freestanding and
   `-nostdinc` request (3.1 (a)) with lean-c-frontend, and add it to the
   pin queue.
3. **MUSL-3: the excluded-sources manifest.** A checked-in list of
   musl 1.2.5's omitted, substituted, patched and foreign sources (3.5)
   and the foreign objects' symbols (3.2 (a)). Its test compares the
   effective x86-64 static build inputs, after musl's override
   selection, with the manifest's dispositions. It includes a case where
   removing an override would select an excluded generic file, and a
   case of a unit that reaches inline assembly through a header. The
   manifest shares RC-5's source pin. It does not filter RC-5's survey
   row, which keeps surveying the gcc-configured sources as they are.
4. **MUSL-4: the syscall and atomic foreign object** (3.5 (iii)). Only
   if milestone 9's slice does not cover the chosen source paths: the
   sequences, their register constraints and contracts, and the other
   assembly sites. It comes after Kim rules on patching musl's
   internal headers, and after RC-8. It holds the patch, its build with
   the host toolchain, and its recorded interface with each call's
   contract class (3.5). Its tests cover a six-operand system call
   (`mmap`), one that writes through its buffer (`read`), and a
   cancellation-point call.
5. **MUSL-5: the driver option** (MUSL-1's rule). Its tests:
   * an implementation-role unit whose hidden declaration and emitted
     hidden symbol of a library name are admitted, and the same unit
     refused in the application role;
   * a replay that keeps the role;
   * a separate archive link with a listed foreign reference admitted
     and an unlisted one refused;
   * the checking-builtin refusal (3.3).
6. **MUSL-6: the profile's checked static link** (3.6 (a), 3.7): musl's
   startup objects, no driver startup or default libraries, and the
   no-glibc rule over the map's contributing inputs. The positive test
   links a small program against a `lean-cc`-built subset of musl and
   shows that the expected archive member was selected and the image
   check ran. The negative test adds an unlisted startup object or
   archive member and is refused before anything is published. It also
   has 3.5's memory-function tests.
7. **MUSL-7: libc-test under the profile.** The pinned commit, the run,
   and the per-test record (3.7). It is checked against the pinned
   suite's inventory: every required test built, linked with the check
   and passed, and every other test has its disposition.

MUSL-5 and later wait for the `attributes` unblocker and for the
frontend's freestanding support. MUSL-4 also waits for RC-8, and MUSL-6
for Kim's rulings on the patches (3.2 (a1), 3.5 (ii) and (iii)). MUSL-1
to MUSL-3 wait for nothing.

## 6. What this document does not decide

For Kim:

* whether substituting musl's generic C files counts as excluding the
  arch-specific ones (3.5), through PLAN.md if needed;
* whether the recorded patches to musl are acceptable: the `.hidden`
  removal (3.2 (a1)), the `double` computation in the seven mixed
  `long double` units (3.5 (ii)), and the outlined inline assembly
  (3.5 (iii));
* the omission of the tests that need a shared object to load (3.5), if
  it is not covered by PLAN.md's three exclusions.

Not decided here:

* a shared `libc.so` (3.6 (b)), which is a later design.
