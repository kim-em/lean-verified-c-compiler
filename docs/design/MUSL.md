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
(`docs/design/REAL-CODE.md`, section 6) will pin the same tarball for the
tracker's survey row.

## 1. What PLAN.md asks

* *Testing*, item 3: "musl libc, with the test programs linked against
  the musl `lean-cc` built. Its `long double` code, assembly sources and
  nonlocal control transfer are excluded, and the exclusions are
  recorded." Each real program must also say which objects `lean-cc`
  produced, which tests ran and which exclusions apply.
* *Milestones*, item 12: "building musl through `lean-cc` and running
  libc-test".
* *Testing*, item 6: every compiled program's linked image is checked
  against the program the theorem describes, as part of the delivery
  path (so 3.7's interim structural verdict does not meet it). A test program linked against a
  `lean-cc`-built musl is such a program, and so is a shared `libc.so`
  if one is built.

So the deliverable is a musl built with `CC=lean-cc` (minus the three
recorded exclusions), and libc-test's programs, compiled by `lean-cc`
(apart from the gcc-built objects Q7 proposes) and linked against it, with each link checked. The in-scope tests must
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
defines no glibc-style `__*_chk` fortification function (it does export
`__stack_chk_fail`, which is not one).

**Names `lean-cc` treats as the library's.** At least 659 of the 1,647
exports are names `ImageCheck.libraryName` recognises, counting its
`reservedName`, `libraryNames` and `mathNames` parts only (not
`Ast.libcBuiltinNames`, so this is a lower bound). Of the 379 names in
`libraryNames`, 271 are musl exports. Most of the others are the
`atomic_*` names (generic functions and macros that C17 7.17.1p6 does
not require to be external symbols, the four `atomic_flag_*` functions
of 7.17.8.1–2, which are ordinary functions, and the two fences of 7.17.4, which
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
directory's file in place of the generic file of the same base name
in its parent source directory only (`src/thread/x86_64/clone.s`
replaces `src/thread/clone.c`; `src/linux/clone.c` still contributes).
Under `src/*/x86_64/` there are 30 assembly sources:

| Directory | Files | What they are |
|---|---|---|
| `src/math/x86_64` | 15 (`__invtrigl.s`, `acosl.s`, …, `truncl.s`) | all `long double` functions; four are placeholders that only keep the generic C file out: `__invtrigl.s` is empty, and `ceill.s`, `expm1l.s` and `truncl.s` hold one comment each (their functions are in `floorl.s` and `exp2l.s`) |
| `src/string/x86_64` | 3 (`memcpy.s`, `memmove.s`, `memset.s`) | have generic C files in `src/string` |
| `src/setjmp/x86_64` | 2 (`setjmp.s`, `longjmp.s`) | nonlocal control transfer |
| `src/signal/x86_64` | 2 (`sigsetjmp.s`, `restore.s`) | nonlocal control transfer; the signal return trampoline |
| `src/thread/x86_64` | 4 (`__set_thread_area.s`, `__unmapself.s`, `clone.s`, `syscall_cp.s`) | thread start, teardown (`__unmapself.s` unmaps the stack and exits) and cancellation points |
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
`arch/x86_64/bits/io.h` (port I/O) is a sixth. Two generic C units
under `src/` have assembly of their own (the shared build's
`ldso/dlstart.c` and `ldso/dynlink.c` do too, but the static profile
does not build them, 3.6): `src/env/__libc_start_main.c` (a compiler
barrier) and `src/string/explicit_bzero.c` (a memory barrier). The C
system call wrappers' direct path is `syscall_arch.h`'s inline
functions; a cancellation point (`read`) goes through `__syscall_cp`,
which reaches `__syscall_cp_asm` only when `pthread_cancel.o` is
selected, and otherwise the weak `sccp` fallback's direct system call
(3.4).
`syscall_cp.s`, `vfork.s`, `clone.s` (`clone` and `exit`),
`__unmapself.s` (`munmap` and `exit`), `restore.s` (`rt_sigreturn`) and
`__set_thread_area.s` issue `syscall` themselves. The plan's survey,
replayed past `hidden`, counts 478 units with a diagnostic mapped to
`asm` at their first refusing stage. That class covers explicit
register variables and the inline assembly refused there, as well as
system calls; a construct the frontend refuses earlier (an x87
constraint) is in its `frontend` row, and O3 is the broader source
census (`docs/design/REAL-CODE.md`, 3.6).

**Build flags** (the ones this design depends on, not the full list).
`configure`'s `tryflag` puts into `CFLAGS_C99FSE` `-std=c99`,
`-nostdinc`, `-ffreestanding` (or, failing that, `-fno-builtin`),
`-fexcess-precision=standard`, `-frounding-math`,
`-fno-strict-aliasing` and `-Wa,--noexecstack`, each where the compiler
accepts it. `CFLAGS_MEMOPS` gets `-fno-tree-loop-distribute-patterns`,
for `memcpy`, `memmove`, `memcmp` and `memset` only (their `.o` and
`.lo` objects): it disables GCC's loop-distribution pass that can
turn their loops into calls of the memory routines, which musl's
`configure` (`:402–406`) leaves open as possibly insufficient. Into `CFLAGS_AUTO` it puts eight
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
  `__STDC_HOSTED__` (GCC-driven hosted preprocessing with system search enabled,
  including the driver's ordinary `-E`, which runs `gcc -E` with the driver's dialect, profile macros and user flags (`hostCpp`),
  also preincludes `stdc-predef.h`; the frontend's elaboration never
  does), and an option that stops searching the system
  include directories. The driver maps `-ffreestanding` and `-nostdinc`
  onto them and stops refusing them. `-nostdinc` alone does not isolate
  the search: `CPATH` and `C_INCLUDE_PATH` add directories, so the
  profile also fixes the search to musl's own, in the pinned Makefile's
  `CFLAGS_ALL` order: `arch/x86_64`, `arch/generic`, `obj/src/internal`
  (the generated `version.h`), `src/include` (whose wrappers of public
  headers add the hidden declarations, so it must come before
  `include`), `src/internal`, `obj/include` and `include`. Those
  variables are refused or cleared, and the checked compile and the
  recorded replay (`Driver/CUnit.lean`) use the same ordered search.
  Fixing the search is not enough either: the driver accepts `-include`
  into its pre-includes (`Driver/Frontend.lean:395`) and `hostCpp`
  forwards user preprocessing flags, so `CPPFLAGS=-include
  /usr/include/linux/version.h` reads a host header even under
  `-ffreestanding -nostdinc` (an absolute `#include` likewise). The
  rule is therefore over the headers actually read: on compile, replay
  and `-E`, a dependency trace of every header read, forced and
  absolute ones included, must lie under the approved roots, or the
  profile refuses the compile. The two include forms search differently
  (6.10.2p2–p3 leave the quoted search implementation-defined and
  retry it as a `<...>` include if it fails; GCC searches the including
  file's own directory first), but the rule is over where
  each header resolves, whatever the form: the approved resolved roots
  are fixed per role. For the implementation role they are the ordered
  search above and musl's `src`, `crt` and public `include` trees (so
  `src/include/features.h`'s `"../../include/features.h"`, `:4`, and
  the same pattern in the `errno.h`, `stdio.h` and `string.h` wrappers,
  pass); for the application role, the installed musl headers, libc-test's
  `src` tree and its generated `options.h` directory (3.7); so `mallocng/malloc.c`'s `"meta.h"` and its `"glue.h"`
  (`malloc.c:8`, `meta.h:7`), `src/math/x86_64/fma.c`'s `"../fma.c"`
  (`:21`) and libc-test's `math/cosf.c` reading `"sanity/cosf.h"`
  (`:7`) pass, and a header that resolves outside the role's roots, by
  either form, is refused.
  Compile, replay and `-E` apply the same rule.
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
3. the image check, on a name of such a spelling that a checked unit
   replays as hidden, by a definition or a reference, whether or not
   the image defines it, since the test precedes both definition
   lookups (`hiddenCallTarget`).

The reason is the calls GCC makes on its own. GCC can emit a call to
such a name with a default-visibility undefined symbol, and in a PIE
GNU ld then localises a hidden definition (`docs/design/LINKING.md`;
`docs/COMPLETENESS.md`, *Refused: hidden visibility on a library or
reserved name*). musl hides many such names (its internal
`__`-prefixed helpers are reserved names), and with `hidden` left in
place 1,068 of the survey's units stop at the driver's visibility checks
(`driver.hidden-library` and `driver.visibility` together; the survey
does not split them).

Three further rules apply to every hidden symbol, library name or not,
within each rule's scope (the source gates concern referenced external
entities; the image check reads the nonlocal emitted symbols,
`CUnit.unitOfObj`), and they test different things:

* the resolver's premise `C.Linked.ResolveOK.visDef`
  (`Linked.visOK`, `VerifiedCCSpec/C/LinkAttrs.lean`) requires that an
  external symbol a unit gives a non-default visibility and itself
  refers to (its live uses and typed initialisers) is defined by a
  unit, so a checked `pthread_create.c` calling the foreign `__clone`
  fails it whatever the other checks say;
* the source link's premise `C.Linked.WF.visDef`
  (`VerifiedCCSpec/C/Program.lean`, decided by `CLinkCheck.visDefB`)
  requires that a hidden declaration a checked unit *uses* is defined by
  a checked unit. It checks that such a definition exists, weak ones
  included, not which definition the link selects, so a foreign strong
  definition that wins over a checked weak one passes it and only the
  image check sees the winner;
* the image check (`ImageCheck.visProblems`) reads the hidden symbols a
  checked unit *emits* (its object's nonlocal hidden symbols,
  `CUnit.unitOfObj`), definitions and references alike, not its
  declarations. For each, in order: a library name is refused
  (`hiddenCallTarget`, which the implementation role lifts). Then, if
  the image has a global definition of it, a weak winner is refused
  (`hiddenUndefined`), and so is a name with no strong hidden definition
  in a checked unit (`hiddenByReference`). Otherwise the
  global winner's visibility must be the one the units give it. If it
  has only a local one, a shared object refuses it at once
  (`hiddenLocalized`); in an executable it must be the localised
  candidate of a strong checked hidden definition (else
  `hiddenByReference` or `hiddenLocalUnwitnessed`), with hidden or
  default visibility (a protected or internal one gets `visibility`).
  In a static executable a local definition can still be found (the
  check reads `definedSymbols`, locals included), but none can be
  accepted as a localised candidate (`rawSymbols` keeps no locals
  there), so a static image whose only definition of a replayed
  strong hidden name is local gets `hiddenLocalUnwitnessed`. If it has none,
  `hiddenUndefined`. GNU ld keeps a hidden C definition global in the
  static non-PIE links measured (the comment on `visProblems`), so the
  profile's link takes the global branch for those; MUSL-6's cases
  confirm that for the profile's link rather than assume it. The
  script-provided init and fini bounds are the exception: they are
  `LOCAL DEFAULT NOTYPE` in a GNU-linked static executable
  (`functional/argv.exe`), so a retained hidden reference to one gets
  `hiddenByReference` after the implementation-role exemption (the
  reserved name trips `hiddenCallTarget` first), since no checked unit defines it, and a retained
  hidden unresolved `_DYNAMIC` reference gets `hiddenUndefined` after
  the implementation-role exemption (K11).

So the checks answer separately for a hidden symbol a foreign
object defines, as three visibility predicates. `ResolveOK.visDef`
fails when a checked unit refers to it and no checked source unit
defines it (the foreign `__clone` has an ELF definition, and it still
fails). `WF.visDef` fails when a checked unit uses it and no
checked unit defines it; a checked weak definition, even one a foreign
strong definition overrides, satisfies it. The image check fails when a
checked unit emits it (a reference counts, which a call makes) and no
checked unit has a strong hidden definition. Three source
stages are distinct. `CLinkCheck.visDefB` decides `WF.visDef` of the
original units, where `funDefs` needs a body under the symbol, so a
weak alias without one does not count. `ResolveOK.visDef` (`anyDef`)
counts an alias. `WF.visDef` of the resolved units, which the
attributed semantics runs, cannot fail on a hidden declaration, since
non-plain resolution clears the attributes of every entry `WF.visDef` reads
(`resolveGlobal`, `resolveFun`, `attrs := {}`; `resolveShared` keeps a
shared function name's, which `WF.visDef` does not read). So with a checked weak definition that has
a body and a selected foreign strong one, the three visibility
predicates pass (the full original-unit `WF` still rejects the weak
attribute through `noFunAttrs`, 3.7 and section 8.1) and the image
check refuses; with only a checked weak *alias*
(`__syscall_cp_c`, of `sccp`), `ResolveOK.visDef` passes and `visDefB`
on the original units fails. MUSL-6 has a case for each, asserting the
three source verdicts and the image check's separately. A hidden declaration a unit only includes fails none of the source-link
visibility predicates (an explicitly hidden reserved one still gets the
compile-stage `driver.hidden-library` first). The ones checked units call: `__clone`, `__set_thread_area`,
`__unmapself` (hidden by its declaration in `pthread_impl.h`; the `.s`
file has no `.hidden`), `__syscall_cp_asm`, `__fesetround` and others.
`__restore_rt` is not called but referred to: `sigaction.c` takes its
address and gives it to the kernel as the restorer, so it is an address
reference followed by a kernel transfer, and is in O1 too. A foreign reference to a checked strong
hidden definition needs no visibility patch once the implementation-role exemption applies (without it the reserved name trips `hiddenCallTarget`; `vfork.s` jumping to `__syscall_ret`,
`syscall_cp.s` to `__cancel`): foreign references are not among the
checked units' hidden names. A checked *weak* hidden winner fails the
image check: `__dlsym`, which `dlsym.s` tail-jumps to, is the static stub's
weak alias (K5). A symbol's visibility can come from several places: a
`.hidden` directive, a `hidden` declaration in `src/internal`, or one in
the C file that uses it (`pthread_cancel.c` for `__syscall_cp_asm` and
the `__cp_*` labels, `fesetround.c` for `__fesetround`), or its
definition (`sigsetjmp_tail.c`). The set is inventory O1 of MUSL-3
(section 7), not a list here.

The image check's rule also rejects musl's own `lean-cc` objects. It
demands a checked definition that is strong and hidden in its unit, but
a minimal static program selects musl's hidden *weak* definitions of
`__init_tls` and `__libc_start_init`, and `__syscall_cp_c` has only a
weak one unless `pthread_cancel.o` is selected. The library-name
exemption does not lift this, so the minimal program still gets
`hiddenUndefined`; the acceptance rule for a selected checked weak
winner is MUSL-1's to design and MUSL-6's to implement (K5 in
section 7). The same winners fail earlier, at the original-unit source
check: `__init_tls` and `__libc_start_init` (startup), and
`__funcs_on_exit` and `__libc_exit_fini` (exit), are called through
hidden declarations and supplied by weak aliases whose bodies are under
the targets' names (`static_init_tls`, `libc_start_init`, `dummy`,
`libc_exit_fini`), and so is `__init_ssp` when its fallback wins. So
`visDefB` refuses them even after Q6 widens `AliasOK` and the image
check accepts the selected weak winner, and K2's foreign-crossing patch
does not reach these checked-to-checked aliases. K5 therefore owns both
stages: MUSL-1 designs, and MUSL-6 implements, acceptance of a live
hidden alias by the original-unit rule (counting an alias as `anyDef`
does, a TRUSTED change to `WF.visDef`) or a recorded source disposition,
and MUSL-6 tests a minimal static program whose live hidden aliases
pass the three source verdicts and the image check. A third gate
follows: the driver builds the foreign interface from the original
units (`Open.extNamesOf`, `Open.objsOf` and `ImageCheck.protosOf` read
`funDefs` and `objDefs`), so a live alias whose body is under its
target's name (`__init_tls`, `__libc_start_init`, the weak
`__syscall_cp_c`, the checked `dlopen` stub) still looks foreign, and
`declsFit` then wants its address in foreign text although the winner
is checked code. The object side has the opposite baseline: an object
alias has definition status and already counts in `objDefs`, so the
original interface leaves a checked object alias winner out correctly
and also leaves it out, wrongly, when a recorded foreign strong
definition wins (`fork.c`'s `__atexit_lockptr`). K5 also owns a
winner-aware construction of the function and object interfaces
(`objsOf` and, for incomplete declarations, `objAlignsOf`) and the
prototypes. MUSL-6 asserts, for functions, that a checked alias winner
is absent from the foreign interface and present when a foreign
override wins; and, for objects, that a foreign override's object is
present with its size, alignment and foreign placement, since an
absence-only fixture passes with the original construction.

The pre-intake visibility refusal comes before all of these. `Driver.VisAttr.asmLabels`
counts an explicit register variable (`register long r10
__asm__("r10")`, `syscall_arch.h`) as an assembler label. A unit that
has one and also has hidden declarations gets `driver.visibility`
before any hidden-library exemption applies, whatever milestone 9
admits (K4), unless a pending placement, query or noreturn rejection
(`pa`) skips the visibility scan. Such a unit does not necessarily get
`pa`'s rejection first: the hidden-library refusal is reached before
`pa` is appended to the intake result, so lifting it changes which
diagnostic that unit gets, and MUSL-5 asserts the diagnostic for a unit
with a pending `pa` entry, a register variable and a hidden reserved
declaration: `driver.hidden-library` without the implementation-role
exemption, and the pending entry's own rejection with it (the
visibility scan is skipped when `pa` is nonempty,
`Driver/Frontend.lean:1141`), never `driver.visibility`.

* (a) Keep the three checks for programs, and give the musl build a
  profile in which they do not apply to the library's own units. Such
  a unit is selected by a driver option, not by its name, and its
  `lean-cc` note records the role. The exemption holds only in the
  profile's static non-PIE link (3.6 (a)), linked by GNU ld (the
  profile refuses `-fuse-ld=lld`, since lld localises hidden
  definitions even in a static link: `ImageCheck.visProblems`). There
  the PIE localisation behind the rule does not arise. A driver `-r`
  of an implementation-role object is refused at once. A final link
  that receives one already combined by a direct `ld -r` reads the
  role from the note it still carries, and every link but the
  profile's refuses it, including those that are otherwise unchecked
  (`-static`). It is justified for `lean-cc`'s
  objects only if `lean-cc`'s back end emits no library call of its
  own. A search of `VerifiedCC/`'s production code (tests aside) for the
  strings `"memcpy"` and `"memset"` finds them only in `ImageCheck`'s
  name lists, and the
  implementing PR must establish this for every library name. The
  exemption is from the three library-name checks, for every
  implementation-role unit, whether or not the symbol crosses into a
  foreign object (`__init_libc`, hidden and reserved, is defined and
  used by checked units only). The `.s` objects' references are
  explicit in musl's sources. The gcc-built C objects' (Q7) are
  inventoried from their output, compiler-generated references
  included (O1).
  The two hidden-definition rules are separate: they still refuse the
  foreign definitions of O1's crossing symbols, and the image check
  still validates each selected definition. So (a)
  also needs one of:
  * (a1) a recorded patch to musl that drops hidden visibility, at
    every site O1 finds, for the O1 entries whose disposition is the
    visibility change, so they are default-visibility symbols on both
    sides. Each O1 entry has one disposition: the patch (a checked
    reference to a foreign hidden definition, `__clone`); nothing (a
    foreign reference to a checked strong definition, `vfork.s` to
    `__syscall_ret`); or K5 (a checked weak winner, `dlsym.s` to
    `__dlsym`, whose stock hidden visibility stays). MUSL-3 checks the
    original sites against O1 and, separately, each entry's visibility
    after the patch against its disposition. In a static executable
    this changes nothing at run time;
  * (a2) a change to both source premises (`ResolveOK.visDef` and
    `WF.visDef`) and to the image check that admits a hidden definition
    from a recorded foreign object, with the resolver's verdict tested
    separately from the WF and image verdicts. That changes a
    trusted premise, so it is a TRUSTED PR and its statement waits for
    Kim.
* (b) Build musl with `hidden` defined away, as the survey's scratch copy
  did. The symbols whose visibility comes from the macro become default
  and exported. That changes musl's ABI (most of the 339 hidden
  definitions in `libc.a`'s members, interposable in a shared build),
  and it is not musl's own source. The assembly sources' literal
  `.hidden` directives are unaffected: `vfork.s`'s `.hidden
  __syscall_ret` can still make the checked, now default-visible
  definition hidden in the final ELF, a final-visibility mismatch on a
  checked definition (`visibility` in `visProblems`).

**Recommended: (a) with (a1)**, restated as a precise rule in MUSL-1.
(a1) is the smaller change and touches no trusted premise. Like 3.5
(A3), it is a patch to musl's sources, which needs Kim's ruling.

### 3.3 Definitions of library and reserved names

musl defines the names `lean-cc`'s semantics treats as the
environment's. A call to a function no unit defines is an external call
whose contract the environment supplies (`docs/C-SEMANTICS.md`,
*External contracts*; `docs/TRUST.md`). Once musl is compiled by
`lean-cc`, `memcpy`, `malloc` and the rest are compiled units'
functions. What a call means then depends on the definition the link
selects, not on the name. C17 6.9p5 requires exactly one external
definition of an identifier declared with external linkage that is
used in an expression (other than in the operand of a `sizeof` or
`_Alignof` whose result is an integer constant), and at most one
otherwise.
Archive member selection and weak resolution are GNU and ELF rules:

* a `lean-cc` definition: an ordinary call of compiled code;
* a recorded foreign definition (`fegetround`, from `fenv.s`, 3.5): an
  external call, with the contract the manifest records for it;
* no definition, or only an unresolved weak reference: the link's existing rules
  (an undefined reference fails the link; an unresolved weak reference
  follows `docs/C-SEMANTICS.md`'s weak rules).

Four things follow, and the implementing PRs must settle each.

1. **Builtins and the library function.** The frontend gives
   `__builtin_memcpy` a node of its own (`Builtin.memcpy`, rule
   `Red.memcpy` for a positive size, `Red.memcpyZero`, which validates
   both operands without accessing bytes, for zero). An admitted one, whose size is a supported literal
   or `sizeof` form between 0 and 4096, whose value is discarded and
   whose pointer operands meet the slice's operand condition (a bare
   `void *` destination does not) (the intake refuses the others,
   `docs/C-SEMANTICS.md`), is lowered inline as a `copy` of that size
   (`VerifiedCC/Compile/Lower.lean`), never as a call. The other string and memory builtins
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
   (decision 72). So, for executions that meet the theorem's premises,
   `lean-cc`'s theorem shows that the image refines musl's checked C
   units, on condition that the foreign objects meet their recorded
   contracts. It is not evidence
   that musl meets C17's library clauses. A libc-test pass is evidence
   for the behaviour that test exercises, classed as in 3.7. A unit
   with a construct the semantics does not cover is refused at intake,
   like any other unit. An undefined expression in library code
   reached through a call (`1 / x` with `x` zero, 6.5.5p5) is not, and the theorem says
   nothing about it.
3. **Reserved names.** C17 7.1.3p1 reserves identifiers by context:
   those beginning with `__` or `_` and a capital for every use,
   other identifiers beginning with `_` at file scope in the ordinary
   and tag name spaces, the identifiers with external linkage that the
   future library directions (7.31) name (always), and their macro
   names (when an associated header is included), the
   library's external names for external linkage (and `errno`, a macro
   that a program may not define as an identifier, internal linkage
   included, 7.5p2), and a
   header's macros, and its file-scope identifiers both as macro names
   and as file-scope identifiers in the same name space, when that
   header is included. Separately, 7.1.2p4 forbids having a keyword defined as
   a macro name when a standard header is included or one of its
   macros expands. 7.1.4p2 lets a program declare
   and use a library function without its header, where the declaration
   needs no type the header defines. Outside that permission, 7.1.3p2
   makes it undefined for a program to declare or define a reserved
   identifier in a reserved context. The implementation may, and musl is part of the
   implementation. No `lean-cc` check needs an exemption for this: the
   driver's `Names.nameOk` (`VerifiedCCSpec/Frontend/Names.lean`)
   already accepts `memcpy`, `malloc` and musl's `__` names, and
   reserves only `_GLOBAL_OFFSET_TABLE_` and its own `__vcc_` names,
   which musl does not use. The profile changes nothing here.
4. **The checking builtins.** The frontend turns
   `__builtin___memcpy_chk` into a call of `__memcpy_chk`
   (`docs/C-SEMANTICS.md`, *Object sizes, overflow predicates and the checking functions*), and musl exports no
   `__*_chk` function. GCC with glibc's headers emits such calls when
   glibc's fortification is active (`_FORTIFY_SOURCE` with
   optimisation) and the compiler leaves the check in place. musl 1.2.5's headers do not implement it (no
   header under `include/` mentions it), so they introduce no such call.
   One appears only if a test's source calls the builtin, or names
   `__memcpy_chk` itself. A retained strong reference with no selected
   definition then fails the musl-only link, which is the link's
   ordinary rule and needs nothing new (an unused declaration makes no
   reference, and a weak one may stay unresolved). Recommended: also refuse the checking builtins when a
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

**An alias of a static target.** The merged semantics admits an alias
only of a target with external linkage when the alias is kept (`Linked.AliasOK`; a dropped weak alias, such as `_init` when `crti.o` wins, skips the kept-target conditions but still needs external linkage and no section attribute). musl aliases
static functions and objects. A dropped alias still meets
`ResolveOK.weakProto`: the dropped definition must be prototyped, and
`exit.c`'s `weak_alias(dummy, _fini)` inherits `static void dummy()`'s
unprototyped type (C17 6.7.6.3p14), so when `crti.o` overrides `_fini`
the resolver rejects the link although `AliasOK` passes. The same holds
for `exit.c`'s `__stdio_exit` when `__stdio_exit.o` wins,
`pthread_create.c`'s `__pthread_tsd_run_dtors` when
`pthread_key_create.o` wins, and `pthread_testcancel.c`'s `__testcancel`
when `pthread_cancel.o` is selected too. Before that, the intake
refuses each of these units in every link, dropped or kept:
`checkFunction` runs on every function the unit defines, aliases
included (`VerifiedCCSpec/Frontend/Slice.lean:4560`), and refuses an
external one without a prototype (`slice.function`, `:2901–2903`). So
MUSL-3 records a prototype patch (`dummy(void)`) for each as the route;
a reviewed resolution change would also need the `functions`
unblocker to admit external unprototyped definitions (section 4). O5
checks the intake verdict and `weakProto` on the selected links, with `_init`, whose target
is `dummy(void)`, as the control. A foreign *weak* winner over a checked
weak definition is refused too: the gcc-built `timer_create.o` (Q7)
defines a weak `__pthread_tsd_run_dtors` and pulls in
`pthread_create.o`, which defines the same weak alias, so a link that
extracts `timer_create.o` first and never `pthread_key_create.o` can
select the foreign one, and `ImageCheck.weakTies` refuses it, since
`modelWith` places the foreign component after every checked unit. K5
and O5 give foreign weak winners a disposition. A recorded member
order is one only if it enforces a checked winner: the profile's link
must then refuse an image whose winner is foreign, since `modelWith`
still appends the foreign component and `weakTies` still refuses it
(`ImageCheck.lean:1241`). Accepting a foreign winner needs a reviewed
resolution rule that gives the source and image models the actual
winner. MUSL-6 tests the selected foreign
and checked outcomes, asserting the source resolution and the image
verdict separately: the checked winner accepted, and the foreign
winner refused by `weakTies` under a recorded member order, or accepted
with the actual winner in both models under a reviewed resolution rule; the same check applies to `mremap.o`'s weak
`__vm_wait` against `mmap.o` and `munmap.o` if O8's route makes
`mremap.o` foreign. A name whose winner changes between supported links
needs one visibility disposition for the one archive member:
`timer_create.o` and `pthread_create.o` both define and refer to the
hidden weak `__pthread_tsd_run_dtors`, so with the foreign winner a
checked caller needs Q2's patch, while with the checked winner a
foreign caller reaches a checked weak definition (K5). When any
supported link needs the patch for a name, it applies build-wide to
that member (or the profile builds separate archive variants, each
recorded), K5 still checks the winner of each link independently, and
MUSL-6 asserts the post-patch visibility in both links. That route also leaves two callable names at one
address: musl aliases `mremap` to `__mremap` (the same section and
value in the object), the allocator calls `__mremap` and an application
`mremap`, and `ImageCheck.boundaryProblemsWith` refuses the image since
`X64.Boundary.extInj` requires distinct addresses for distinct foreign
call names; Q2's patch and the weak-tie rule leave that gate. K5 and O5
give the route a disposition (a checked definition, a separately
addressed ABI wrapper, or a reviewed rule that makes the two names one
boundary entity), tested by a link that retains references under both
spellings, asserting that the image check accepts it and that a call
through each name reaches the one underlying operation; on the routes
that keep GNU alias identity (a checked definition, or one boundary
entity) `&mremap == &__mremap` is also asserted, while on the wrapper
route the two addresses differ and only the calls are compared
(6.5.9p6); the stock image refused by `boundaryProblemsWith` is the
control. Every program's startup and exit take
some of them: startup's `__init_tls` and `__libc_start_init`
(`__init_tls.c`, `__libc_start_main.c`) and exit's `__stdio_exit`
(the weak fallback, kept when no stdio member supplies the strong
one). The
units also declare weak aliases `_init` and `_fini`, which the profile's
`crti.o` overrides with strong definitions, so a link drops them. Others depend on which archive members are selected:
`__syscall_cp_c`, an alias of the static `sccp`, the static `dlopen`
and `__dlsym` stubs, and `fork.c`'s objects. So the `attributes` unblocker, as merged, does not cover them.
The options:

* (a) widen `Linked.AliasOK` (and the intake and checked linking) to
  an alias of an internal-linkage target. The alias then denotes the
  target's function or object, so `&alias == &target` holds when the alias is the
  selected definition (C17 6.5.9p6; GNU `alias` supplies the identity).
  When a strong definition wins instead (`_init` from `crti.o` over the
  weak alias of `dummy`), the name denotes that one. This changes `VerifiedCCSpec`, so it
  is a TRUSTED PR;
* (b) a recorded patch to musl that gives each such target external
  linkage, under a hidden reserved name, so the alias's target is
  external. It touches every site of inventory O5 (section 7), and the
  renamed targets cross into 3.2's visibility rules.

**For Kim (Q6): (a) is recommended.** An alias of a static target is
the usual GNU idiom, and (b) would patch a large part of musl.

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
Seven other units are affected, six of them using it internally for
ordinary entry points (`strtod_l.c` uses it only in the excluded
`strtold_l` and its alias; its `strtof_l` and `strtod_l` call their
counterparts directly):
`src/internal/floatscan.c` (`__floatscan`, behind `strtod`, `strtof`
and `scanf`'s floating conversions), `src/stdlib/strtod.c`,
`src/stdlib/wcstod.c`, `src/locale/strtod_l.c`, `src/stdio/vfprintf.c`
(`fmt_fp`, behind every floating `printf` conversion) and
`src/stdio/vfwprintf.c` (which formats floating conversions through
`fprintf`) and `src/stdio/vfscanf.c`. The verified intake refuses
`long double` values (PLAN.md, *Language scope*, dated note of 21 Dec
2026). Omitting these units with the rest of the `long double` code
would remove `printf`, `scanf` and `strtod`, and with them most of
libc-test's stdio and conversion tests. The options:

* (L1) omit them, and record every test that then fails to link;
* (L2) a recorded patch to these seven units and their shared header
  `src/internal/floatscan.h` that computes in `double` and drops only
  the `long double` entry points (`strtold`, `wcstold`, `strtold_l`
  with its alias `__strtold_l`, and the `L` length modifier), which go
  with PLAN.md's exclusion. The port must still round once, directly
  to the requested type: `strtof("0x1.00000100000000000000001p0", 0)`
  rounds up to nearest, where rounding through a `double` first would
  round down (C17 7.22.1.3p5). MUSL-7 checks that input, bit-exact, and
  its `wcstof` and `sscanf` counterparts. The patch also covers the
  public headers that dispatch by type. In `include/math.h` the
  classification macros (`isfinite`, `isinf`, `isnan`, `isnormal`,
  `signbit`, `fpclassify`) and the ordered comparisons (`isgreater` and
  the rest, through `__tg_pred_2`) select by `sizeof`, and their last
  arm passes the operands to a `long double` function, converting a
  `double` to `long double`. `include/tgmath.h` does the same for every
  type-generic call (`sqrt(x)`, `pow(x, y)`), real and complex. That arm is not evaluated for
  a `double` (6.5.15p4), but the intake checks it, so without the patch
  every unit that classifies a `float` or `double`, in musl
  (`vfprintf.c`'s `fmt_fp`) or in a test, is refused. In `math.h`
  the patch makes the last arm the `double` one. In `tgmath.h` the
  `long double` call sits in the middle arms, real and complex, and
  `__RETCAST_REAL` names `long double` in its result-type machinery, so
  the patch removes the `long double`-only selection and type machinery
  instead, keeping C17 7.25p3 to p6's dispatch and result types for the
  `float` and `double` real and complex types of the retained families.
  The type-generic `nexttoward` is excluded with `nexttoward` and
  `nexttowardf`: even with `float` operands it selects `nexttowardf`,
  whose second parameter is `long double` (7.12.11.4), so the patch
  removes it from `tgmath.h` too and its tests are omitted. Stock
  musl also selects it by both operands (`tgmath.h:254` through
  `__tg_real_2`, `:92–94`), so `nexttoward(1.0f, 2.0)` calls the
  `double` function, where 7.25p3 dispatches on the first operand
  alone; a later restoration dispatches on that operand and tests the
  mixed case. Ordinary `float` and
  `double` tests of these macros stay in the acceptance set, among them
  `isinf`, an ordered comparison, and real and complex type-generic
  calls, and a mixed integer and `float` call (`pow(2, 0.5f)`, which
  selects `pow`, 7.25p3), each checking both the function selected and
  the type of the result. The
  patch also covers `vfwprintf.c`, which builds an `L` format for its
  internal `fprintf` call even when the argument was a `double`, and
  `vfwscanf.c`'s bridge to the narrow scanner. MUSL-7 checks
  `swprintf(buf, n, L"%a", 1.25)` (`L"0x1.4p+0"`) and wide scans with
  `swscanf` of `L"0x1.8p+1"` by `L"%a"` into a `float *` and `L"%la"`
  into a `double *` (one assignment each, of 3.0), and the hard
  case `swscanf(L"0x1.00000100000000000000001p0", L"%a", &f)`, which a
  bridge that parses into `double` and then assigns would round to
  `1.0f`; the oracle is one assignment of `0x1.000002p+0f`, asserting
  the assignment count and the values (C17 7.29.2.2p11–p12; 7.29.2.3 and 7.29.2.4, over 7.29.2.1 and 7.29.2.2). The `double` port also restates `fmt_fp`'s `%a` rounding
  cutoff, which is `LDBL_MANT_DIG/4-1` (15) in the source: with
  binary64 that expression gives 12, while a `double` can need 13
  hexadecimal fraction digits, so the port uses binary64's digit count
  and rounds to the precision given (7.21.6.1p8 for the digit count,
  p11 for correct rounding; 7.29.2.1p8 and p11 for the wide form). MUSL-7 checks
  `snprintf(buf, n, "%.12a", 0x1.0000000000009p0)` and its wide
  counterpart, each producing `0x1.000000000001p+0` (the thirteenth
  digit, 9, rounds the twelfth up);
* Under every option, the retained stdio units fetch arguments by a
  type other than the one passed: `vfscanf.c` (and its positional
  path, and `vfwscanf.c` with its narrow bridge) fetches every
  destination as `void *` where `sscanf(s, "%a", &f)` passes a
  `float *` (7.21.6.2p12), and `vfprintf.c` and `vfwprintf.c` do the
  same for `%n` and `%ls`. The model's `VaArgOK` refuses that
  (C17 7.16.1.1p2, `docs/C-SEMANTICS.md`). MUSL-3 settles it, by a
  recorded patch that fetches each conversion's own pointer type or by
  recording these units as foreign at an ABI boundary. On the foreign
  route the engines call back into the library: foreign `vfwprintf`
  calls `snprintf` and `fprintf` (`vfwprintf.c:312`, `:322`, `:325`),
  `vfwscanf` calls `snprintf` and `fscanf` (`vfwscanf.c:302`, `:305`), and a foreign `strfmon`
  calls `snprintf` (`strfmon.c:67`). A checked variadic definition or a
  definition with an inbound `va_list` is not `DefCovered`
  (`AbiDomain.lean:176`), so `Step.callIn` cannot enter it. The route
  keeps every function such a call reaches, transitively through the
  `v*` wrappers, on the foreign side, or replaces the calls with
  covered fixed-signature helpers, or names the inbound variadic ABI
  as a blocking prerequisite (O8.21). MUSL-7 tests
  a checked caller with a typed destination, asserting the assignment
  count and the stored value (`sscanf("2.5", "%a", &f)` storing 2.5f and
  returning 1). O2's walk does not find
  this; it is inventory O8;
* (L3) admit `long double` in the intake, which is outside milestone
  12's scope and needs a PLAN.md change. Intake alone does not retain
  the tests: a `long double` has no ABI format in `AbiDomain`, so a
  retained `coshl` test also needs extended-precision lowering and
  argument and result support, and `acosl` needs a disposition for its
  selected `src/math/x86_64/acosl.s` under the assembly-source
  exclusion. (L3)'s test retention is conditional on those changes.

**For Kim: (L2) is recommended.** It keeps the ordinary APIs and stays
within PLAN.md's exclusion. Like (a1) and (A3) below, it patches musl's
sources. Tests of the dropped entry points are recorded as omitted under
the `long double` exclusion.

| Source | Recommended treatment | Effect on tests |
|---|---|---|
| `src/math/x86_64/*.s` (15, `long double`, four of them placeholders), the generic `long double` files they and the eight `long double` C overrides would otherwise leave selected, and, after (L2)'s patches to the seven units above, every other selected unit that uses `long double` in a signature or body (`nexttoward` and `nexttowardf` take a `long double` parameter, C17 7.12.11.4; inventory O2) | omitted, as `long double` code | the tests of those functions omitted, recorded; tests whose shared objects mix them in are handled at object level (3.7) |
| `src/math/x86_64/{fabsl,fmodl,llrintl,lrintl,remainderl,remquol,rintl,sqrtl}.c` | omitted, as `long double` code (not substituted) | as above |
| `src/math/x86_64/{fabs,fabsf,sqrt,sqrtf}.c` | the generic C files in `src/math` (musl's own fallback) | see below for `sqrt` |
| `src/math/x86_64/{lrint,lrintf,llrint,llrintf}.c` | foreign objects, built by the host's gcc from the arch files (not the generic ones: see below) | tests foreign-backed |
| `src/math/x86_64/{fma,fmaf}.c`, and every other selected unit with a function-body `#pragma STDC FENV_ACCESS ON` (`ilogb.c`, `ilogbf.c`, `nearbyint.c`, `nearbyintf.c`; inventory O4) | for `fma` and `fmaf` the arch wrappers, which include the generic files when neither `__FMA__` nor `__FMA4__` is set (the manifest records the wrapper and the effective input, and O3 and O4 read the latter), then like the others: the retained pragma is refused by the intake (`slice.pragma`, and `slice.fenv` for the floating operations under it), so they are built by the host's gcc as foreign objects until `FENV_ACCESS` is implemented | their tests foreign-backed; the gcc-built `fma.o` tail-jumps to the checked `scalbn` (`fma.c:182`, a `jmp` with an `R_X86_64_PLT32` relocation), leaving the checked caller's return address, which `Open.ForeignRet` rejects, so O10 settles it |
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

* **`lrint` and `llrint`.** On x86-64 the generic `lrint` and
  `llrint` convert `rint`'s result implicitly on return (C17 6.8.6.4p3),
  and the `f` forms do the same with `rintf`'s. For an out-of-range
  finite value (`llrint(0x1p63)`) that conversion is undefined
  (6.3.1.4p1), and a NaN or an infinity is outside the floating
  profile's conversions. C17 7.12.9.5p2 makes the library call's value
  unspecified, with a possible domain or range error, and libc-test checks `FE_INVALID` for
  those cases in the same executables as the valid ones. So the generic
  files are not a substitute for these four functions. The arch files,
  built by gcc, keep musl's behaviour (the table). The retained
  `lround`, `llround`, `lroundf` and `llroundf` have the same defect
  with no arch file: each returns `round` or `roundf` through an
  implicit conversion, so `llround(0x1p63)` is undefined in the source
  (6.3.1.4p1; `fltToInt` has no result) in the default rounding mode,
  where C17 7.12.9.7p2 gives the call an unspecified value and allows a
  domain or range error. Classing libc-test's floating-environment runs
  outside the evidence does not close that. MUSL-3 gives the four units
  a decision-72 disposition (built by gcc as foreign objects, a recorded
  patch that range-checks before converting, or a named blocking
  follow-up), and MUSL-6 tests, for each of the four entry points (`lround`,
  `lroundf`, `llround`, `llroundf`), the finite boundary (`0x1p63` or its
  `float` form) with the representable lower bound (`-0x1p63`) and an
  in-range value, and the suite's NaN and infinity cases, in two
  phases: the stock unit in the source model has no step at the
  conversion (the control); on the patch, the same calls run defined in
  the source model and return a value (unspecified, 7.12.9.7p2) while
  the lower bound and the in-range value (`llround(0x1p62)` returning
  `0x1p62`, and its counterparts) are exact; on the foreign route, the
  runs are recorded foreign-backed, the out-of-range calls returning
  normally with their values unspecified and the others exact; under the blocker,
  the named follow-up keeps acceptance blocked.
* **`sqrt` and `sqrtf`.** The generic files raise the floating-point
  status flags on purpose. A test that reads those flags is classed as
  in 3.7.
* **`memcpy`, `memmove` and `memset`.** The generic files have a
  `__GNUC__` branch (word accesses through a `__may_alias__` type and
  address arithmetic on integers) and a plain branch. The manifest
  records which branch the frontend's predefined macros select. The
  generic `memmove` compares `d < s` when `n` is 0 and `d != s`. For
  two distinct objects (`memmove(&a, &b, 0)`) that comparison is
  undefined (C17 6.5.8p5), while the library call is defined (7.24.1p2,
  7.24.2.2). So it needs a recorded one-line patch returning `d` for a
  zero `n` first, and choosing the copy direction by comparing the
  addresses as `uintptr_t`, which the profile orders, instead of
  `d < s`. Without that, `memmove(u.a + 1, u.b, 4)` on two overlapping
  arrays of one union also compares pointers into distinct arrays
  (6.5.8p5, 7.24.2.2p2). This is Q8. Copying indeterminate bytes is a further problem:
  a structure's padding may be copied (C17 6.2.6.1p4 and p6,
  7.24.2.1p2), but the generic `memcpy`'s GNU path for an unaligned
  destination loads it in a `uint32_t` and shifts and merges the word,
  and the model's shifts need a determinate value (`Mem.Decode.indet`),
  so the defined copy becomes undefined in the source model; the
  non-overlapping `memmove` path delegates to it. The word scans have
  the same problem in bounds: `memchr` over an aligned structure's
  representation XORs a word that holds padding, where C17 reads the bytes as `unsigned char`
  (7.24.5.1p2; the result may depend on the padding's unspecified
  values), and so does the GNU `memccpy` fast path, whose bytewise copy
  and early stop POSIX specifies. MUSL-6 settles each by a semantic or source fix, an intake refusal that keeps the case out (with its code and a test), or an explicit "blocking" follow-up under decision 72's procedure (`docs/C-SEMANTICS.md`); recording the limitation alone is not enough, and tests the GNU
  copy path with padding in the source (an aligned source, a misaligned
  destination, and a length of at least 32 bytes and a layout that put
  an indeterminate padding byte in a word the path shifts or merges,
  asserting that path is reached; C17 6.2.6.1p4 and p6, 7.24.2.1p2) and an aligned in-bounds
  `memchr` whose first byte does not match and whose word holds
  padding (K22) that is indeterminate in the source state (a structure
  left uninitialised, `Step.initIndet`, then given its members by
  stores, not an initialiser list, whose padding the model zeroes;
  C17 6.2.6.1p6, 7.24.5.1p2), in the word that reaches the XOR; and `memccpy` with a padded source,
  an equally aligned destination and a known match after the first
  word, asserting the affected path is reached and the source behaviour
  is defined through the first match in the permitted representation
  (an earlier padding byte may equal the sentinel, C17 6.2.6.1p6, so
  the returned destination pointer is checked against that first
  match), with a separate witness for the later-match path. Each of
  these fixtures, and K22's `calloc` case, runs in two phases: on the
  stock control it must reach the old operation (the shift and merge,
  the XOR, the word path, the backward word test); on the selected fix
  it asserts defined source execution and the specified result on the
  same input, and requires the old operation only where the fix
  deliberately retains it (a bytewise replacement, or a `calloc` that
  clears the allocation directly, need not reach it), and a refusal
  asserts its diagnostic instead. Copying stored pointers is a second problem (K6):
  in the model, the generic loops' byte and word loads decode pointer
  fragments as integers, which loses the provenance that `Red.memcpy`
  keeps (`docs/C-SEMANTICS.md`, *Pointers through bytes*). The GNU
  branches of the string scans also load whole words past the end of a
  valid object: `strlen` of an eight-byte-aligned `char s[2] = "x"`
  loads eight bytes, which `Mem.Resolve` refuses since the load must
  fit in the object (C17 6.5.6p8, 7.24.6.3p2). The same holds for
  `strchr` (through `__strchrnul`), `strcpy` (`__stpcpy`), `strncpy`
  (`__stpncpy`) with a source that ends early, `strlcpy`, both UTF-8
  paths of `mbsrtowcs` (7.29.6.4.1), and `memchr(s, 0, 8)` with the
  match at index one (7.24.5.1p2), which `strnlen` delegates to. MUSL-3
  inventories these paths (O9), and MUSL-6 settles each by a bytewise
  implementation (the plain branch) or a reviewed primitive, each with
  a defined-behaviour assertion, or by an exclusion only under decision
  72's procedure, as for K6 and K22: an intake refusal that keeps the
  call out, with its diagnostic test, or a named "blocking" follow-up;
  an admitted call with no source step is not a disposition. Each
  public entry point is tested with an object that ends at its
  terminator or match, in O9's two phases (the stock control reaching
  the word load; the selected route returning the specified result,
  `strlen` 1, or the refusal's diagnostic) (K24). MUSL-6 tests
  (with a source or AST assertion that the positive-length direction
  test compares `uintptr_t` addresses, since the model orders pointers
  within one storage block and the union fixtures alone would pass the
  unpatched `d < s`) aligned and unaligned copies, zero-length calls with distinct objects, a positive-length self-copy
  (`memmove(buf, buf, sizeof buf)`, asserting the returned pointer and
  unchanged bytes, C17 7.24.2.2p2–p3),
  both directions of an overlapping `memmove`, within one array and
  across overlapping union members, and a one-past pointer
  copied between adjacent exposed objects and then subtracted within
  its own array (C17 6.2.6.1p4, 6.5.6p8, 6.5p7, 7.24.2.1). Under Q8 (a)
  the stock `memmove` is the control: its zero-length call on distinct
  objects has no source step at `d < s` (6.5.8p5), while the union
  overlap runs defined on both (the model orders pointers within one
  block), so for it the copy result is checked and the source or AST
  assertion distinguishes the patched `uintptr_t` comparison; the
  patched unit runs every call defined, returning `d` with the bytes
  unchanged or copied as 7.24.2.2p2 specifies; under Q8 (b) the source
  and AST assertions do not apply, and the same calls are recorded
  foreign-backed with their results asserted. The
  subtraction alone does not detect a lost provenance, since an
  ambiguous reloaded pointer commits to the lower block
  (`Mem.SameObj.ambFirst`) and gives the same result, so the fixture
  asserts the copied pointer's block and offset in the source model
  before the subtraction, on each `memcpy`, `memmove` and `memccpy` path K6 claims (for `memccpy`, a copy of an `int *` holding a one-past pointer whose representation has no `0xff` byte, with `c` = `0xff`, through both the aligned word path and the byte path; POSIX `memccpy`, C17 6.2.6.1p4, 6.5.6p8–p9),
  and the integer-byte loop must fail that assertion (the stock
  control); a refusal disposition asserts its diagnostic on the same
  call, and a blocker is named instead. `CFLAGS_MEMOPS`'s flag (`-fno-tree-loop-distribute-patterns`) disables a GCC
  pass that can synthesize such calls, which `lean-cc` does not do (3.2 (a)); the driver
  already accepts it and records it as tuning (`Driver.Flags.isTuning`),
  and the PR states whether the profile keeps it.
* **Nonlocal transfer.** `setjmp.h` declares `setjmp` with GCC's
  `returns_twice` attribute (when `__GNUC__` exceeds 4 or reports GCC
  4.1 or later), and C17 7.13.1.1p4 and 7.13.2.1p3 restrict
  the calling context and the locals after the jump. Nothing in
  `lean-cc` honours a second return, so a `lean-cc` unit that calls
  `setjmp` is not one PLAN.md's theorem covers ("`setjmp`/`longjmp` and
  signals compile as external calls outside the theorem"). The musl
  units that use the transfer are therefore foreign (the table). The
  `functional/setjmp` (which covers `sigsetjmp` too) and `vfork` tests are built by the host's gcc
  against musl's headers and linked against the `lean-cc`-built
  library, and recorded as outside the evidence (3.7). Thread
  cancellation leaves a system call through `__cp_cancel`, reached two
  ways: `syscall_cp.s` branches there before `syscall` when
  cancellation is already pending, and the cancellation signal handler
  redirects a saved PC between the `__cp_begin` and `__cp_end` labels
  there. It is treated the same.
* **The dynamic linker.** `libc.a` keeps `src/ldso`'s static stubs
  (`dlopen` and `dlsym` that fail). Tests that need a shared object to
  load are omitted. That is an omission by capability, not by source,
  so each such test is listed in the record and the list goes to Kim
  (through PLAN.md if it is not covered by the three exclusions).
  The `dlopen` failure path is C, and `dlsym`'s goes through the
  foreign `dlsym.s` first, which tail-jumps to the checked `__dlsym`
  with the caller's return address, in checked code, still on the
  stack: that fails `Open.ForeignRet` and matches no `callIn`, so the
  open model cannot represent the transfer, and the stock path is
  foreign-backed and outside the theorem (the same shape as `vfork.s`
  to `__syscall_ret` and `syscall_cp.s` to `__cancel`, already outside
  the evidence). The suite has no standalone test of either failure
  path (its API probe checks declarations only), so MUSL-6 adds a
  fixture for each, `dlsym`'s recorded as outside the evidence (Q5):
  each returns a null pointer and a following `dlerror()` returns a
  non-null message (`dlopen.c:6–7`, `__dlsym.c:6–7`).

**Inline assembly in headers and units.** It is not an assembly source,
and substitution does not remove it. `syscall_arch.h` carries every
system call of the C wrappers, `atomic_arch.h` the assembly primitives and barriers (the wrappers in `src/internal/atomic.h`, such as `a_fetch_and` and `a_or_l`, are generic C over them, `atomic.h:128–135`, `:238–242`), and
`pthread_arch.h`'s `__get_tp` the thread pointer, which `__pthread_self`
reads in ordinary library code. `__libc_start_main.c` and
`explicit_bzero.c` each have an empty `asm` used as a barrier.
`crt_arch.h` goes with `crt1.o`, and `reloc.h` with the dynamic linker.
`bits/io.h` is reached only by programs that include `<sys/io.h>`.
`lean-cc` does not yet admit inline assembly (the `asm` unblocker,
milestone 9, issue #23). The options:

* (A1) exclude the units that reach it. That is most of musl, and it
  includes the mandatory startup (`__libc_start_main.c`'s barrier,
  `__init_tls.c`'s system calls), so no stock executable runs without a
  replacement startup;
* (A2) wait for milestone 9's inline-assembly slice. It must cover the
  sequences and their constraints (`syscall_arch.h` binds operands to
  named registers), with PLAN.md's per-block contracts (*Inline
  assembly*). It also needs a TRUSTED change to
  `C.Linked.ResolveOK.asmPlain`, which requires `Linked.plain` when a
  retained unit has a nonempty assembly template. `Linked.plain`
  rules out weak and alias resolution, symbol attributes (a live hidden
  declaration among them), common symbols and inline-only definitions.
  `__get_tp`'s template reads `%fs:0`, the descriptor's self-word,
  with no memory operand and no `"memory"` clobber, which
  `VerifiedCCSpec/C/Asm.lean`'s `AsmAccess` gives no permission for;
  every evaluated access to `errno` (not one in an unevaluated
  `sizeof`, 6.5.3.4p2) reaches it through `__errno_location` (the public
  header's) or its hidden weak alias `___errno_location` (the internal
  header's), which share one body. A2 needs a
  sequential rule for that read, a memory-operand patch, a tested
  refusal or a named blocker (K20); outside the evidence alone does not
  do. So a musl unit with a `syscall` template and a hidden declaration
  fails it even with no weak winner, and `__syscall_cp.c` has a weak
  alias besides. The change is defined against `Linked.plain` and keeps
  the guard against templates that name symbols or linker boundaries
  or change bindings (K14);
* (A3) one foreign object, built by the host toolchain from a recorded
  patch to `src/internal` and `arch/x86_64`. The patch turns
  `syscall_arch.h`'s, `atomic_arch.h`'s and `__get_tp`'s inline
  functions into out-of-line definitions, and the two empty barriers
  into calls of out-of-line functions with the operands the barriers
  had. `__libc_start_main.c`'s barrier passes `stage2` through a
  read-write register operand, so the call to it must go through the
  result: a typed identity function `lsm2_fn *f(lsm2_fn *)`, whose
  contract returns the same callable pointer, so no conversion between
  function and object pointers is involved (C17 6.3.2.3p8,
  6.5.2.2p9). `explicit_bzero.c`'s
  barrier takes the buffer as an input with a memory clobber, so it
  becomes a call `g(dest)`. An external call that is passed the pointer
  may read the buffer, so the stores before it must happen. The
  `lean-cc`-compiled units call these definitions as ordinary external
  calls, whose contract is the environment's.

Under (A2) or (A3), a recorded patch makes the system calls
syscall-only (under (A1), a replacement startup would need the same
disposition). It removes `VDSO_USEFUL`, `VDSO_CGT_SYM` and
`VDSO_GETCPU_SYM` from `syscall_arch.h`, so that `vdso.c`'s `__vdsosym`
and its callers in `clock_gettime.c` and `sched_getcpu.c` all drop their
vDSO paths. Neither then calls the kernel's vDSO, an entry whose code
and data the image check does not see (K7, MUSL-4).

Either way, the boundary has three things to settle:

* **Arity.** `__syscall6` passes seven INTEGER arguments (the number
  and six operands), and `mmap` uses it. `__syscall_cp_asm`
  (`syscall_cp.s`) takes eight. The link model refuses a winning foreign
  definition whose fixed INTEGER-parameter arity exceeds six
  (`LinkError.arity`, on the definition's metadata, whether or not a
  checked call names it). So
  `__syscall_cp_asm` needs RC-8 (`docs/design/REAL-CODE.md`, section 6)
  under either option. `__syscall6` needs it only under (A3), where it
  is foreign: under (A2) it is defined in the checked unit. MUSL-4
  tests a cancellation-point call, and under (A3) a six-operand system
  call. The
  cancellation test selects `pthread_cancel.o`, so that it reaches the
  eight-argument assembly and not the weak fallback. `__clone` has four
  fixed parameters, so the arity gate passes it, but it is variadic and
  called with seven arguments, the seventh on the
  stack, and a callback that enters checked code. Its stack layout is the existing one
  (the compiler already passes trailing INTEGER arguments on the stack
  to a foreign variadic callee, `tests/abi/s3-22int-double`, and the
  open boundary uses the shared classifier); what remains is the
  function-pointer callback, the transfer to the child stack, and the
  assembly's read of the unsupplied seventh slot on the four-argument
  paths (K8). The public
  `clone.c` calls it too, and is itself a variadic definition.
* **Memory and control effects.** The wrappers pass pointers as `long`
  (`__scc`). `read` lets the environment write through such an address,
  and `mmap` returns a fresh range that musl casts back to a pointer.
  The contract must say how these meet `docs/TRUST.md`'s premises on
  foreign code's accesses, provenance and lifetimes. The environment
  allocates and frees whole blocks (`VerifiedCCSpec/C/Env.lean`), so
  the contract covers a fresh anonymous read-write `mmap` and a
  whole-mapping `munmap` only. A fresh mapping with other permissions
  (the `PROT_NONE` guard of a thread stack in `pthread_create.c`, or a
  read-only one), a `MAP_FIXED` replacement, a partial `munmap` and
  `mprotect` or `mremap` (which the allocator, `src/malloc/mallocng`,
  uses) are outside the evidence until the model grows (K9), except
  where a retained C17 allocation call reaches them: `realloc` growing
  a large allocation takes a successful `mremap`
  (`mallocng/realloc.c:28–34`, 7.22.3.5), and `malloc`'s metadata
  fallback reserves `PROT_NONE` and then calls `mprotect`
  (`mallocng/malloc.c:82–92`, 7.22.3.4). For those MUSL-4 supplies a
  modeled boundary operation, an allocator path that stays in the
  contract (a recorded patch or configuration), a tested refusal, or a
  named blocking follow-up; classing the run outside the evidence is not
  enough. Each
  call's contract records its effects independently: memory it reads
  (`write`'s buffer) or writes (`read`'s), I/O, machine state
  (`arch_prctl`), creating a thread or process and writing its id
  (`clone`, `fork`), replacing the process (`execve`), not returning
  (`exit_group`), and transferring control (`rt_sigreturn`), each with
  the arguments it depends on. This is inventory O6. The public
  variadic `syscall()` (`src/misc/syscall.c`) is outside the evidence
  even when its number resolves: it fetches six `long` arguments with
  `va_arg` whatever the caller passed, so `syscall(SYS_getpid)` fetches
  arguments that were never passed, and a promoted `int` operand is
  fetched as `long` (C17 7.16.1.1p2). A checked dispatch would need an
  ABI-aware entry that consumes only the supplied arguments before the
  kernel contract applies; until one exists, every call of it is
  recorded as outside the evidence. The same holds for the wrappers
  whose arguments depend on the request: `fcntl` fetches an
  `unsigned long` whether the caller passed none (`F_GETFD`, as in
  `functional/socket`), an integer or a `struct flock *`; `ioctl`
  fetches a `void *` for `tcflow`'s integer as well as for
  `tcgetattr`'s pointer; `prctl` fetches four `unsigned long`s, and
  `ptrace` a fixed list. Each needs a recorded disposition per
  supported request form (a patch that fetches by the request's type,
  or outside the evidence), with an argument-free, an integer and a
  pointer case checked against 7.16.1.1p2. This is inventory O8 too.
* **Atomics.** Each atomic definition's contract gives its width,
  alignment and value effect. `a_barrier` is a compiler barrier, which
  an opaque external call already is for `lean-cc`. In a
  single-threaded test that sequential contract suffices, except for
  `a_cas_p`'s pointer provenance: outlined under (A3), the helper's
  store reaches the caller as an `EnvOps.write` (`Env.lean:287`), which
  stores `.int` bytes, and its result crosses `OfAbiRet` in
  `Step.extRet` (`Step.lean:2168`), so the one-past witness of K23 can
  lose its block identity even when the helper writes and returns
  exactly the expected bits; MUSL-4 gives the outlined `a_cas_p` K23's
  disposition (a pointer-preserving boundary rule with the block and
  offset assertions, or its executions classed outside the evidence,
  which is available only because no retained C17 path reaches `a_cas_p` once K7's syscall-only patch removes `clock_gettime`'s vDSO pointer swaps (`clock_gettime.c:24`, `:41`, `:51`), which `time`, `timespec_get` and `clock` reach (`time.c:7`, `timespec_get.c:8`, `clock.c:8`); its other callers, `dcngettext.c` and `dlerror.c`, are not C17).
  What another
  thread may observe is milestone 10's memory model (C17 5.1.2.4,
  7.17), and threaded tests are classed as in 3.7. One sequence
  touches memory no operand names: x86-64 `a_store` follows its store
  with `lock; orl $0,(%rsp)`, a read-modify-write of the machine stack
  word, which a `"memory"` clobber does not cover since that word need
  not be a C object (`AsmAccess`). A single-threaded
  `pthread_spin_lock` and `pthread_spin_unlock` reaches it (the unlock
  is the `a_store`). Under (A2) milestone 9's slice gives it a disposition (a
  target rule for that private stack access, a recorded replacement
  such as `mfence`, or the runs that reach it classed outside the
  evidence, which reaches no retained C17 path: musl's `signal` sets
  `SA_RESTART` (`signal.c:6`), so `sigaction.c:43`'s `a_store` is not
  reached from it; `system` reinstalls the saved `SIGINT` and `SIGQUIT`
  actions (`system.c:40–41`), which on a C17 path are the inherited
  `SIG_DFL` or `SIG_IGN` (no handler, `sigaction.c:24`) or one `signal`
  installed with `SA_RESTART`, so it does not reach the store either,
  and a fixture restores a `signal`-installed handler through
  `system(":")` and asserts no `a_store` ran; the other callers are POSIX thread, timer,
  `aio`, `flockfile` and `bindtextdomain` (`dcngettext.c:84`) code), with a sequential caller as the test (K21): `pthread_spin_lock`, `pthread_spin_unlock`, then `pthread_spin_trylock`, each returning 0, with the lock word initialised to 0 and then `EBUSY`, 0 and `EBUSY` after each (`pthread_spin_trylock.c:6`), so a `trylock` that returns 0 without taking the lock fails, on a target rule or replacement; on the outside-the-evidence route, the run's classification. Separately,
  `a_cas`, `a_cas_p`, `a_swap`, `a_fetch_add`, `a_and`, `a_or`,
  `a_and_64` and `a_or_64` read their destination but declare it only
  as an `"=m"` output, which `asmKill` makes indeterminate before the
  contract runs (the `"memory"` clobber does not preserve it), so the
  model loses the guarantee that `sem_trywait` on a semaphore
  initialised to one reads the one (`AsmOps.read` then admits any
  byte). The slice needs a `"+m"` (or explicit input) patch or a reviewed
  rule for these read-modify-write operands, tested at the source level
  by showing that no execution reads an old value other than the
  initialised one, and that a defined execution reaches the read with
  the expected outcome, for both compare-and-swap outcomes, a pointer
  case through `a_cas_p` (distinct old and replacement pointers, one a
  one-past pointer at the address of an adjacent exposed object,
  asserting, on a pointer-preserving route, the exact source block and offset of the stored pointer and
  of the returned old pointer before either is used, since
  `AsmOps.write` stores integer bytes, so a `"+m"` or explicit-input
  patch alone does not meet this for `a_cas_p`: its route is a
  pointer-preserving operation or a reviewed rule that keeps the stored
  and returned pointers' provenance, or the runs that reach `a_cas_p`
  are classed outside the evidence, since no retained C17 path reaches `a_cas_p` once K7's syscall-only patch removes `clock_gettime`'s vDSO pointer swaps (`clock_gettime.c:24`, `:41`, `:51`), which `time`, `timespec_get` and `clock` reach (`time.c:7`, `timespec_get.c:8`, `clock.c:8`); its other callers, `dcngettext.c` and `dlerror.c`, are not C17; the operand-only patch stays
  available for the integer templates), both
  `a_fetch_add` and `a_swap` with distinct old and new values, each
  with a control that removes preservation from that template alone, and each retained bitwise template (`a_or`, which
  `pthread_cond_destroy` reaches, `a_and`, `a_or_64`, `a_and_64`) with
  distinct old bits that must survive, with a control for each route that must fail: for the source
  patch, removing the memory input; for a reviewed rule, which keeps
  musl's `"=m"` operand and so has no input to remove, disabling the
  rule's preservation of the old destination bytes with the operand and
  template intact (K23).

**Recommended: (A2) if milestone 9's slice covers these sequences when
the musl build is reached, else (A3).** (A3) keeps compiled by
`lean-cc` the C units that would otherwise be excluded for the assembly
it outlines. Its cost is the
recorded patch. Whether that patch is acceptable is for Kim, because it
changes musl's sources.

### 3.6 The library's form

* (a) A static archive, `libc.a`, with the test programs linked
  statically. The executable's link is the checked link (3.7). The build
  is configured with `--disable-shared`, with the compile pinned to
  non-PIC code before configure runs: configure probes `__PIC__` by
  compiling with `CFLAGS_C99FSE`, `CPPFLAGS` and `CFLAGS` (`trycppif`,
  which reads any compile failure as true, so a compiler that fails the
  probe reads as PIC by default), and on a host whose compiler defaults to
  PIE it sets `AOBJS = $(LOBJS)`, so every archive object is built with
  `-fPIC` and `stdio_impl.h` then declares `__overflow` and `__uflow`
  protected, which `driver.visibility` refuses before any hidden-name
  exemption. A final `-no-pie` does not undo that. MUSL-6 checks the
  configured `config.mak` (no `AOBJS` override), the macros a unit sees
  (no `__PIC__`, so `stdio_impl.h:69–70` leaves `__overflow` and
  `__uflow` without the protected attribute) and the archive's object list. It builds only `crt1.o`,
  `crti.o` and `crtn.o` of the startup objects (musl's default list also
  has `rcrt1.o`, which includes `ldso/dlstart.c`, and `Scrt1.o`, which
  is `crt1.c` built with `-fPIC`; neither belongs in a static non-PIE
  profile). `src/ldso`'s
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
asks. (b) is a later step with its own design
(`docs/design/MUSL-SHARED.md`), once the shared-object slices allow the
options, inputs and loader startup musl needs.

### 3.7 The test programs' compile and checked link

libc-test (maintained apart from musl, with no releases, so the record
pins a commit) builds its tests with the C compiler and links them
against the C library under test. Under `CC=lean-cc` each test
executable is compiled from `lean-cc` units (the test) and linked
against the `lean-cc`-built `libc.a` (3.6 (a)) and the foreign objects
of 3.5. The exceptions are the test objects Q7 proposes to build with
gcc, which are linked as foreign objects, and the API probes, which are
compiled by both compilers, with only the `lean-cc` objects linked into
`api/main.exe` through the checked link and run.

**The compile.** Each test unit is compiled separately (`-c`), so
choosing musl at link time does not choose musl's headers. The profile
option therefore has two roles, recorded in each unit's `lean-cc` note:

* the *implementation* role, for musl's own units, with 3.2 (a)'s
  exemptions;
* the *application* role, for the tests, with none of them. musl's
  installed `include` directory is the only system header root (3.1
  (a)'s isolation). Finding the headers is not enough: the
  installation must be classified as a system root, since `Slice.prune`
  removes unused definitions from system headers only, and with `-I`
  an application that includes `<sys/io.h>` without using its helpers
  retains `bits/io.h`'s inline assembly. The driver refuses `-isystem`,
  so 3.1 (a)'s request also asks for an option that names a replacement
  system root, which the profile sets to the installation for the
  compile and the replay, with the same ordered search for `-E`
  (`gcc -E -nostdinc -isystem` the installation). MUSL-2's pin PR tests
  that `<sys/io.h>` case, which the system classification accepts and
  `-I` does not. The suite's own source and generated include roots
  (`-Isrc/common` and its generated `options.h` directory) stay, since
  `test.h` and `options.h` come from them. The stock recipe generates
  `options.h` by `$(CC) -E -` without `$(CFLAGS)`, so it reads the
  host's `<unistd.h>` (glibc's defines `_POSIX_THREAD_PRIO_INHERIT` and
  `_XOPEN_REALTIME` where musl's does not, so the generator emits
  `POSIX_THREAD_PRIO_INHERIT` and `XOPEN_REALTIME`). The record's build runs the
  generator with musl's search and feature settings and records the
  headers it resolved (a dependency trace), which O7 asserts, with a
  host-header control whose generated option macros differ, refused. The
  consumers are bound to it too. They are derived from uses of the
  generated option macros, not from the include: `api/pthread.c` tests
  `POSIX_THREAD_PRIORITY_SCHEDULING` and four other generated macros
  (`:34–46`, `:154`) without including `options.h`, so strict gcc
  accepts it with those checks silently gone (6.10.1p4); a recorded
  patch adds the include, and O7 asserts that its advertised
  scheduling checks (`pthread_attr_getinheritsched` among them)
  survive preprocessing in both compilers. Each probe that uses one
  (`api/mqueue.c:1`, whose API checks `POSIX_MESSAGE_PASSING` guards)
  must read the generated header, by path and content identity, in
  each compiler's own dependency trace (the `lean-cc` compile and the
  strict gcc one, traced separately), with a control where generation
  succeeds and the probe reads a stale shadow copy from another include
  root, run with only one compiler affected, in each direction, each
  refused. The checking builtins are
  refused (3.3).

The note also records the freestanding setting and the ordered search,
so that a replay (`Driver/CUnit.lean`) rebuilds each unit as it was
compiled. A link that mixes the roles replays each unit with its own
settings. A unit compiled without the option has no role. It is
compiled under the ordinary header rules (its explicit `-I` roots,
musl's included, then the host's system headers), and the checking
builtins are not refused: each elaborates to a named `__*_chk`
reference whose definition comes from the link (3.3), commonly glibc's
in a default hosted build. In the profile's link
(below) such a unit is refused. MUSL-5 compiles one checking-builtin
fixture in all three cases, each with its expected outcome: in the
application role, the compile diagnostic; in the implementation role,
a compiled `__memcpy_chk` reference that fails the musl-only link as
an unresolved strong reference (3.3); with no role, a compiled
reference whose object the profile's link refuses for its missing role.

**The suite's own flags.** libc-test's configuration passes
`-frounding-math` to every test, and its API probes (checks of musl's
headers, each compiled under its own diagnostics and then linked into
`api/main.exe`) also pass bare `-Werror` and
`-pedantic-errors`. `lean-cc` refuses all three: the first by design,
and the other two because D2 (a) asks only for `-Werror=NAME`. The
record's `config.mak` drops `-frounding-math` for the `lean-cc`
compiles, and the floating-environment tests are classed as below. The
API probes check musl's headers, not `lean-cc`. So each probe is
compiled twice, by `lean-cc` without the two flags and by the host's
gcc with them, against the same headers, and both results are recorded.
This is Q7's second part. Separately, the retained probes' `lean-cc`
objects are linked into `api/main.exe` through the profile's checked
link and run, and that result is recorded too.

**Test objects that mix in `long double`.** In the suite, exclusion by
test name does not work. `common/mtest.c` puts the `double` and
`long double` helpers in one `mtest.o`, which every math test that
needs `ulperr` selects. `api/main.exe` links every API probe, including
`HUGE_VALL` and the `long double` functions in `api/math.c` and
`api/complex.c`. Dispositions are therefore per object and per probe
(inventory O7, section 7). The recommended route is a recorded patch to
libc-test that moves the `long double` helpers and probes into units of
their own, which are omitted with the exclusion (Q3).

**The link is not one the driver checks today.** A hosted link with
`-static` is not checked: `uncheckedReason` (`Driver/Build.lean`)
exempts it (its message wrongly says such a link always takes the host
C library: issue #1051), and `-fvcc-require-image-check` refuses it.
The checked static link, `-nostdlib`, is the freestanding one. It links
the driver's own `_start`, requires at the link gate (`mainProblem`) a
checked external, nonvariadic `int` definition of `main` with no
parameters, which a C17 empty-list definition meets though the intake
separately requires a prototype (6.7.6.3p14), and
checks that startup's call and return. musl's `crt1.o` has a `_start`
of its own, which passes the initial stack pointer to `_start_c`,
which reads `argc`, computes `argv` and calls `__libc_start_main`. That library code initialises TLS and the
library, calls `main`, and calls `exit`. Adding `crt1.o` to the
freestanding link would give two `_start`s, and keeping only the
driver's would skip musl's initialisation. So MUSL-6 adds a third
checked executable link mode (besides the checked `-shared` link), the
profile's static link. It has no driver startup and no default
libraries. Its inputs are musl's `crt1.o`, `crti.o` and `crtn.o`, the
`lean-cc` units, the `lean-cc`-built `libc.a` and the recorded foreign
objects. The pre-scan, the staging and the publication
(`docs/DRIVER.md`, *The check after the link*) treat it alike. The
generic image check treats startup as foreign, so, as the freestanding
path checks its linked destination separately (`CheckImage`), the mode
checks that the foreign CRT's transfers bind to the model's selected
entries: the `main` pointer `crt1.o` passes to `__libc_start_main`
(by relocation) and its transfer to `__libc_start_main` itself, the
approved gcc `main` case included. The check covers the whole path
from process entry, not only `_start_c`'s two transfers: `e_entry` must
be the address of `crt1.o`'s own `_start` contribution in the link map
(not merely the value of some global `_start`, which is all
`ImageCheck.startProblems` compares), and `_start`'s `call _start_c`
(`arch/x86_64/crt_arch.h:11`, a relocation in the approved object)
must resolve to `crt1.o`'s `_start_c`. The profile's mode fixes its
link configuration: options that can rebind symbols
(`-Wl,--wrap=main`, `--defsym`, a linker script, and any other option
outside its closed list) are refused; where a later PR admits one, it
checks every binding on that path instead. The negatives are one per
binding (the `_start` to `_start_c` transfer, `main`, then
the call of `__libc_start_main`), each derived at the checker level from an otherwise accepted image
and map by changing one transfer (no option can do it once the
rebinding options are refused, and `_start_c` is a strong definition
in `crt1.o`, `crt1.c:14`), so that it reaches the binding check, with
the option-refusal test kept separately, asserting the diagnostic for the
changed transfer, each changing that binding while
keeping the others and every input object approved (C17 5.1.2.2.1, 6.5.2.2p9; K10), and a separate negative that sets `e_entry` to the approved foreign `_init`, leaving all three transfer bindings intact, refused by the startup-symbol check (`ImageCheck.startProblems` with `_start`, as `tests/link-image.sh`'s `ent3` asserts for the generic mode) with that diagnostic asserted; and, since that one already fails the
symbol-only check, a checker-level control where `e_entry` equals the
reported global `_start` but not `crt1.o`'s approved contribution,
asserting the contribution diagnostic.
It also checks the CRT routines as the shared link's check already
does (`Driver/CheckImage.lean:438–443`): the output `.init` and `.fini`
are `crti.o`'s nonempty input section (the `push %rax` prologue) and
`crtn.o`'s (the `pop %rax; ret` epilogue) alone, `crtn.o`'s right after
`crti.o`'s, and `_init` and `_fini` resolve to the start of `crti.o`'s
part. Approved hashes and resolved names do not establish this: GNU
ld concatenates the input sections in link order, so `crtn.o` linked
before `crti.o` leaves both objects approved and both names resolved,
and the negative is exactly that reversed order.

The kernel's process entry and the final `exit_group` stay
environmental, as `docs/TRUST.md`'s startup premise already says;
musl's C startup between them either runs checked as part of the open
trace or has its writes reflected in the initial state (K19). The System V entry
stack is outside the closed entry model. The startup obligations
below (the entry return site, the kernel stack handoff and startup's
writes, which share a bullet but are K15 and K19, `main`'s dispatch,
and the boundary symbols) are MUSL-6's; the cancellation one is
MUSL-4's, and MUSL-6's cancellation cases wait for it (section 7):

* The first call into checked code must be one the open model can
  represent. The stock `_start` ends with `call _start_c`, and gcc
  compiles `_start_c`'s call of `__libc_start_main` as a tail jump, so
  the return address left on the stack is `_start_c`'s own entry (with
  `.text` and `.text._start_c` adjacent), which `Open.ForeignRet`
  excludes as a foreign function entry: `Open.Step.callIn` cannot
  represent the entry to the checked `__libc_start_main`. MUSL-6
  builds `_start_c` without the sibling call (`-fno-optimize-sibling-calls`)
  and asserts that the linked entry's return site is one `ForeignRet`
  admits.
* `_start` passes the initial stack pointer to `_start_c`, which
  obtains `argc` and `argv` and passes pointers into the kernel's initial stack (the
  arguments, the environment and the auxiliary vector) to the checked
  `__libc_start_main`, which scans and keeps them. The open executable
  model's `EnvSpec.imageArea` must cover `[stackLo - 16, top)`, the text
  hull and the checked and retained object ranges (`Open.footprint`),
  but reachability from the entry stack puts nothing in those ranges by
  itself: an argument string above `top` is outside the stack interval.
  So the handoff must establish where the argument and environment
  vectors and the strings they point to lie, and which placement
  premises apply to them. It needs a
  defined handoff, or a trusted one with the affected runs classed
  accordingly. The handoff covers what is reached through the
  auxiliary vector too: `__init_tls` follows `AT_PHDR` to the ELF
  program-header table. The image reader parses the table, but on the
  static path it checks only the header count and the load segments:
  the checks that the whole table is mapped readable and that
  `PT_PHDR` agrees run in `dynamicErrors`, which the static path skips,
  and a GNU ld script can leave the table outside the readable load
  mapping in a parseable ELF. Nor does the source execution represent
  the `AT_PHDR` pointer or the table's readable bytes that checked
  startup reads. K15's defined route therefore adds a static mapping
  check tied to the handoff (or fixes the linker layout and records the
  mapping as a premise), with a negative fixture whose table lies
  outside the readable mapping, refused with the mapping check's
  diagnostic, or, on the premise route, refused by the closed link
  configuration that fixes the layout (a linker script is outside its
  list), with that diagnostic. Its
  tests are a `getenv` after startup and a run that follows `AT_PHDR`,
  each also asserting, on the defined route, that the first source call
  receives placed, readable objects and reaches the reads, or, on a
  trusted route, the entry premise and the evidence classification
  (K15). Startup also changes the state `main` starts from:
  `__init_libc` writes `__environ`, `libc.auxv` and other globals, and
  an init-array callback can write the program's globals. The
  restriction that startup changes no byte our units see is the closed
  model's (`Open.CStep.boot` carries no memory operations). The open
  model starts in `.wait`, and its first `callIn` can carry
  `EnvOps` writes to writable shared objects, so a foreign startup
  write to a shared checked global (a constructor storing 7 to
  `int x = 0`) is carried on that transition while `C.InitMem` keeps 0,
  and the checked body reads 7 (C17 6.2.4p3). So there are three
  routes: foreign writes on the open model's first call, which reach
  only shared objects; checked startup in the open trace; or, for the
  closed model, writes reflected in the initial state. A constructor
  that changes a checked global before `main` is the test, asserting
  the write on the transition its route uses (the first `callIn`'s
  operations, or the checked startup step) or, on the closed route,
  that the initial state supplied to `main` holds the constructor's
  value, and the value at `main`'s entry, with a control that removes the modelled write or handoff and
  breaks it (K19).
* `__libc_start_main` calls `main` through
  `int (*)(int, char **, char **)`, while the suite defines both
  `int main(void)` and `int main(int, char **)` (C17 5.1.2.2.1). The
  call through an incompatible type is undefined (6.5.2.2p9), so each
  supported form of `main` needs a defined entry (K10).
* The boundary symbols need address semantics.
  `__init_array_start`/`__init_array_end` and the `__fini_array_*`
  pair (`exit.c`) can coincide or be one past their storage, and
  the weak `_DYNAMIC` of `__init_tls.c` and `dl_iterate_phdr.c` can be
  absent (K11).
* The `__cp_*` labels are code addresses declared as one-byte arrays:
  `pthread_cancel.c` compares the integer addresses of `__cp_begin` and
  `__cp_end` with the saved PC and stores `__cp_cancel`'s address into
  it (K12, MUSL-4).

The profile replaces the driver's freestanding startup with musl's
hosted startup and termination. C17 5.1.2.2.1 and 5.1.2.2.3 specify
the interface to `main` and the termination semantics it must provide,
not musl's CRT, TLS setup or constructor processing.

**No glibc in the image.** The rule is over the link map's
contributing inputs, not over pathnames: every contributing object and
every selected archive member, startup objects included, is a
`lean-cc` unit (by its note) or one of the recorded foreign objects. A
note identifies the compiled unit, not the whole object: a partial link
can combine a noted object with an unlisted host object, and the
result still carries the note. So every allocated contribution of a
noted input must be accounted for by its replayed pieces or by
approved foreign bytes. The checked shared-object path
(`Driver/CheckImage.lean`) is the precedent for the section checks, but
it admits a `.eh_frame` or `.eh_frame_hdr` row as opaque bytes without
attributing it to pieces, when the row lies in a retained output
section of the same name that the loader maps neither writable nor
executable (a read-only `.eh_frame` mapped with the code under
`-z noseparate-code` does not qualify). The linker builds the
image's call-frame sections from every input's CFI, so they are not
any one object's bytes. MUSL-6 states the rule for them: each
relocatable input's CFI records are accounted to that input, and the
linked sections' bytes are checked as the linker's synthesis of them.
An ordinary noted object with CFI is a positive test next to the
mixed-object negative, and a negative whose only unaccounted allocated
contribution is CFI asserts the CFI-accounting diagnostic, and a
third, an otherwise accepted fixture with its approved input records
and map kept but one linked FDE or `.eh_frame_hdr` entry changed,
asserts the synthesis diagnostic. A foreign object is recognised by the content hash of its recorded build
output, not by its name, so a stale host `crt1.o` at the expected path
is refused. An archive is not trusted because some of its members are
noted. The image is static, with no `PT_INTERP` and no `DT_NEEDED`. The
driver has no such check today: it links foreign objects as foreign
code, whatever they are. The check is for ordinary build mistakes (a
stray host object), not a defence against hostile inputs.

**What libc-test's results show.** Each test's record has three
independent fields:

1. whether its image was checked (it must be, in the profile's link);
2. which foreign objects its image contains other than those that only
   startup and termination use (`crt1.o`; `crti.o` and `crtn.o`,
   whose `_init` startup calls and whose `_fini` `exit` calls; and
   `__set_thread_area.o`, whose only caller in a static image is
   startup's `__init_tp`, reached from `static_init_tls`, and which
   sets the FS base (`ARCH_SET_FS`) to the descriptor's address, so the
   `%fs:0` that checked code then reads through `__get_tp` is the
   descriptor's self-pointer; see K20 for that read). The link map
   shows which objects are in the image, not which ones later code
   calls, so "only startup and termination use" holds only for an
   object on a fixed list whose reachability is established
   separately, through foreign code and split assembly routines as well
   as the checked units' call graph, function pointers included. Every other foreign object in the
   image counts, among them the syscall object of 3.5 (A3) and
   `fenv.s`'s `fegetround`. When it cannot be determined, the field
   says unknown, which does not count as empty. Under (A2), a minimal
   executable (`int main(void) { return 0; }`) has field 2 empty
   provided the reachability check confirms that list, and MUSL-6
   tests exactly that; if `__set_thread_area.o` does not qualify, every
   A2 executable is foreign-backed through it;
3. whether it exercises a feature outside the semantics: `setjmp`,
   signals, the floating-point environment beyond the default mode (testing
   status flags, setting a control mode, or running under a
   non-default one, C17 7.6.1p2; clearing or raising flags without
   testing them is not, since the status flags are unobservable to
   checked code, `docs/TRUST.md`'s status-flag premise, as long as no
   later foreign behaviour depends on them, K16's criterion (a
   `fegetenv` stores them, `fenv.s:63`), so
   `feclearexcept(FE_ALL_EXCEPT)` then default-mode arithmetic, or
   `sqrt(2.0)` whose generic body raises inexact, with no such later
   dependence, keeps this field clear, the first foreign-backed through `fenv.s` in field 2, as a
   fixture asserts), threads
   beyond milestone 10's entry, process effects (`fork`, `vfork`,
   `execve`, `popen`, whatever implements them, except C17's `system`
   with a non-null command, 7.22.4.8p2–p3, which reaches
   `posix_spawn` and `__clone`'s child-stack path, `system.c:21` on,
   `posix_spawn.c:198`: it gets a modeled or contracted command
   boundary, a recorded replacement, a tested refusal or a named
   blocker (K8), tested with `system(":")`, since `system(NULL)`
   returns first), a mapping change
   outside 3.5's contract (except the allocator paths of retained C17
   calls, which K9 requires a modeled, avoided, refused or blocked
   route for and which this field may not absorb), or a test of a
   floating-point status flag a substitute raises on purpose (`sqrt`,
   3.5). A value of
   a retained C17 call that a substitute mishandles is not absorbed
   here: it has its decision-72 disposition (the `lround` family, 3.5's `lrint` and `llrint` paragraph).
   Signals and `setjmp` are here because PLAN.md puts them outside the
   theorem; threads, because milestone 10 owns them. None of this
   absorbs a retained C17 entry: a run of a retained C17 function whose
   path reaches one of these mechanisms has a route of its own (a
   modeled or contracted boundary, a recorded replacement, a tested
   refusal, or a named blocker), and O6 lists every such path from the
   call graph. Known members:
   * the allocator's mapping changes (K9);
   * the zone-file mapping: with `TZ` unset, `localtime`, `ctime`,
     `mktime`, and `strftime` and `wcsftime` for `%Z` (unless `tm_isdst < 0`, which gives an empty field first,
     `strftime.c:182–185`), reach
     `do_tzset`, which tries to map `/etc/localtime` read-only and
     shared, falling back to UTC when it is absent or unreadable
     (`__tz.c:135–137`, `__map_file.c:13`; 7.27.2.3, 7.27.3.2, 7.27.3.4,
     7.27.3.5, 7.29.5.1); K9, with a fixture that maps a zone file and
     observes the local time (libc-test's `functional/time` sets
     `TZ=GMT`, `time.c:98`, and takes the text-rule path);
   * file-backed locales: `setlocale` with a name under `MUSL_LOCPATH`
     maps the locale file (`setlocale.c:64`, `locale_map.c:66` and `:78`,
     7.11.1.1p2–p3); K9, with a locale whose translated output tells a
     catalog read from the fallback;
   * `system` with a non-null command (K8, above);
   * abnormal termination: `abort` raises `SIGABRT` through `tkill`
     (`abort.c:11`, `raise.c:6–10`) and an enabled `assert(0)` writes
     its diagnostic and then aborts (`assert.c:4–7`; 7.22.4.1p2,
     7.2.1.1p2). PLAN.md routes `abort` through an external-function
     contract (`PLAN.md:343`), and the target's `.abort` step starts
     from `.wait` (`Open.lean:655`), so under (A2) a terminating system
     call in checked code needs its own handoff, as `_Exit`'s does
     (section 4). The route is a contracted abnormal termination, a
     replacement, a tested refusal or a named blocker, tested by
     `.abort` for a default-disposition `abort()` and the diagnostic
     then `.abort` for `assert(0)`.
   Each member's named test is its modeled or contracted route's; a
   recorded replacement asserts the same observable result through the
   replacement, a tested refusal asserts its diagnostic in place of the
   run (no mapping, command or termination is then expected), and a
   named blocker is recorded, its runs not counting as passes. Field 3 needs an
   affirmative determination that the run stayed in the domain. When
   the run cannot establish that, it says unknown, and an unknown run
   is not a pass; a retained C17 allocation's mapping path is not a
   reason for unknown, since K9 gives each such path a route.

A pass is evidence for `lean-cc` when field 1 holds, field 2 is empty
and field 3 is determined to be not set, under (A2) the image
theorem's assembly prerequisites hold (section 4), the system-call
handoff among them (a target step matching each source event of a
`syscall` executed in checked code, `_Exit`'s `exit_group` included),
and a theorem covers the attributed link. The merge-base `RefinesAt` requires `WF`
of the original units and refines `C.openLTS` over them, and
`WF.noFunAttrs` rejects the live weak aliases every musl program
selects (`__init_tls`, `__libc_start_init`), so passing K5's gates does
not meet its premise. The applicable theorem is over the attributed
semantics (`openInitA`, from a `Resolves` witness, running the resolved
program), with the image's ELF winners, the source resolution, the
initial state and the theorem's interface tied together. Until both
hold a pass is a structural image verdict only. A pass with field 2 or field 3 set is recorded
as foreign-backed or outside the evidence, and both may apply at once.
Under (A3) every test is foreign-backed through the syscall object:
even `int main(void) { return 0; }` selects it, since startup's
`__init_tp` calls `set_tid_address` through it, and MUSL-6 records it
in the minimal A3 link. That is why 3.5 prefers (A2). The record lists every test of
the pinned suite, run or not, and gives the exclusion or omission that
covers each test that did not run (3.5). A reference run of the pinned
suite against a gcc-built musl 1.2.5 comes first. Its failures, for
example `functional/strptime` (`%F`, `%s`, `%z`) and
`functional/mntent`, are not caused by the three exclusions, and each
is resolved by a compatible pin, a recorded fix or Kim's ruling. A
failure that matches the reference never counts as a pass (K13).

**The floating-environment tests** (`docs/design/REAL-CODE.md`, 4.1).
They lack coverage for three separate reasons:

* a test that reads the status flags (`fetestexcept`, C17 7.6.2.5)
  can keep the default control bits throughout, but it reads flags
  across the foreign boundary, and with `FENV_ACCESS` off the test is
  undefined (7.6.1p2);
* a test that sets the rounding direction (7.6.3.2) may enter compiled
  library code under a non-default mode, and the hardware premise is
  about the mode at each transfer into checked code
  (`docs/PROFILE.md`'s premise keeps such an entry out of the
  theorem). With a checked `fesetround`, the first such transfer is
  the return from the foreign `__fesetround(FE_UPWARD)` into the
  checked wrapper, before the test reaches `strtod` or `sqrt`: the
  hardware mode is then not the default the compiler assumed. A
  foreign test can restore the default mode before its next transfer,
  and then that transfer is ordinary. Separately, a C region
  translated with `FENV_ACCESS` off that sets a mode is undefined
  (7.6.1p2). `fesetround(FE_TONEAREST)` sets a
  mode even though the bits stay at their default, while
  `fesetround(-1)` sets none;
* a test under `#pragma STDC FENV_ACCESS ON` (7.6.1) is refused by the
  intake.

Such a test is built by the host's gcc, with the application role's
headers, and linked through the profile's checked link as a foreign
object. Its record has field 3 set: it shows that the `lean-cc`-built
library links and runs with it, and is not evidence for `lean-cc`.
Changing the caller's compiler does not change the library: a test
that sets `FE_UPWARD` and then calls the checked `strtod` or `sqrt`
runs that body in the default-mode profile, which need not honour the
directed mode or raise the flags. Such a test can fail. It is recorded
with the library operation it reached, and a failure is a disposition
for Kim (K16), not a pass. A test that only reads the default rounding mode compiles with `lean-cc`
and stays within the default-mode premise, so field 3 is clear, but it
calls the foreign `fegetround`, so it is foreign-backed (field 2); a
fixture calling only `fegetround()` asserts exactly that record. Building test objects
with gcc is Q7.

## 4. Prerequisites outside the profile

| Need | Where it is fixed |
|---|---|
| `weak` and `alias` intake and checked linking, with the static archive's rules and aliases of static targets (3.4) | the `attributes` unblocker, milestone 4, widened by Q6 |
| checked calls out to foreign callees of seven or eight INTEGER arguments (`__syscall6`'s outlined form, `__syscall_cp_asm`, 3.5) | RC-8 (`docs/design/REAL-CODE.md`, section 6; decision 50's C3) |
| the outbound variadic call of the foreign `__clone` (seven arguments, the seventh on the stack, a callback into checked code), from `pthread_create.c` and the public `clone.c` | no new layout: outbound variadic stack arguments are already supported (`tests/abi/s3-22int-double`, `docs/TRUST.md`'s shared classifier), and the signature passes `SigCovered .outbound`. What remains is `fn-ptr` for the callback's entry, the child-stack transfer and the four-argument paths' read of an unsupplied slot, with a fixture that tells the seventh argument apart; `varargs-defs` for `clone.c`'s own definition (K8) |
| a variadic aggregate argument: `semctl` reads `va_arg(ap, union semun)`, which `functional/ipc_sem` passes for `IPC_STAT` | an explicit variadic-aggregate slice (call and extraction), beyond RC-13's integer, pointer and floating `va_arg` and the fixed-parameter `aggregates` work; until then both sides are Q7's gcc disposition, since the intake checks the caller's aggregate argument before link selection (`Slice.checkVaArgs`, and `ExtVarAggs` in the source semantics): `semctl.c` and `functional/ipc_sem` are built by gcc and the test is outside the evidence. The test checks the union received and the `IPC_STAT` data |
| the other lanes musl's units reach: `aggregates`, `volatile`, `fn-ptr`, `enums-abi`, `abi-domain`, `varargs-defs` (`printf`'s family), `functions` (the unprototyped `__cancel()` call in `pthread_cancel.c`, whose definition has an empty parameter list, and, only on the resolution route of 3.4, the external unprototyped `dummy()` aliases; `__syscall_cp_c` is not a witness, since `weak_alias` redeclares it with `sccp`'s prototype before the call), `floats` (the math substitutes), `frontend` (musl's 11 refusals there: the x87 constraints go with the `long double` exclusion, Q3, and O3; the incomplete tentative definition gets a disposition in MUSL-3's manifest), `provenance`, `jumps`, `complex`, `vla`, `d72-unions`, `d72-sequencing`, `driver`, and the pointer-conversion checks of issue #361 | their unblockers (`docs/design/REAL-CODE.md`, 3.6 and 5.1). The survey records each unit at its first refusing stage, so MUSL-3's manifest is re-surveyed against the selected and patched units once these lift. A decision-72 guard that is narrowed gets REAL-CODE.md's defined-case and remaining-refusal tests |
| the register-variable collision in `Driver.VisAttr.asmLabels` (3.2) | K4, in the PR that admits the units (MUSL-5 or milestone 9's slice) |
| `-ffreestanding`, `-nostdinc` | a lean-c-frontend request (3.1 (a)) |
| musl's eight `-Werror=` names | lean-c-frontend#473 (D2 (a)), through `--capabilities` |
| `-frounding-math` | refused by design (it conflicts with the floating profile). The checked musl units and the `lean-cc` test objects are built without it; the gcc-built musl units keep musl's own flags, `-frounding-math` included (`CFLAGS_C99FSE`), and the gcc-built tests keep libc-test's, which pass it too (3.7) |
| libc-test's bare `-Werror` and `-pedantic-errors` | refused because the frontend cannot honour them (D2 (a) covers only `-Werror=NAME`); the API probes as in 3.7 (Q7) |
| threads | milestone 10 and #371 for coverage (`docs/design/REAL-CODE.md`, 4.4). Their runtime and TLS premises are for the pinned glibc arrangement. musl's own thread runtime (`__set_thread_area`, thread creation and exit, `__init_tls`) needs contracts and entry work of its own, after milestone 10, and its tests stay outside the evidence until then (K17) |
| `__thread` in test units (`functional/tls_init`, C17 6.2.4p4) | TLS admission is through the concurrent entry, even for a one-thread run, together with the linked image's TLS placement check (PLAN.md milestone 9; `docs/design/REAL-CODE.md`, 4.4). Until then such tests are built by gcc (Q7) |
| inline assembly (`syscall_arch.h`, `atomic_arch.h`, `pthread_arch.h`'s `__get_tp`, the two empty barriers; 3.5) | the `asm` unblocker, milestone 9 (3.5 (A2)), with the TRUSTED `asmPlain` change (K14), or the foreign object of 3.5 (A3). Under (A2) the image theorem's own prerequisites also apply: the `AsmContract.allowed` extension (#699), without which `toImage` rejects bound units with an `asmMemory` block, and #293's PR 2 with the image theorem's coverage of the assembly traps it admits (`a_crash`'s `hlt`), as PLAN.md routes them; and a target-side transition for a system call executed in checked code: even `int main(void) { return 37; }` reaches `_Exit`'s inline `SYS_exit_group`, where the source can emit `.exit 37` while an asm block is pending, but `Open.Step.exit` starts from `.wait` and an instruction of checked code runs from `.run`, so the (A2) implementation owns the syscall handoff, matching source and image events are an evidence prerequisite (O6's recorded effects alone do not supply the step), and a nonzero exit status through the model is tested alongside the returning system calls (C17 5.1.2.2.3p1, 7.22.4.4p5). Until they hold, an (A2) image gets a structural verdict only and its tests are not evidence |
| the theorem for an attributed link (3.7's evidence rule): `RefinesAt` is over `WF` original units, which `WF.noFunAttrs` makes exclude musl's live weak aliases | the `attributes` unblocker's checked-link part: a refinement theorem over `openInitA` whose resolution, initial state and interface are tied to the image's ELF winners. Until it holds, every musl link's tests are structural verdicts only (K5) |

## 5. Pull requests

Each is about a day's review or less. None is opened by this document.

1. **MUSL-1: the profile option, design only.** A `docs/DRIVER.md`
   section naming the option and its two roles (3.7). For the
   implementation role it states what changes: the three hidden-library
   checks for its own units, in the static link only, and the crossing
   symbols of O1 (3.2 (a)). It also gives the refusal of an
   implementation-role object in any other link, `-r` included, and the
   inventory of kept builtin nodes, builtins that become calls, and
   checking builtins (3.3). For the application role it states the
   ordered header search and the checking-builtin refusal. For both it
   states what the unit note records and how a separate compile and a
   replay keep the role.
2. **MUSL-2: the frontend requests.** File the freestanding and
   `-nostdinc` request (3.1 (a)), with the replacement system root of
   3.7's application role, with lean-c-frontend, and add it to the
   pin queue. When it lands, its pin PR tests a unit that requires
   `__STDC_HOSTED__` to be defined and 0 (`#if !defined(__STDC_HOSTED__) || __STDC_HOSTED__ != 0` then `#error`, since an undefined name reads as 0, 6.10.1p4)
   in the freestanding compile, replay and `-E` paths and defined and 1 in a
   hosted control (C17 6.10.8.1), a `src/include` wrapper over a public header of
   the same name, a run with `CPATH` and `C_INCLUDE_PATH` pointed
   at host headers, a forced-include control (`-include` of a host
   header, and an absolute `#include`) that must be refused, source-relative
   controls that must pass on all three paths (admitted fixture units
   with the same include layouts as `mallocng/malloc.c` with `meta.h`
   and `glue.h`, `x86_64/fma.c` with `../fma.c` and libc-test's
   `math/cosf.c` with `sanity/cosf.h`; the actual sources, two of which
   keep `FENV_ACCESS ON`, are checked at the preprocessing stage); separately, a wrapper that reaches the public tree
   (`src/include/features.h`), accepted, and one whose quoted path
   leaves the role's roots, refused, plus two headers, one that only the host supplies
   and one that only the frontend's own header directory supplies, with
   the expected result written per path. The host-only header is found
   by ordinary `-E`, compile and replay. The frontend-only one is found
   by ordinary compile and replay but not by ordinary `-E`, which runs
   `gcc -E` without that directory (`hostCpp`,
   `Driver/Build.lean`). Both fail on every profile path. It compares
   `-E`, the compile and a separate link's replay.
3. **MUSL-3: the excluded-sources manifest.** A checked-in list of
   musl 1.2.5's omitted, substituted, patched and foreign sources (3.5),
   with inventories O1 to O6 and O8 to O10 (section 7), each with its completeness
   test. Its own test compares the effective x86-64 static build
   inputs, after musl's override selection, with the manifest's
   dispositions. It includes a case where removing an override would
   select an excluded generic file. The manifest shares RC-5's source
   pin. It does not filter RC-5's survey row, which keeps surveying the
   gcc-configured sources as they are.
4. **MUSL-4: the system-call boundary**, under either option of 3.5,
   after RC-8 and Kim's ruling on the patches (Q4). It holds the
   syscall-only vDSO patch (K7) and each call's recorded effects (O6,
   K9). It settles the `__cp_*` labels (K12). Only under (A3), it also
   holds the outlining patch, its build with the host toolchain, and
   the outlined interface. Its tests cover:
   * a six-operand system call (`mmap`) with distinct, valid values in
     the operand positions under test (a nonzero hint and a nonzero
     file offset, so a swap is visible), asserting all six operand
     values at the system call (under (A3) the sixth comes on the C
     stack) as well as the mapping, a fresh anonymous read-write
     `mmap` at the source level (the route section 3.5 admits),
     asserting the allocation event, the returned pointer's provenance,
     a read of representative bytes before any store (zero on the
     zero-initialised contract route; on the merge-base contract, the
     control, indeterminate; Linux zero-fills
     an anonymous mapping, but `EnvOps.alloc` at the merge base leaves
     the block indeterminate, `Env.lean:289`). Retained `malloc` and
     `calloc` depend on those zeros: a large `malloc` maps fresh memory
     (`mallocng/malloc.c:308–311`) and `enframe` reads `p[-3]` and
     `p[-4]` before writing them (`meta.h:204–205`), and `calloc` returns a
     large allocation without clearing it when `__malloc_allzerop` holds
     (`calloc.c:40–41`, 7.22.3.2p2). So the route is a zero-initialised
     mapping in the contract, an allocator patch that establishes the
     bytes it reads, a tested refusal, or a named decision-72 blocker,
     not outside the evidence; the cases are a large `malloc` through
     the selected allocator asserting the header reads, one whose size
     is not a page multiple once the header is added (`malloc(131053)`,
     which maps 131,073 bytes rounded to 135,168 with 4 KiB pages,
     `mallocng/malloc.c:308–311`, `meta.h:175–178`) followed by `free`,
     asserting the mapped extent, the allocator's accesses within it and
     the unmap of the whole rounded mapping (`free.c:21–25`, 7.22.3.3p2,
     7.22.3.4p2), and a large
     `calloc` through the fast return asserting zero bytes
     and a later access through it, one that writes through its
     buffer (`read`) and one that reads its buffer and produces output
     (`write`); on the stock control (the unpatched allocator under the merge-base
     contract) the header reads meet indeterminate bytes and `calloc`
     takes the fast return; on the selected route the same calls assert
     a defined allocation, zeroed `calloc` storage, the later accesses
     and the whole-mapping release, and the header reads and fast return
     only where the route keeps them (a zero-initialised mapping
     contract keeps both, with zero first reads; an allocator patch may
     remove them, asserting the bytes it establishes); on a refusal
     route the large-allocation calls assert its diagnostic instead, or
     a blocker is recorded;
   * successful `brk` growth for both archive winners (the lightweight
     allocator's first small allocation, `lite_malloc.c:58` on, then a
     second that starts below the old break and ends above it, 3,000
     and 2,000 bytes with 4 KiB pages, with a defined access spanning
     the old break, 7.22.3.4p2, and
     mallocng's metadata area with its `MAP_FIXED` guard,
     `mallocng/malloc.c:58–79`), asserting the placement and the first
     access to the new storage on the stock control and on a route that
     keeps `brk`; on an allocator-replacement route within the mapping
     contract, the same allocations and the access across their extent,
     with no `brk` call; or the selected refusal's diagnostic or blocker
     (K9);
   * under (A3), the outlined `a_cas_p` with K23's one-past witness,
     asserting the stored and returned pointers' block and offset (or
     the route classed outside the evidence, which reaches no retained
     C17 path once K7's patch is in, 3.5), and a check that the patched
     `clock_gettime` makes no `a_cas_p` call;
   * a cancellation-point call with `pthread_cancel.o` selected, which
     observes entry to the eight-argument assembly with distinct
     sentinels in the seventh and eighth arguments, asserting which
     reach `%r8` and `%r9` at the system call, and a cancellation
     fixture that observes the in-range redirect of the saved PC to
     `__cp_cancel`, the inclusive lower bound (a saved PC equal to
     `__cp_begin` redirected, one just below it unchanged) and the
     exclusive upper bound at `__cp_end`, and a cancellation already
     pending at entry, which transfers to `__cp_cancel` with no
     system-call event (K12;
     its run stays outside the evidence);
   * `__clone`'s clone-specific dispositions (K8): the child-stack
     transfer and the seventh-slot load `clone.s` makes for the
     four-argument callers (`posix_spawn`, `faccessat`), with a
     four-argument fixture (on the stock control asserting the
     unsupplied-slot load, on a replacement that removes it its absence,
     on a route that keeps it the recorded treatment of the slot, each
     with the child's transfer and outcome) and the seven-argument
     sentinel fixture, asserting the supplied operand separately;
     the callback entry stays with `fn-ptr` and `clone.c` with
     `varargs-defs`;
   * `clock_gettime` and `sched_getcpu` on their syscall paths, each
     asserting the system-call event (not only the return value), with
     a control on a host whose vDSO the unpatched code would use, where
     the unpatched build shows no system-call event;
   * under (A3), the startup barrier under optimisation, with an
     instrumentation fixture whose barrier returns a different callable
     pointer (under a fixture contract of its own, not the production
     identity contract, with the observed call reaching the returned
     function), so the test fails if the call does not go through the
     result, and an `explicit_bzero` whose buffer the
     checked caller never reads again. A separately compiled barrier
     fixture observes the zeroed bytes, so the test fails if the wipe is
     removed or moved past the barrier.
5. **MUSL-5: the driver option** (MUSL-1's rule), on the compile side.
   Its tests:
   * an implementation-role unit whose hidden declaration and emitted
     hidden symbol of a library name are admitted, and the same unit
     refused in the application role; and, in the application role, an
     unused explicitly hidden reserved declaration that emits no symbol,
     refused with `driver.hidden-library` at the pre-intake stage;
   * a hidden reserved symbol defined and called only by checked units
     (`__init_libc`);
   * a definition hidden only by `-fvisibility=hidden`, which reaches
     the post-emission check (`CUnit.hiddenLibrarySymbol`) on its own;
   * a driver `-r` of an implementation-role object, refused at once,
     and an object combined by a direct `ld -r`, refused by a hosted
     `-static` link;
   * a replay that keeps the role;
   * the checking-builtin fixture compiled with each role and with none
     (3.3, 3.7), and a separate application-role unit that declares and
     calls `__memcpy_chk` directly, which compiles and then gets the
     link's missing-symbol diagnostic;
   * a source-link or model assertion that a selected checked `memcpy`
     body replaces the external contract, with a control that selects a
     recorded foreign definition instead;
   * for K4, a unit with only a register variable and hidden
     visibility, which passes the visibility stage (the assertion is
     that stage's verdict; the compile succeeds end to end only once
     the register-variable slice is present), and the same unit with an
     assembler-renamed declaration added, refused.
6. **MUSL-6: the profile's checked static link** (3.6 (a), 3.7): musl's
   startup objects, no driver startup or default libraries, GNU ld,
   the no-glibc rule over the map's contributing inputs (recorded foreign objects by content
   hash, checked objects by their notes and replayed pieces; 3.7),
   and an archive whose members have unique names. musl's stock
   `libc.a` has two members each named `clone.o`, `free.o` and
   `realloc.o`, and the driver refuses an ambiguous member name in an
   archive with checked records (`Driver/UnitRecord.lean`), so the
   profile's archive step names members by their source path (K18).
   Its tests:
   * a positive test that links a small program against a
     `lean-cc`-built subset of musl and shows that the expected archive
     member was selected and the image check ran;
   * an archive with stock member naming that holds at least one noted
     (`lean-cc`) member, so `memberRecords`' guard applies, and a
     program that forces extraction of a colliding member (`clone.o`),
     refused with its ambiguity diagnostic; the same objects with
     distinct names, accepted;
   * the same approved `crti.o` and `crtn.o` linked in reversed
     order, refused for both `.init` and `.fini` (3.7), beside the
     ordered positive;
   * a negative test that forces extraction of an unlisted archive
     member, and another that substitutes a second musl-shaped `crt1.o`
     with the same transfers and a different recorded build hash, each
     asserting the provenance diagnostic and each otherwise admissible
     (the member passes every other gate);
   * separately, an integration negative that substitutes the host
     glibc `crt1.o`, which calls `__libc_start_main` directly and has no
     `_start_c`;
   * a positive control that has the unlisted member unreferenced. The
     provenance negatives are built so that neither passes at a
     different gate, and a refused link leaves an existing output
     untouched;
   * a static PIE, with neither `PT_INTERP` nor `DT_NEEDED`, still
     refused by the new mode with the profile's own diagnostic (the ELF
     reader already refuses GNU static PIE by `DF_1_PIE`, so refusal
     alone would pass without the profile check);
   * two otherwise approved links, one whose image has only a
     `PT_INTERP` and one with only a `DT_NEEDED`, each refused with its
     own reason;
   * a clean noted object compiled with no role, linked with otherwise
     valid profile inputs, refused with the missing-role diagnostic;
   * a partial link of an application-role object with an unlisted host
     object, refused for its unaccounted bytes;
   * the end-to-end cases of MUSL-5's rule: the direct `ld -r` object
     accepted by the profile's link, `-fuse-ld=lld` refused with the profile's linker-choice diagnostic (asserted, so a missing lld cannot pass the test), a separate
     archive link with a listed foreign reference admitted and an
     unlisted one refused, and a hidden weak winner with and without a
     selected strong override (K5);
   * a foreign object that startup selects and the program also calls,
     including through a function pointer, which field 2 counts;
   * `functional/argv`, a `main(void)` program, a `main` that changes
     `argv[0][0]` and reads it back (C17 5.1.2.2.1p2: the strings are
     modifiable and keep stored values), a `getenv` after
     startup, a run that follows `AT_PHDR`, and a constructor that
     changes a checked global before `main`, as separate acceptance
     cases (K10, K15, K19): the K10 case asserts, in the source link
     or the model, which entry form is called, for `main(void)`, `main(int, char **)`
     and the suite's empty-list definition `int main() {}` (`api/main.c`,
     which specifies no parameters but supplies no prototype,
     6.7.6.3p14; `Slice.checkFunction` refuses an external definition
     without a prototype, `VerifiedCCSpec/Frontend/Slice.lean:2901`, so
     the raw form waits for the `functions` unblocker's admission of an
     external `()` definition, and until then MUSL-7 records a `(void)`
     transformation for the 30 suite files that define `int main()`,
     `functional/basename.c:14` and `regression/strverscmp.c:8` among
     them, while the raw-form fixture establishes only the entry
     dispatch) (a `main(void)` that
     returns zero passes on x86-64 even through the stock
     three-argument call), and the `AT_PHDR` case asserts a consequence
     of a selected header (a non-default `PT_GNU_STACK` size between the initial size and the cap, asserted as the new `__default_stacksize`); and a test whose `main` comes from a
     recorded gcc-built object (Q7), checking that startup reaches it,
     that the image is checked, and that the record is foreign-backed
     (field 2 naming that object);
   * empty and non-empty init and fini arrays, with at least two
     distinguishable callbacks in each non-empty one, asserting forward
     order for the init array and reverse order for the fini array
     (K11);
   * a minimal `int main(void) { return 0; }` whose field 2 is recorded:
     empty under (A2) if the startup list is confirmed, the syscall
     object under (A3);
   * `dlopen` and `dlsym` failure fixtures against the static stubs
     (Q5), each asserting a null result and a non-null `dlerror()`
     (`src/ldso/dlopen.c:6–7`, `__dlsym.c:6–7`);
   * 3.5's memory-function cases, including K6's, and K22's `calloc`
     case.
7. **MUSL-7: libc-test under the profile.** The pinned commit, recorded
   in `tests/MANIFEST` with the archive's checksum, which is verified
   before the tests are inventoried. Then the reference run (K13), the
   run itself, and the per-test record (3.7) with inventory O7. It is
   checked against the pinned suite's inventory: every required test
   built, linked with the check against the program the theorem
   describes (not the interim structural verdict) and passed, and every other test has its
   disposition. The stock recipes mask failures (`.err` ends in
   `|| true`, and a failed compile prints `BUILDERROR` and ends in a
   successful `cat`), so results come from each child's status and
   report of the current invocation and executable, which must agree
   (`regression/raise-race` can exit 0 with a failure diagnostic), not
   Make's (a
   preserved passing report from an earlier run is rejected when the
   current child never ran), with a forced failed compile, a forced failed link and a
   forced failed executable as controls, and an empty report with no
   recorded child execution (as `musl/pleval.err`'s `touch` makes)
   never counts as a pass. The milestone record also carries PLAN.md's three zero
   counts (zero fallbacks, zero validator rejections, zero malformed
   certificates), as `docs/design/REAL-CODE.md`'s exit criteria (item 7)
   require. libc-test source defects found in review are recorded with
   their dispositions, each checked against the pinned source (paths
   under `src/`):
   * `functional/setjmp.c:23` (`r = setjmp(jb)`) and `api/setjmp.c:8`
     (an initialiser) invoke `setjmp` outside C17 7.13.1.1p4–p5: the
     functional test is gcc-built and outside the evidence (or
     rewritten with `switch (setjmp(jb))`), and the API probe, whose
     `lean-cc` object `api/main.exe` links and which Q7 forbids linking
     from gcc, is rewritten with `setjmp` as a controlling expression, while its `_POSIX_C_SOURCE` branch's `int x = sigsetjmp(...)` (`api/setjmp.c:16`) is dormant, since musl 1.2.5 defines no `sigsetjmp` macro (`include/setjmp.h:28` declares a function) and both compilers take the function-pointer arm (`:18`); it is rewritten only for a configuration that defines the macro;
   * `regression/printf-fmt-n.c:23–31` passes `size_t *` and
     `uintmax_t *` to `%zn` and `%jn`, and those values to `%zd` and
     `%jd` (7.21.6.1p7–p9; a patch to the signed types);
   * `regression/raise-race.c:23`'s `handler1`, reached through
     `pthread_kill` (`:70`) on the normal path, increments the
     `static volatile int c1` (`:13`) and, in the child after `fork`,
     assigns the `static volatile int child` (`:14`, `:25`), which 7.14.1.1p5 does not permit
     in an asynchronous handler (only `volatile sig_atomic_t`
     assignment and lock-free atomics); a patch to a lock-free atomic
     counter read in the wait loop and `child` made a `volatile
     sig_atomic_t` (or lock-free atomic) assignment target, or the test
     classed outside the evidence;
   * `functional/tls_align.c:17` accepts an address of zero, which
     passes the alignment mask (`tls_align_dlopen.c:24` likewise); a
     patch requiring a nonzero address before the alignment check, for
     the retained static case (and the loading variant if reinstated);
   * `functional/inet_pton.c:26`'s `tohex` passes an `unsigned char`,
     which promotes to `int`, to `%02x` on the ordinary IPv4 and IPv6
     paths (6.3.1.1p2, 7.21.6.1p8–p9; a patch casting to
     `unsigned int`, with the other format corrections);
   * `regression/raise-race.c:47–51` tests `WTERMSIG` after a normal
     exit (a patch to `WEXITSTATUS`, beside the status-and-diagnostic
     rule);
   * `functional/snprintf.c` and `functional/swprintf.c` pass the `int`
     table operand (`:23`, `:24`) to every unsigned conversion (`%o`, `%x`, `%X`, `%u` and their alternate forms; the unsigned rows
     of `snprintf.c:41–75` and `swprintf.c:42–54`), `swprintf.c:117` and `:119` an `int` to `%lc`, `snprintf.c:173–174` a signed `0` to `%u` (`0u`), `snprintf.c:42` and `swprintf.c:43` use `#` with `%d`, undefined in C17 7.21.6.1p6 (removed from the C17 verdict or recorded as musl-extension cases), `swprintf.c:115` passes a null destination with zero capacity, which 7.29.2.3p2 does not permit as `snprintf`'s 7.21.6.5p2 does (a valid dummy buffer, asserting a negative return and an unchanged buffer), and both
     report `size_t` lengths with `%d` (`snprintf.c:179–181`,
     `swprintf.c:133–135`); `swprintf.c:132` and `:142` pass `sizeof b`
     as the element count (7.21.6.1p7–p9, 7.29.2.3p2; patches to the
     conversion's types, `%zu` and `sizeof b / sizeof b[0]`);
   * `functional/sscanf.c:47` (declared `:22`), `fscanf.c:124` (`:30`)
     and `fwscanf.c:107` (`:37`) pass `int *` to `%o` and `%x`
     (`unsigned int` destinations, `int` kept for `%n`);
   * `functional/vfork.c:34–36` applies `WEXITSTATUS` after `w()`'s
     `-1` sentinel (`:10–21`) without a kind check that stops it, and
     `:44` calls `t_error` in the child after a failed `execl` (the
     test stays gcc-built and outside the evidence; short-circuited
     assertions and `_exit` with a failure status);
   * failure paths that use a producer's output after it failed:
     `functional/ipc_shm.c:70` and `:93` test `shmat` against 0, not
     `(void *)-1`; `ipc_sem.c:119`, `ipc_msg.c:126`, `ipc_shm.c:116`
     (`T` reports and continues, `:17–20`) and
     `regression/fflush-exit.c:32` (`ASSERT` likewise, `:12–16`) read
     the status after a failed `waitpid`; `functional/fcntl.c:35` and
     `:43` retry only `EINTR`, and the second can reuse the first
     child's status; `functional/spawn.c:30–38`, `ipc_msg.c:102–104`,
     `regression/fflush-exit.c:34–35`, `regression/fgets-eof.c:14–17`
     and `functional/dlopen.c:16–20` and `:42–48` continue after a
     failed `pipe` or `posix_spawnp`, `msgrcv`, `pread`, `fmemopen` or
     `fgets`, and `dlsym` (C17 6.3.2.1p2, 6.5.3.2p4, 7.1.4p1); each
     dependent path stops on failure, keeping the diagnostic;
   * the same class at further sites: `functional/socket.c:39` and
     `:47` test a flag bit of a possibly failed `fcntl`, and `:30–31`
     reads `buf[0]` after a failed `recvfrom`; `functional/vfork.c:56–58`
     and the kill path after it (`:60–65`) decode an unchecked status;
     `functional/argv.c:11–13` reads `argv[1]` after a bad count; the
     IPC tests read `IPC_STAT` output after a failure (`ipc_sem.c:58`,
     `ipc_msg.c:55`, `:75`, `ipc_shm.c:52`, `:72`);
     `regression/raise-race.c:67–75` uses the thread after a failed
     `pthread_create`; and the DSO tests call a failed lookup
     (`functional/dlopen.c:24–27`, `tls_init_dlopen.c:11–21`,
     `regression/tls_get_new-dtv.c:18–19`; omitted under Q5 unless
     reinstated). Each of these paths
     runs only after the test has already reported a failure, so no
     pass reaches it; the class disposition is that MUSL-7's
     status-and-diagnostic rule records such a run as failed, and the
     recorded patch gates each dependent use on success;
   * error diagnostics with the wrong variadic types: the IPC tests
     report `uid_t` with `%d` (`ipc_sem.c:59–60`, `ipc_msg.c:56–57`,
     `ipc_shm.c:53–54`), `ipc_msg.c:71` and `:76` unsigned long counts
     and `ipc_shm.c:58` a `size_t` with `%d`, `dlopen.c:47` `int *`
     with `%p`, and the IPC tests also `gid_t` with `%d`, the literal
     `0666` with `%o`, `ipc_sem.c:64` `sem_nsems` and `ipc_msg.c:61`
     `msg_qnum` with `%d` (7.21.6.1p7–p9; matching conversions, `void *` casts);
   * `functional/clocale_mbfuncs.c:47` calls `wcschr(map+1, i)` on the
     `wchar_t map[257]` (`:15`) before `:57` stores the terminator in
     `map[256]`. `map[1]` to `map[255]` hold `btowc` results (`:29`),
     which are never zero, so no established null wide character bounds
     the search: with no earlier match it reads the unset `map[256]`
     and can run past the array (C17 7.29.4.5.1p2, 6.5.6p8). The patch moves `map[256] = 0` before
     the loop at `:46`;
   * the truncation and zero-capacity checks leave bytes unobserved:
     `functional/snprintf.c:153–155` and `swprintf.c:129–131` check the
     string and `b[5]` but not `b[4]`, the first element outside a
     capacity of 4, `snprintf.c:150`'s `snprintf(b, 0, "%.0s",
     "goodbye")` checks only the return, and `swprintf.c:121–124`'s UTF-8
     `%s` cases check the return and `b[0]` only (7.21.6.5p2,
     7.29.2.1p8, 7.29.2.3p2; patches checking the suffix from `b[4]`,
     an unchanged sentinel buffer, and the complete results with their
     terminators);
   * `regression/scanf-nullbyte-char.c:10–13` checks the return and
     `dst[1]` but not `dst[0]`, so a scanner that reports one assignment
     and writes nothing passes (a patch also asserting `dst[0] == 'b'`,
     7.21.6.2p10, p12);
   * `functional/strtod.c:70` compares with `!=`, so `"-.00000"`
     (`:14`) converted to positive zero passes, and it never checks
     `p`, so a conversion that leaves `*endptr` unset passes every row
     (a patch checking `signbit` for the zero rows and the end pointer
     for the fully consumed inputs, 7.22.1.3p4 and p7, 7.12.3.6).

   musl baseline behaviour found in review, recorded with the reference
   run: `system(NULL)` returns 1 without checking for a command processor
   (`system.c:21`, 7.22.4.8p2), so the profile's environment provides
   `/bin/sh`; and mallocng's `aligned_alloc` accepts an alignment of zero
   (`aligned_alloc.c:7`, `(0 & -0) == 0`), where 7.22.3.1p2 requires a
   null return, with a fixture `aligned_alloc(0, 16)` under a controlled successful
   underlying allocation, asserting a non-null result on the stock
   control and, if the patch set adds a guard, a null return on the fix. `fgetws` stores the terminator
   (`fgetws.c:20`) when end-of-file comes before any character, which
   7.29.3.2p3 says leaves the array unchanged, and when an invalid
   UTF-8 lead byte follows a stored character (the bytes `A`, `0xFF`),
   which the reader reports as `WEOF` without setting the error flag
   (`fgetwc.c:34–40`), it returns the array, not a null pointer
   (`fgetws.c:21–25`, 7.29.3.2p3; with the invalid byte first, `p == s`
   and stock musl already returns null), so that input is the
   regression, with null required on the corrected route; and
   `fgetws(b, 1, f)` on a readable stream stores the terminator and
   returns null though it read nothing and met neither end-of-file nor
   an error (`fgetws.c:10–25`, 7.29.3.2p2–p3), with a fixture that also
   checks the next character is still available; each gets a fixture
   with a sentinel-filled buffer, run on the stock control (asserting
   the recorded stock behaviour) and, where the patch set corrects it,
   on the fix, asserting the C17 outcome: null with the array
   unchanged; null; `b` returned holding an empty string, with the
   next character still available. `fgetws` also returns null after a
   successful read when the stream's error indicator was already set
   (`fgetws.c:21`), where 7.29.3.2p3 asks about an error during the
   call; the baseline adds that case (stock: null; corrected: the line).

MUSL-5 and later wait for the `attributes` unblocker (with Q6) and for
the frontend's freestanding support. MUSL-4 also waits for RC-8 and Q4,
and MUSL-6 for Kim's rulings on the patches (Q1, Q2, Q3, Q4, Q7, Q8). MUSL-1 and
MUSL-2 wait for nothing. MUSL-3's manifest and its source-level
checks wait for nothing either. Its inventories complete only later:
O2 needs the frontend's freestanding support (MUSL-2's pin), since
the intake refuses the profile's flags today; O7's upstream target
census can run now, while its application-role compiles and replays
need the header isolation of the same pin, and O1, O3 and O6
need the choice between (A2) and (A3) (Q4), which decides what is
foreign. Each is regenerated when its prerequisite lands.

## 6. What this document does not decide

The questions for Kim, each self-contained. All of them touch PLAN.md's
exclusions or musl's sources.

**Q1. Generic C files in place of the arch-specific ones (3.5).** Four
non-`long double` C overrides in `src/math/x86_64` (`fabs`, `fabsf`,
`sqrt`, `sqrtf`) and the three string `.s` files have portable generic
replacements in musl.
* (a) Substitute the generic files and record each substitution, as an
  exclusion of the arch-specific source. Tests lost: none. Tests that
  read the flags `sqrt` raises are classed as in 3.7.
* (b) Treat substitution as a change that needs PLAN.md's wording
  first. Same tests, after a PLAN.md PR.
* (c) Neither: exclude the files and their functions. Tests lost:
  every executable, since the mandatory `__init_tls` member's
  `__copy_tls` refers to `memcpy`, unless startup's copy is replaced;
  with a replacement, `fabs` and `sqrt` and their `f` forms, and every
  test using `memcpy`, `memmove` or `memset`, which is most of the
  suite.

Recommended: (a). The `lrint` family and `fma`/`fmaf` are not
substituted. They are gcc-built foreign objects (Q7).

**Q2. Hidden symbols across the foreign boundary (3.2).** The set is
inventory O1: for example `__clone`, `__set_thread_area`,
`__unmapself`, `__syscall_cp_asm` and `__fesetround`, defined in
musl's assembly and called by `lean-cc` units, and `__restore_rt`,
whose address `sigaction.c` passes to the kernel.
`C.Linked.ResolveOK.visDef` refuses a checked use of one that no
checked unit defines (an alias counts); `visDefB` on the original units
refuses it unless a checked unit has a body under the symbol, for a
function, or an object definition of it, for an object (a weak function
alias such as `__syscall_cp_c` does not count); `WF.visDef` of the
resolved units sees cleared attributes in a non-plain link, and only inert unused hidden declarations in a plain one (3.2). The image check
refuses the hidden references the calls emit unless a checked unit has
a strong hidden definition (3.2). (A
foreign reference to a checked strong hidden definition, such as
`__syscall_ret`, needs no additional patch once the implementation-role exemption applies. The checked weak winners, such as
`__dlsym`, are K5's, not this question's.)
* (a1) A recorded patch to musl that drops their hidden visibility at
  every site O1 finds, for the entries whose disposition is the patch
  (not `__syscall_ret`'s or `__dlsym`'s, 3.2). There is no run-time effect in a static
  executable. Tests lost: none.
* (a2) A TRUSTED change to both source premises (`ResolveOK.visDef`,
  `WF.visDef`) and the image check that admits a
  hidden symbol across a recorded foreign object's boundary. Tests
  lost: none, but it changes a trusted premise.
* (b) Leave out the units that use them. Tests lost: threads, signals,
  `fenv`, `setjmp` and `vfork`, all foreign-backed anyway, plus
  `__init_tls`, which every executable's startup needs, so in effect
  every test.

Recommended: (a1).

**Q3. `long double` inside ordinary stdio, stdlib and the suite (3.5,
3.7).** Seven musl units are affected (six use `long double` behind ordinary entry points; `strtod_l.c` only in the excluded `strtold_l`): `floatscan.c`,
`strtod.c`, `wcstod.c`, `strtod_l.c`, `vfprintf.c`, `vfwprintf.c` and
`vfscanf.c`. libc-test's `mtest.o` and API probes mix it in too.
* (L1) Omit them as `long double` code. Tests lost: every test that
  formats or scans a floating value or calls `strtod`, `strtof` or
  `wcstod`, any test whose program links `printf`'s family (a large
  share of the suite), the math tests that use `mtest.o`, the whole
  `api/main.exe`, and every musl unit and test that classifies a
  `float` or `double` with `<math.h>`'s macros (their `long double` arm
  is refused).
* (L2) A recorded patch to musl that computes in `double` and drops
  only `strtold`, `wcstold`, `strtold_l` and the `L` length modifier,
  and makes `<math.h>`'s classification and comparison macros' last arm
  the `double` one (without that, every unit that classifies a `double`
  is refused). It also changes the public `<tgmath.h>`: it removes the
  `long double` selection and result-type machinery and the
  type-generic `nexttoward`; and it changes `vfwprintf.c`, which
  generates an `L` format for an ordinary `double`, and removes
  `vfwscanf.c`'s excluded capital-`L` path (its `double *` conversion
  already forwards with `l`; its `va_arg` mismatches are O8's). Plus a recorded patch to libc-test that moves the `long
  double` helpers and probes into units of their own, including
  `api/tgmath.c`'s `nexttoward` probe, which has `double` operands but
  fails with `#error` without the macro. Tests lost: those of the
  dropped `long double` entry points, the `long double` functions,
  which PLAN.md excludes anyway, and that `nexttoward` probe.
* (L3) Admit `long double` in the intake. Tests lost: none only if the
  ABI format, extended-precision lowering and the x86-64 `long double`
  assembly files' disposition come with it (3.5); it changes PLAN.md's
  language scope.

Recommended: (L2).

**Q4. Inline assembly in musl's internal headers (3.5).** This covers
`syscall_arch.h`, `atomic_arch.h`, `pthread_arch.h`'s `__get_tp` and the
two empty barriers. Under (A2) or (A3), a recorded patch also makes the
system calls syscall-only (the vDSO, K7), so that part of the ruling is
needed with either; (A1) with a replacement startup would need the same
disposition.
* (A2) Wait for milestone 9's inline-assembly slice. Tests lost: none,
  but the musl build waits for it, and its runs count as evidence only
  once the image theorem admits the assembly (#699, and #293's PR 2
  for the traps, section 4).
* (A3) A recorded patch that outlines them into one foreign object
  built by the host toolchain (MUSL-4, after RC-8). Tests lost: none, but every test is then
  foreign-backed through the syscall object, which startup itself
  calls (3.7), and the outlined `a_cas_p` has boundary coverage only with a
  pointer-preserving boundary rule for it (3.5, K23).
* (A1) Exclude the units that reach it. Tests lost: every test, since the
  mandatory startup reaches inline assembly too, unless a replacement
  startup is written. With one, nearly all, since `__pthread_self` and
  the system calls are everywhere.

Recommended: (A2) if the slice is ready when the build is reached, else
(A3).

**Q5. Tests that need a shared object to load (3.5, 3.6).** The static
library form builds no dynamic linker.
* (a) Omit these tests, listed in the record, and treat the omission as
  covered by "assembly sources". Only part of the dynamic linker is
  assembly (`dlsym.s`, `tlsdesc.s`). The top-level `ldso/` is C, which
  is why this needs a ruling of its own. Tests lost: the dynamic variants
  (`functional/tls_align.exe`, which links `tls_align_dso.so`; its
  `-static` variant, which uses the `.o`, is kept, and since the stock
  Makefile makes each `*-static.err` depend on the ordinary `.err`, the
  record's runner drops that edge or runs the static executable
  directly, and MUSL-7 asserts it runs with neither the dynamic
  executable nor its DSO built) and the run-time
  loading tests (`dlopen`, `tls_align_dlopen`, `tls_init_dlopen`,
  `tls_get_new-dtv`), recorded as two separate lists. The suite has no
  standalone test of the static stubs' failure paths, so MUSL-6 adds
  `dlopen` and `dlsym` failure fixtures.
* (b) The same omission, through a PLAN.md change that names it.
* (c) Build the shared `libc.so` (3.6 (b)) first. Tests lost: none, but
  it waits for the shared-object design.

This design recommended (b), since the omission is by capability
rather than by source. Kim chose (c) (ledger 190), which settles Q5:
the five tests run against a shared `libc.so`, whose design is
`docs/design/MUSL-SHARED.md`.

**Q6. Aliases of static targets (3.4).** `Linked.AliasOK` admits a kept alias
only of an external target, and musl's startup, exit and cancellation paths
alias statics.
* (a) A TRUSTED widening of `Linked.AliasOK`, with the intake and
  checked linking, to internal-linkage targets. `aliasable` and the
  shadowing conjunct are stated for external targets (section 8.1), so
  the widened predicate identifies an internal target by its defining
  unit and symbol (the alias's own unit): that unit defines it (a
  body, or an object definition), not itself an alias and not dropped,
  and resolution uses that unit and symbol throughout, so no
  spelling-based shadowing check applies in any unit, since other
  units' identifiers of the same spelling are distinct entities (C17
  6.2.2p3). musl needs this: `exit.c`'s `__funcs_on_exit` aliases its
  `static dummy`, and startup, which declares `__funcs_on_exit`
  through `libc.h`, has a `static dummy` of its own; so do
  `__funcs_on_quick_exit`, `__env_rm_add` (`putenv.c`, `unsetenv.c`,
  `clearenv.c`), `__vm_wait` (`mmap.c`, `mremap.c`, `munmap.c`),
  `__aio_atfork` (`fork.c`, `_Fork.c`) and `__aio_close` (`close.c`,
  `__stdio_close.c`) when their weak aliases win. The alias's own
  conjuncts (external linkage, no section, `strongCount`, not `main`)
  stay, and the external-target route keeps the existing shadowing
  check. O5 checks every alias against it, and a two-unit source-model fixture (an alias of unit A's `static`, unit B with a same-spelled `static` of its own) asserts that a reference to the alias, one in a static initialiser included, denotes A's object while B's direct reference denotes B's, and the corresponding function case (an alias of A's `static` function, B with a same-spelled `static` function) asserts the called body and the stored function pointer's identity (C17 6.2.2p3, 6.5.9p6). Tests lost:
  none.
* (b) A recorded patch to musl that gives each target (inventory O5)
  external linkage under a hidden reserved name. Tests lost: none, but
  it patches many files and adds hidden reserved names subject to
  3.2's library-name rules, through the implementation-role exemption.
  They join Q2's foreign-boundary set only if O1 finds a foreign
  crossing: foreign references still name the original aliases
  (`_fini`), not the new target names.
* Neither: no musl program links, since startup needs `__init_tls` and
  `__libc_start_init`. Every test is lost.

Recommended: (a).

**Q7. C built by gcc inside the milestone's verdict (3.5, 3.7).**
`docs/design/REAL-CODE.md`'s exit criteria ask that every C object be
`lean-cc`'s apart from recorded exclusions. This design builds some C
with gcc:
* musl units: `fma`, `fmaf`, `ilogb`, `ilogbf`, `nearbyint`,
  `nearbyintf` (the `FENV_ACCESS` pragma), the `lrint` family, the
  nonlocal-transfer units, and `crt1.o`'s C part, `_start_c`
  (`crt/crt1.c`), which every test links;
* test objects: `functional/setjmp` (which covers `sigsetjmp` too) and
  the `vfork` test, `functional/ipc_sem` (with the musl unit `semctl.c`)
  until the variadic-aggregate slice (section 4), the
  floating-environment tests, the TLS tests until their admission, and the API probes' gcc compile with `-Werror` and
  `-pedantic-errors`.
* conditional on the routes chosen: under (A3) the outlined object of
  3.5 (selected by every executable), and under (L2) any retained
  stdio unit given a foreign ABI boundary for its `va_arg` fetches
  (O8), the `lround` family if MUSL-3 chooses the gcc route for it
  (3.5), and any non-stdio unit O8 makes foreign (`mremap.o`). The
  note names the selected units, in the approval and in the test
  record, when their route is chosen. The API
  probes' gcc compiles are diagnostic only and put no object in any
  image.
* (a) Accept them as recorded foreign objects. Field 2 counts each one
  a test's link selects, except `crt1.o`, which is on 3.7's startup
  list; field 3 depends on the run. Q7 adds no omission among the tests otherwise retained (Q3 and Q5 omit some). This
  needs a PLAN.md note naming them, since they are not among the three
  exclusions. Tests lost: none.
* (b) Omit the additional gcc dispositions and their tests instead;
  the nonlocal-transfer objects and tests stay under their own
  exclusion (3.5). Tests lost: every executable,
  since every one links `crt1.o`, whose `_start` calls `_start_c`,
  unless a `lean-cc`-compiled `_start_c` replaces it (it is three lines
  of C, so that is the likely course). With that replacement, the
  `fma`, `ilogb`, `nearbyint` and `lrint` families, the
  floating-environment tests, the TLS tests, `functional/vfork`,
  `functional/ipc_sem` until the variadic-aggregate slice, and the API probes' diagnostic
  checks. That list holds under (A2) with none of the conditional gcc
  dispositions selected. Under (A3), checked startup still calls
  `set_tid_address` through the outlined gcc object, so removing it
  loses every executable whatever replaces `_start_c`. Each selected
  conditional disposition adds its object's link dependents: a gcc
  `vfprintf`, `vfscanf` or `mremap` (O8) loses every test that links
  it (most of the stdio tests, and `realloc`'s callers), and a gcc
  `lround` family (3.5) the tests that call it. The record lists them
  per selected route.

Recommended: (a).

**Q8. A small patch to the generic `memmove` (3.5).** It returns `d`
when `n` is 0, and chooses the copy direction by comparing the
addresses as `uintptr_t`, instead of the undefined `d < s` of two
distinct objects (also reached by overlapping union members).
* (a) Apply it, recorded. Tests lost: none.
* (b) Build `memmove` with gcc as a foreign object. Tests lost: none,
  but every test whose link selects the `memmove` member is then
  foreign-backed (field 2 counts selected objects, not calls; field 3
  may still be unknown, 3.7).

Recommended: (a).

A shared `libc.so` (3.6 (b)) is required by Q5 (c); its implementation
is proposed in `docs/design/MUSL-SHARED.md`.

## 7. Known boundary problems and inventory obligations

Each problem has an owning PR, which must settle it or send it to Kim.
Each inventory has a completeness test in its owning PR: the test
compares the inventory with what it is computed from, and fails if the
two differ. All the reference builds named here use gcc, the pinned
musl and the profile's configuration.

| | Problem | Source site | Owner |
|---|---|---|---|
| K1 | aliases of static targets | `src/env/__init_tls.c`, `src/env/__libc_start_main.c`, `src/exit/exit.c`, `src/thread/__syscall_cp.c`, `src/process/fork.c`, among others (O5 lists them all) | Q6, then the `attributes` unblocker |
| K2 | hidden symbols across the foreign boundary | O1 | Q2; the (a1) patch in MUSL-3, the (a2) TRUSTED change in its own PR, the final-link acceptance in MUSL-6, the compile-side exemption and replay in MUSL-5 |
| K3 | `long double` inside ordinary units and test objects | O2, O7 | Q3, MUSL-3, MUSL-7 |
| K4 | `VisAttr.asmLabels` counts a register variable as an assembler label | `Driver/VisAttr.lean`, `arch/x86_64/syscall_arch.h` | MUSL-5 or milestone 9's slice |
| K5 | the image check demands a strong hidden definition, while musl's selected winners can be weak; and the original-unit `visDefB` needs a body under each hidden symbol a unit calls, while musl's startup and exit winners (`__init_tls`, `__libc_start_init`, `__funcs_on_exit`, `__libc_exit_fini`, a fallback `__init_ssp`) and `___errno_location`, which the internal `errno` macro calls (`src/include/errno.h:9–12`, aliased at `src/errno/__errno_location.c:9`), are weak aliases (MUSL-6 has a case where a checked internal caller sets `errno`, an overflowing `strtol` through `intscan.c:84`, with a decimal input beyond `ULLONG_MAX` (`"18446744073709551616"`, since `"9223372036854775808"` sets `errno` at `:92` instead), asserting `LONG_MAX`, `errno == ERANGE` (C17 7.22.1.4p8) and the store at `:84` and that its hidden reference selects the checked `___errno_location` and passes the source and image gates; an application's `errno` uses the public `__errno_location` and does not exercise K5) | `VerifiedCC/Target/ImageCheck.lean` (`visProblems`); `src/env/__init_tls.c`, `src/env/__libc_start_main.c`, `src/ldso/__dlsym.c`; `src/thread/__syscall_cp.c` (the weak `__syscall_cp_c`, the winner unless `pthread_cancel.o` is extracted) and `src/thread/pthread_cancel.c` (the strong one); `src/exit/exit.c`; `Driver/CLinkCheck.lean` (`visDefB`); `VerifiedCCSpec/Target/X64/Open.lean` (`extNamesOf`, `objsOf`), `ImageCheck.protosOf` (the foreign interface built from the original units' `funDefs` and `objDefs`) | the acceptance rule for a selected checked weak hidden winner, at both the original-unit source check and the image check, designed in MUSL-1 and implemented in MUSL-6's checked static link (or a recorded source disposition); MUSL-6 asserts the three source verdicts and the image check's for a minimal static program's live hidden aliases, a winner-aware foreign interface and prototypes (a checked function alias winner absent from it and present when a foreign override wins; a foreign override's object present with its size, alignment and placement), a disposition for a foreign weak winner over a checked weak definition (`weakTies`; `timer_create.o`'s `__pthread_tsd_run_dtors`): an order that enforces the checked winner, with a refused foreign-winner image, or a reviewed resolution rule giving both models the actual winner, a disposition for two foreign call names at one address if `mremap.o` is foreign (`extInj`; `mremap` and `__mremap`, tested with both spellings referenced), and records the minimal program's tests as structural until the attributed-link theorem of section 4 holds, and the verdicts for a selected checked weak definition, a checked strong override and a foreign strong override |
| K6 | the generic copy loops lose pointer provenance in the model, `memccpy`'s word and byte paths included (`memccpy.c:25–26`, `:30`) | `src/string/memcpy.c`, `src/string/memmove.c`, `src/string/memccpy.c`, `docs/C-SEMANTICS.md` (*Pointers through bytes*) | MUSL-6: preserve provenance, or a semantic or source fix, an intake refusal that keeps the case out (with its code and a test), or an explicit "blocking" follow-up under decision 72's procedure (`docs/C-SEMANTICS.md`); recording the limitation alone is not enough |
| K7 | the vDSO entry | `src/internal/vdso.c`, `src/time/clock_gettime.c`, `src/sched/sched_getcpu.c` | MUSL-4 (the syscall-only patch, under either option, which also removes `clock_gettime`'s `a_cas_p` swaps, `clock_gettime.c:24`, `:41`, `:51`, so `time`, `timespec_get` and `clock` reach no `a_cas_p`; K23) |
| K8 | the outbound variadic call of the foreign `__clone`, with a stack argument and a callback; and its four-argument calls, for which `clone.s` still loads the seventh slot `8(%rsp)` the caller did not supply (Linux ignores the operand for those flags) | `src/thread/pthread_create.c`, `src/linux/clone.c`, `src/unistd/faccessat.c`, `src/process/posix_spawn.c`, `src/thread/x86_64/clone.s` | `fn-ptr` and the clone-specific obligations (callback, child-stack transfer), on the existing outbound variadic stack layout, with a disposition and a fixture for the four-argument path besides the seven-argument sentinel one, both in MUSL-4; `varargs-defs` for `clone.c`; and C17 `system` with a non-null command, which reaches `posix_spawn`'s `__clone`: a modeled or contracted command boundary, a recorded replacement, a tested refusal or a named blocker, with `system(":")` as the test, returning 0 on a boundary or replacement route, the refusal's diagnostic on that route, and the blocker recorded against the test otherwise (3.7, field 3) |
| K9 | mapping changes beyond a fresh read-write `mmap` and a whole `munmap` | `src/mman/mmap.c`, `src/thread/pthread_create.c` (the `PROT_NONE` guard), `src/malloc/mallocng/malloc.c` (`PROT_NONE` and `mprotect`, `:82–92`; `brk`, `:58–79`), `src/malloc/lite_malloc.c` (`brk`, `:58–70`, and the allocation spanning the old break), `src/malloc/mallocng/realloc.c` (`mremap`, `:28–34`), `src/time/__map_file.c` (the zone file, from `__tz.c`), `src/locale/locale_map.c` (locale files), `VerifiedCCSpec/C/Env.lean` | MUSL-4 (O6): for the paths a retained C17 call reaches (`malloc`'s metadata fallback, `realloc`'s `mremap`, the `brk` routes, the zone-file mapping of `localtime` and its relatives, `setlocale`'s file-backed locales), a modeled boundary operation, an allocator path inside the contract, a tested refusal, or a named blocking follow-up, not field 3 alone; the other mapping changes are field 3 |
| K10 | `main` called through an incompatible type; and the foreign CRT's transfers (`_start`'s call of `_start_c`, the `main` pointer passed to `__libc_start_main`, the call of `__libc_start_main`) and the entry address, bound by relocation and the link map, which link options such as `--wrap=main` can redirect while the input objects stay approved | `src/env/__libc_start_main.c`, `crt/crt1.c`, `Driver/CheckImage.lean` (the freestanding path's separate destination check) | MUSL-6: a defined entry for each supported form of `main`, and a check that the linked entry and every CRT transfer from `crt1.o`'s `_start` through `_start_c` to `__libc_start_main` and `main` agree with the approved contributions and the model's selected entries (the redirecting options refused), with a negative per transfer that rebinds it with approved inputs, `_start` to `_start_c` included |
| K11 | the address semantics of the init, fini and `_DYNAMIC` boundary symbols | `src/env/__libc_start_main.c`, `src/exit/exit.c`, `src/env/__init_tls.c`, `VerifiedCCSpec/Target/X64/Open.lean` (`declsFit`: the coincident start and end of an empty array cannot be two disjoint pointer-sized declared objects), and the trusted source-link gates in `VerifiedCCSpec/C/LinkAttrs.lean`, each with its own antecedent (section 8.1): `Linked.ResolveOK.ldRefs`, which applies because the musl link is not plain (`ldRefOK` on every external declaration, used or not, which rejects `_DYNAMIC`, in `ldAssigned`, and init and fini bounds without a qualifying definition), `ResolveOK.ldAssign` (non-plain only: no entity, the ordinary `extern weak hidden` declaration of `_DYNAMIC` included, is named in `ldAssigned`), `ResolveOK.ldEnv` (unguarded, over `usedExt`, whose `liveUsedSyms` include bodies and the `.addr` entries of retained flattened initialisers but not typed-only references: it forbids recording a used `_DYNAMIC` as undefined), and `C.Linked.WF.visDef` and `C.Linked.ResolveOK.visDef` (both unguarded, both for the live hidden declarations, which have no checked definition). There are two C sites: `__init_tls.c` and the static `src/ldso/dl_iterate_phdr.c`, whose own weak hidden declaration and reference reach a program that selects `dl_iterate_phdr` (its `AT_PHDR` read and callback forwarding also exercise K15); the foreign `crt1.o`'s `lea _DYNAMIC(%rip)` is a third, assembly, reference. The disposition covers all five gates at both C sites, with the retained unresolved reference accepted at both source-link stages, or a recorded patch removes the declarations and references from both C units (the CRT's assembly reference is then accounted for separately). The stock static link, where the weak `_DYNAMIC` is undefined, is a test that distinguishes a retained unresolved weak reference from a fixture that erased it, with a link that selects `dl_iterate_phdr`; under the patch route it is the stock control, and the patched link asserts that neither C unit keeps the declaration or reference and that the CRT's reference is accounted for; the image check refuses both retained routes independently of the source gates (`visProblems`: the GNU-local init and fini bounds get `hiddenByReference` after the implementation-role exemption, an unresolved hidden `_DYNAMIC` gets `hiddenUndefined`), so the disposition covers the image visibility verdict too, asserted separately from source admission | MUSL-6 (the source rule, target placement and the image visibility verdict) |
| K12 | the `__cp_*` code labels declared as one-byte data objects: `__cp_begin` and `__cp_end` compared as integers, `__cp_cancel`'s address stored into the saved PC | `src/thread/pthread_cancel.c`, `src/thread/x86_64/syscall_cp.s`, `VerifiedCCSpec/Target/X64/Open.lean` (`declsFit`: a declared object must lie in a foreign non-text piece, which a label in `.text` does not) | MUSL-4 |
| K13 | the suite's baseline failures against a gcc-built musl | the reference run | MUSL-7, Kim for each failure |
| K14 | `C.Linked.ResolveOK.asmPlain` requires `Linked.plain` for a unit with a nonempty assembly template | `VerifiedCCSpec/C/LinkAttrs.lean`, `src/thread/__syscall_cp.c` | milestone 9's slice (TRUSTED), under (A2) |
| K15 | the handoff of the kernel's initial stack (arguments, environment, auxiliary vector) and of the storage reached through it (`AT_PHDR`'s program headers) to checked code | `crt/crt1.c`, `src/env/__libc_start_main.c`, `src/env/__init_tls.c`, `VerifiedCCSpec/C/Env.lean` (`EnvSpec.imageArea`), `VerifiedCC/Target/Elf.lean` | MUSL-6 |
| K16 | gcc-built tests that enter checked library code with a non-default control mode, or whose later foreign behaviour depends on status flags checked code left (`docs/TRUST.md`'s two floating-point premises); setting or clearing a flag before the call is neither, and testing flags or setting a control mode stays field 3's (7.6.1p2) | the floating-environment tests | MUSL-7, Kim for each failure |
| K17 | musl's own thread and TLS runtime under the concurrent theorem | `src/thread/x86_64/__set_thread_area.s`, `src/thread/pthread_create.c`, `src/env/__init_tls.c` | a follow-on design after milestone 10 |
| K18 | duplicate member names in the stock `libc.a` (`clone.o`, `free.o`, `realloc.o`) | `Makefile` (the archive rule), `Driver/UnitRecord.lean` (`memberRecords`) | MUSL-6 |
| K19 | startup's writes before `main` (`__init_libc`, init-array callbacks) and the initial source state: the initial source memory (`C.InitMem`) holds the globals at their declared initialisers; the closed model's boot carries no memory operations, while the open model's first `callIn` carries the environment's writes to shared objects (`Step.callIn`); the routes are foreign writes on that first call (shared objects only), checked startup in the open trace, or, for the closed model, a new initialisation relation | `src/env/__libc_start_main.c`, `C.InitMem` (`VerifiedCCSpec/C/Program.lean:750`), `docs/TRUST.md` (the startup initialisers, `:3196`) | MUSL-6 |
| K20 | `__get_tp`'s read of `%fs:0` (the descriptor's self-word, with no memory operand or `"memory"` clobber) in sequential code under (A2), which every evaluated access to `errno` reaches through `__errno_location` or the internal `___errno_location` | `arch/x86_64/pthread_arch.h`, `src/env/__init_tls.c` (the state startup leaves), `VerifiedCCSpec/C/Asm.lean` (`AsmAccess`) | milestone 9's slice under (A2): a read rule and the handoff from startup, or a patch that gives the access a memory operand, or a tested refusal, or a named blocking follow-up (classing every `errno` run outside the evidence is not an A2 disposition, since `errno = 0; return errno;` is ordinary C17, 7.5p2); the test is a post-startup `errno` write and read asserting the source read and the returned value on the retained route, the diagnostic on the refusal route, and, on the blocker route, the test recorded against the named blocker |
| K21 | `a_store`'s `lock; orl $0,(%rsp)`, an access to the machine stack word that no operand names | `arch/x86_64/atomic_arch.h`, `src/thread/pthread_spin_unlock.c`, `VerifiedCCSpec/C/Asm.lean` (`AsmAccess`) | milestone 9's slice under (A2); a single-threaded lock and unlock that asserts the `a_store` template (or its replacement) ran is the test on a retained route, and on the outside-the-evidence route the same run asserts that record class; classing its runs outside the evidence is available because no retained C17 path reaches `a_store` (musl's `signal` sets `SA_RESTART`, `signal.c:6`, so `sigaction.c:43` is not reached, and `system`'s restore, `system.c:40–41`, reinstalls only actions a C17 path set that way or inherited, with the 3.5 fixture) |
| K22 | indeterminate bytes (padding; `calloc`'s fixture, on the stock control, reaches the backward word test: a controlled allocation with `__malloc_allzerop` false, a page-aligned end and at least a page left at the scan, asserting the load meets indeterminate bytes; on the selected fix, the same allocation asserting defined execution and that it is zeroed, C17 7.22.3.2p2, reaching the old test only on a route that retains it, or, on a refusal, its diagnostic, 3.5) through the generic `memcpy`'s shift-and-merge path for an unaligned destination, and through the in-bounds word scans of `memchr` and `memccpy`, and `calloc`'s word test of fresh memory for zero (`mal0_clear`, through a `__may_alias__` `uint64_t`) | `src/string/memcpy.c`, `src/string/memmove.c`, `src/string/memchr.c`, `src/string/memccpy.c`, `src/malloc/calloc.c`, `docs/C-SEMANTICS.md` | MUSL-6: a semantic or source fix, an intake refusal that keeps the case out (with its code and a test), or an explicit "blocking" follow-up under decision 72's procedure (`docs/C-SEMANTICS.md`); recording the limitation alone is not enough |
| K23 | the read-modify-write atomics' destinations, declared `"=m"` only, made indeterminate by `asmKill` | `arch/x86_64/atomic_arch.h`, `src/thread/sem_trywait.c`, `VerifiedCCSpec/C/Asm.lean` | milestone 9's slice under (A2) (a `"+m"` patch or a reviewed rule for the integer templates; for `a_cas_p` a pointer-preserving operation or reviewed rule, or its runs classed outside the evidence, which no retained C17 path reaches once K7's patch removes `clock_gettime`'s swaps); under (A3), MUSL-4: the same for the outlined `a_cas_p` across `Step.extRet` (`EnvOps.write`, `OfAbiRet`) |
| K24 | word loads past the end of a valid object in the GNU branches of the string scans | `src/string/strlen.c`, `strchrnul.c`, `stpcpy.c`, `stpncpy.c`, `strlcpy.c`, `memchr.c`, `strnlen.c`, `src/multibyte/mbsrtowcs.c`, `VerifiedCCSpec/C/Mem.lean` (`Mem.Resolve`) | MUSL-6 (O9) |
| K25 | musl 1.2.5's formatted I/O, each item checked against the source at the cited line: (a) wide `%p` is forwarded as a narrow `%jp` (`vfwprintf.c:149`, `sizeprefix`), which the narrow parser rejects, its `j` state having no `p` (`vfprintf.c:92–97`, then `inval`, `:656`), so a valid wide `%p` fails with `EINVAL` (C17 7.29.2.1p8); (b) the wide formatter forwards every integer conversion with `arg.i`, a `uintmax_t` (`vfwprintf.c:325`; its `union arg`, `vfwprintf.c:95–100`); for the signed `d` and `i`, to a generated `%jd` or `%ji` (`%u` becomes `%ju`, whose type matches), so a negative value leaves `VaArgOK`'s representable exception; (c) it adds the forwarded call's result to its count unchecked, so a `-1` after a prefix gives a nonnegative count (`vfwprintf.c:171–174`; C17 7.29.2.1p14); (d) both wide bridges orient the stream wide (`vfwprintf.c:363`, `vfwscanf.c:106`) and then forward byte I/O on it (C17 7.21.2p5); (e) both scanners store a `j` conversion as `ll` (`vfscanf.c:143–144`, `vfwscanf.c:166–167`), writing an `intmax_t` (`long` here) through `long long *` (6.5p7); (f) both return `EOF` when end of input follows a completed suppressed conversion, since a conversion is counted only on assignment (`if (dest) matches++`, then `if (!matches) matches--`: `vfscanf.c:328`, `vfwscanf.c:321`), where 7.21.6.2p16 and 7.29.2.2p16 require zero (`sscanf("7", "%*d%d", &v)`); `%n` converts no argument (7.21.6.2p12, 7.29.2.2p12: "No argument is converted, but one is consumed"), and `%%` performs no conversion (p12), so musl's `EOF` for `sscanf("", "%n%d", &n, &v)` (`%n` at `vfscanf.c:178`, `vfwscanf.c:206`, which do not count) and for `sscanf("%", "%%%d", &n)` is the result this design reads p16 to require; (g) both accumulate a field width as `10*width + *p - '0'` in `int` (`vfscanf.c:121`, `vfwscanf.c:144`), which overflows at `%2147483647d` and beyond (6.5p5); (h) `vfwprintf`'s discovery pass reads positional widths and precisions from `nl_arg` before populating them (`vfwprintf.c:203`, `:216`; `L"%3$*1$.*2$d"`); (i) both printf engines negate a star width of `INT_MIN` (`w=-w`, `vfprintf.c:488`, `vfwprintf.c:209`; 6.5p5, 7.21.6.1p5); (j) `vswscanf`'s adapter converts a whole chunk with `wcsrtombs` and returns no input when any character cannot be encoded (`vswscanf.c:11–15`), so in the C locale `swscanf(L"A\u03BB", L"%lc", &wc)` loses the `A` and `swscanf(L"\u03BB", L"%lc", &wc)` fails, where `%lc` reads wide characters directly (7.29.2.2p12, 7.29.2.4p2); (k) `timer_create.c:51` nests `!setjmp(jb)` under `&&` (7.13.1.1p4–p5; the unit is already foreign for the nonlocal transfer); (l) `strfmon` and `strfmon_l` return the byte count without writing a terminating null (`src/locale/strfmon.c:15–19`, `:75–79`), which POSIX requires within `maxsize`; (m) `strfmon` accumulates `fw`, `lp` and `rp` in `int` (`strfmon.c:52–59`) and sums them unchecked (`w = lp + 1 + rp`, `:63`); (n) it reports success for a literal whose terminator cannot fit (`strfmon(b, 3, "abc")` returns 3), where POSIX requires `-1` with `E2BIG`; (o) left precision counts the sign: `%#4n` with `-12.0` passes the width `lp + 1 + rp` to `snprintf` (`:56–63`), so `-` takes a digit position and one fill character is left, where POSIX keeps four digit positions (two fills here) and places the sign separately; it parses the `-` and `=f` flags (`:32–33`, `:45–46`) but never reads `fill` again, and uses `left` only to drop the field width (`:64`, `if (!left && fw>w) w = fw;`), so `%-10n` is not padded to 10 and `%=_#4n` pads with spaces, not `_`; (p) it likewise sets `nogrp`, `negpar` and `nosym` (`:36`, `:39`, `:43`) and `intl` (`:61`) and never reads them, and `vstrfmon_l` never uses `loc` (`:8`), so `%(!n` with `-12.0` prints a minus sign, not parentheses, and grouping, currency and `%i` against `%n` are ignored (the typed patch implements or refuses each of these, with the negative-parentheses case and, for any retained locale-sensitive form, a locale that tells them apart); (q) on a `%c` (or `%lc`) matching failure both scanners have already stored the characters read into the caller's destination (`vfscanf.c:263–265` before the width check at `:271`, the wide loop at `vfwscanf.c:255` on), so `sscanf("A", "%2c", out)` changes `out[0]`; C17 places a conversion's result only after it succeeds (7.21.6.2p10, 7.29.2.2p10), so the typed patch defers the store (the owner's (q)); the same loop (`vfscanf.c:227–245`) serves `%ls` and `%l[`, which in a UTF-8 locale store `L'A'` from the bytes `A`, `0xFF` before the encoding failure, so (q) covers them too, and so does the wide scanner's loop for `%c`, `%s` and `%[` without `l`, which encodes each wide character with `wctomb` straight into the caller's buffer (`vfwscanf.c:267–269`): a stream made wide-oriented in a UTF-8 locale keeps that encoding (`fwide.c:9–10`, `fgetwc.c:48–52`, 7.21.2p6), so after `LC_CTYPE` changes to `C`, `fwscanf(f, L"%s", out)` on `L"A\u03BB"` stores `A` and then fails to encode `λ` (7.29.2.2p12, p10), as does `L"%[^ ]"`, and the same paths open to `swscanf` once (j)'s direct wide reader is in; (r) `fmt_fp` computes `p - e` in `int` for `%g` (`vfprintf.c:310`) and later `p -= e+1` (`:349`), so `snprintf(b, 16, "%.*g", INT_MAX, 0.015625)`, whose result is short (7.21.6.1p8), overflows at `e == -2` (6.5p5), and the wide formatter forwards the same precision to it (`vfwprintf.c:312`); (s) its zero padding adds to a precision already admitted by the count check: `pad(f, '0', p+9, 9, 0)` (`vfprintf.c:398`) for `snprintf(NULL, 0, "%.*f", INT_MAX - 2, 0.0)` and `p+18` (`:412`) for `"%.*e"` with `INT_MAX - 6`, each needing exactly `INT_MAX` characters (7.21.6.1p8, 7.21.6.5p2), overflow (6.5p5); (t) `vswprintf` writes through a byte stream whose `sw_write` decodes with `mbtowc` (`vswprintf.c:13–21`), so `fputwc` encodes first with `wctomb` (`fputwc.c:16–24`), which in the C locale fails for a wide character it cannot encode (`wcrtomb.c:12–16`, `EILSEQ`; it encodes only ASCII and `0xDF80` to `0xDFFF`, `internal.h:21`): `swprintf(buf, 4, L"%lc", (wint_t)L'\u03BB')` fails, as do literal wide text and `%ls` with it, where 7.29.2.3p2 writes the wide characters (the output counterpart of (j)); (u) `fputwc`'s capacity test forms `f->wpos + MB_LEN_MAX` (`fputwc.c:18`) before the write buffer exists, when `wpos` is still null (`__fdopen.c:24` zero-fills the `FILE`; `__towrite.c:14–15` sets the pointers later), as on a first `fwprintf(f, L"%lc", (wint_t)L'\u03BB')` to a fresh `tmpfile` in a UTF-8 locale, and past one beyond the buffer when fewer than `MB_LEN_MAX` bytes remain (6.5.6p8); (v) `getdelim` with a null `*s`, an empty stream buffer and both `realloc`s failing has `k == 0` and still forms `*s + i`, calls `memcpy` with null pointers and advances the unset `rpos` (`getdelim.c:45–47`; 6.5.6p8, 7.24.1p2); (w) both formatters record one type per positional slot, the last directive's (`nl_type[argpos]=st`, `vfprintf.c:525`; `vfwprintf.c:245`), and narrow only in `pop_arg`, so `snprintf(b, sizeof b, "%1$hhu/%1$d", 257)` prints `257/257`, not `1/257` (7.21.6.1p7, 6.3.1.3p2), and `swprintf` with `L"%1$hhu/%1$d"` likewise; the fetch sequence is right, so only an output check sees it; (x) both parsers turn a literal precision above `INT_MAX` into `-1` (`getint`, `vfprintf.c:504`; `vfwprintf.c:225`) and then refuse every floating conversion with `EOVERFLOW` (`vfprintf.c:624`, `vfwprintf.c:311`), so `snprintf(buf, 16, "%.2147483648g", 1.0)` and its wide form fail where `%g` writes only `1` (7.21.6.1p5, p8, 7.29.2.1p5, p8; the `INT_MAX` limit of J.2 is on the output count), and `"%.2147483648f"` with `INFINITY` likewise fails before the value is classified, though its spelling is short, while the narrow alternate octal loses the overflow: `snprintf(b, 16, "%#.2147483648o", 1u)` has `getint`'s `-1` overwritten by the `#` branch (`vfprintf.c:569`) before the check at `:583`, returning 2 with `"01"` where the profile's POSIX result is `-1` with `EOVERFLOW`; (y) `fread` and `fwrite` with a zero size or count still touch the stream: `fread` sets the orientation (`f->mode |= f->mode-1`, `fread.c:14`) and `fwrite` calls `__fwritex` (`fwrite.c:33`), which on a fresh stream enters write mode and on an input-only one can set the error indicator (`__towrite.c:3–9`), where 7.21.8.1p3 and 7.21.8.2p3 leave the stream unchanged. (z) on an unbuffered stream that cannot write (opened for reading, `_IONBF` set before any I/O), `vfprintf` still flushes its temporary buffer after `__towrite` fails (`vfprintf.c:689–692`, `__towrite.c:6–9` returning before it sets the write pointers), so `__stdio_write` subtracts two null pointers (`__stdio_write.c:7`, 6.5.6p9), as do `fmemopen`'s `mwrite` and `fopencookie`'s `cookiewrite` for read-only streams (`fmemopen.c:59`, `fopencookie.c:58`). The wide scanner's `%X` is handled (`vfwscanf.c:178`, `:299`); a review claim otherwise was withdrawn | `src/stdio/vfwprintf.c`, `vfprintf.c`, `vfscanf.c`, `vfwscanf.c`, `vswscanf.c`, `src/time/timer_create.c`, `src/locale/strfmon.c`, `src/stdio/getdelim.c`, `src/stdio/vswprintf.c`, `fputwc.c`, `fread.c`, `fwrite.c`, `__towrite.c`, `src/multibyte/wcrtomb.c`, at the lines cited in each item | MUSL-3: a typed patch, checked by O8, each item's fixtures run in two phases: on stock musl 1.2.5 (or, where the stock unit does not build or stops before the operation under test, the patched source with only that item's fix reverted and its prerequisites kept, O8) they show the defect the item cites (a wrong result, count, stored value or stream state, or, for (g), (i), (m), (r), (s), (u), (v) and (z), the undefined step in the source model), and on the patch they assert the specified result ((k) has none): (a) forward `void *` with an ordinary `%p`, or format the pointer in the wide code; (b) forward an `intmax_t` for the signed conversions; (c) propagate a negative bridge result before adding to the count (prefixed `L"x%p"` and a controlled bridge failure with the error indicator clear, asserting a negative result and the count at the prefix length; 7.29.2.1p14, 7.29.2.3p3); (d) a private helper or a recorded musl-specific contract for the forwarding on a wide-oriented stream; (e) a typed `j` store through `intmax_t *` or `uintmax_t *` (`sscanf("7", "%jd%jn", &a, &n)` and `sscanf("7", "%ju", &u)` with a `uintmax_t` destination, `unsigned long` here, outside 6.5p7's signed and unsigned exception for `long long`, and their wide forms, with a source or AST assertion of the store lvalue type, the bytes being the same, and a `SIZE_ll` control; the wide `%jn` is stored locally); (f) a completed-conversion flag kept apart from the assignment count, for suppressed conversions, in both scanners, with `%n` and `%%` left uncounted; (g) checked width accumulation, with an explicit representation for widths above `INT_MAX` (`sscanf("5", "%2147483648d", &n)` and its wide form assigning 5); (h) collect types first, as the narrow formatter does; (i) detect the overflow before negating; (j) a wide-character input path for `vswscanf` (one assignment of `L'A'`, `L'\u03BB'` read in the C locale, and `swscanf(L"7\u03BB", L"%d", &n)` assigning 7, whose next wide character ends the numeric item and stays unread, so `swscanf(L"7\u03BB", L"%d%lc", &n, &wc)` makes two assignments, `n == 7` and `wc == L'\u03BB'`, 7.29.2.2p9–p12); (k) none (foreign); (l) reserve room for and write the terminator, asserting it after a literal-only format and after a literal suffix; (m) checked accumulation of each field and of the sum, with tests that tell overflow during accumulation (`%2147483648n`) from overflow of the sum of representable fields (`%#2147483647.1n`), on POSIX's `E2BIG` path; (n) `-1` with `E2BIG` when the terminator does not fit; (o) left justification, the fill character and left precision with the sign apart implemented, checked by output and count (`%#4n` with `-12.0` among them); (p) each retained flag and form (`(`, `^`, `!`, `%i` against `%n`, `strfmon_l`'s `loc`) implemented or refused, with `strfmon(b, sizeof b, "%(n", -12.0)` giving parentheses where `(` is retained, or the refusal's diagnostic where it is not, and, for each retained locale-sensitive form, a locale that tells it apart; (q) defer the `%c`, `%lc`, `%ls` and `%l[` store until the conversion has matched, with a UTF-8 encoding-error case for each of the last three, with narrow and wide fixtures for both (`sscanf("A", "%2c", out)`, `swscanf(L"A", L"%2lc", wout)`, and the mixed forms) asserting the return value and an unchanged destination, and the encoding-error path (in a UTF-8 locale, narrow `sscanf` of the bytes `A`, `0xFF` with `%2lc`, which stores `L'A'` and then takes `mbrtowc`'s error at `vfscanf.c:236–238`), asserting the input-failure result and an unchanged destination; (r) both calculations widened or bounded before narrowing, with that call's narrow and wide results checked; (s) the remaining padding count passed directly or the addition bounded, checked at the `INT_MAX` boundary with a counting sink; (t) a direct wide-character sink for the string adapter, checking the count and stored characters for `%lc`, `%ls` and literal text in the C locale; (u) a guard for the unset buffer and a capacity comparison of valid pointers (`f->wend - f->wpos`), with the fresh-`tmpfile` and nearly-full-buffer cases; (v) the copy and advance guarded on a positive count, keeping `ENOMEM`; (w) the conversion applied per directive after the slot is fetched, with `"%1$hhu/%1$d"` and its reverse checked by output and count, narrow and wide; (x) the value classified, and enough precision information kept, to decide overflow from the actual result (nonfinite values included), with `"%.2147483648g"` and `1.0` checked narrow and wide, paired with `"%#.2147483648g"` for the same value, whose kept trailing zeros (7.21.6.1p6, 7.29.2.1p6) make the count exceed `INT_MAX` and so require `EOVERFLOW`, so a blanket clamp fails, and `"%#.2147483648o"` with `1u`, which must return `-1` with `EOVERFLOW`; (y) `fread` and `fwrite` return before touching the stream when the size or the count is zero, with a fresh `tmpfile` and an input-only stream asserting the orientation and the error indicator unchanged; (z) the flush guarded on a successful entry to write mode, the temporary buffer restored on either path, with `fprintf` on a read-only `_IONBF` file stream asserting `-1`, the error indicator set and no write-backend call; and a `swscanf(L"FF", L"%X", &u)` fixture as a regression for the typed bridge |

| | Inventory | Computed from | Fails on |
|---|---|---|---|
| O1 | every hidden symbol defined or referred to across a foreign object's boundary, with each site that gives it its visibility | two sides, compared separately. The source side is the checked units' retained references and hidden declarations, computed from the elaborated units for both source premises: `CLinkCheck.visDefB`'s (`WF.visDef`) and `Linked.visOK`'s live uses and typed-initialiser references (`ResolveOK.visDef`). The image side is computed per supported final link and patch variant: each actual link's selected definitions and the relocations of its selected members (the link map and `readelf -W -rs`, `STV_HIDDEN`, so names are not truncated), not the archive's symbol tables, which list possible definitions only. One link shows only its own winners (a startup-only link never selects `fesetround.o`), so a coverage census over the selectable members and caller-dependent weak winners (`__dlsym`, `__syscall_cp_c`) checks that the links examined select each at least once. The gcc reference is compared with the profile's actual links where compiler output can differ. The visibility sites come from the preprocessed declarations and directives, so macro-generated sites are included, and from each object's effective visibility options (`-fvisibility=hidden`, which leaves no site in the source; deleting that option's disposition must fail the census) | a crossing symbol or a site missing from the manifest, a manifest entry that crosses nothing, or a source-side reference with no emitted counterpart without its own disposition, or a selectable member or winner no examined link selects |
| O2 | every selected musl unit with a retained `long double` type, conversion or constant (other unsupported operations, such as `csqrt.c`'s retained `double complex` arithmetic, are reconciled by comparing the census with the intake's retained refusals, each with a disposition) | a pre-admission AST census of each selected unit (a census mode MUSL-3 adds, with the profile's preprocessing and retention rules, since `-fvcc-ast-record=` writes only after a successful compile, so a unit refused for `long double` would leave none), walked for retained `long double` types, conversions and constants (so `1.0L` counts and a header declaration the unit never uses does not), before and after the patches | a unit missing from the census (elaboration failures are recorded separately, each with a disposition), a hit with no disposition (omitted or patched), or a patched unit with a hit |
| O3 | every selected unit that reaches inline assembly | candidates from a lexical scan of the preprocessed units for `asm`, `__asm` and `__asm__`, then confirmed against the unit as the intake retains it, file-scope assembly included (the template `crt1.c` inherits from `crt_arch.h`), each hit classed as an assembler label, a register declaration or an assembly statement. musl's include roots are passed with `-I`, so the frontend treats them as user headers, and `Slice.prune` prunes unused definitions only from system headers: `syscall_ret.c` therefore counts, since it retains the inline `__syscallN` bodies it never calls, and a direct-call reachability filter would lose such hits. Any change to header classification or pruning is MUSL-1's to state | a confirmed hit before the patch with no disposition (foreign, patched, or awaiting milestone 9), a preprocessed candidate that cannot be confirmed because elaboration failed with no disposition of its own (omissions included; a control is an unsupported constraint such as `src/math/x86_64/fabsl.c:5`'s `"+t"`, which must still appear in the pre-patch census), or a hit after the patch not covered by the selected route, with a control that leaves one retained asm body in an otherwise patched unit |
| O4 | every selected unit under `#pragma STDC FENV_ACCESS ON` | the same preprocessed units (the pragma survives preprocessing) | a unit with the pragma that has no disposition |
| O5 | every alias whose target has internal linkage | the `alias` attributes in each selected unit's elaborated declarations, with the target's linkage in that unit; the alias predicate (which depends on `Linked.dropped`) computed from the ordered, selected link inputs and the environment's overrides of each supported link variant (whether `pthread_cancel.o` is extracted decides `__syscall_cp_c`, and `crti.o` overrides `_init`); separately, within each object, the alias and its target in the same section at the same value (not compared with gcc's layout: gcc puts `sccp` and `__syscall_cp_c` in `.text.sccp`, while the driver treats `-ffunction-sections` as a no-op), and across builds only the alias relationship and the selected winner compared | an alias that fails, in some supported link variant, Q6 (a)'s widened predicate (section 6) or, for an external target, `Linked.AliasOK` as it stands (section 8.1), or an unprototyped external alias definition the intake refuses (`slice.function`; the `dummy()` aliases, kept or dropped), or a dropped alias definition that fails `ResolveOK.weakProto` (the unprototyped `dummy()` targets, 3.4, refused on the stock units as the control and accepted on the selected route, the prototype patch's `dummy(void)` or a reviewed resolution change; `_init`, already `dummy(void)` at `__libc_start_main.c:10`, as the passing control), or a foreign weak winner over a checked weak definition with no disposition, or with an order disposition under which a foreign winner is still accepted (`ImageCheck.weakTies`; 3.4), or two names at one address both in `L.externs` or both in `extNames`, explicitly supplied `--foreign` contracts included, with no disposition (`X64.Boundary.extInj`; `mremap` and `__mremap` when `mremap.o` is foreign, 3.4), an alias of an internal target missing from the alias list in MUSL-3's checked-in manifest (which Q6's ruling applies to), or one whose ELF placement disagrees |
| O6 | the effects of every system call a selected unit or assembly source makes | each concrete caller's system-call number, followed through the selected forwarding path (`sccp` forwards `nr`; `__syscall_cp_asm` takes it in `%rsi`; the socket dispatcher forwards `sys`; socket wrappers form it by `SYS_##nm`), the assembly sources' `syscall` instructions with the number they load, and the runtime-number entry points (`syscall()`, outside the evidence, 3.5), against `arch/x86_64/bits/syscall.h.in` | a call whose recorded effects disagree with an independent, reviewed per-operation effects specification (reads, writes, I/O, machine state, thread or process creation, process replacement, no return, control transfer, each with the arguments it depends on, nested buffers such as `readv`'s `iovec` destinations and argument-dependent modes included; the syscall-number header gives numbers, not effects), with a regression that deletes one required effect from an otherwise populated entry, or a point where the number stays dynamic with no disposition (a checked dispatch or outside the evidence), or a retained C17 entry whose path, from the call graph, reaches a mechanism outside the semantics (a mapping change, a process effect, a signal, a terminating call from checked code) with no route of its own (3.7, field 3: the allocator, the zone-file and locale-file mappings, `system`, `abort` and `assert` among them) |
| O7 | every libc-test compile target and link input, and its disposition | first an unfiltered census of the pinned suite's evaluated Make target graph (the database `make -p` prints from a fresh tree at the pin, with the suite's generated target families expanded and the direct edges of every enumerated goal resolved, omitted ones included, since Make leaves the implicit `%.exe` from `%.o` edge of a goal the default run never visits unresolved, as `musl/pleval.err`'s `touch` recipe skips `musl/pleval.exe`; a control changes an implicit edge of such a goal; so each direct prerequisite edge is recorded, run-time prerequisites such as `dlopen_dso.so` on a test's `.err` target and the edge from a `*-static.err` to its dynamic `.err` included, which neither a link map nor a dry run's transitive recipe list shows), with dry runs (`make -n`) used only to verify each target's recipe and flags (a control changes a dependency edge with the recipes unchanged), then an explicit mapping from each upstream target to the retained and omitted profile targets (Q3's split of `mtest.o` and the API probes into separate units makes targets with no upstream counterpart; the patched mixed targets, `math/fpclassify.c` with its `long double` table and casts and `math/isless.c`, are checked to retain their `float` and `double` cases and omit the `long double` ones, with a control that deletes a retained precision's loop while every target, record and status is unchanged, and O7.7's control leaving a `long double` cast in a retained diagnostic); every source a split or patch touches, Q3's API split included, is compared case by case with the pinned upstream source minus the individually approved omissions (a control drops `pow` and `powf` from the retained `api/math.c` while every mapping and status stays green, refused), a second census of the patched suite, and the profile's plan reconciled with both and with explicit omissions, build and run statuses, compared with its build log, both ways, including common objects, compile-only probes and helper executables; then, for each executable, its final link map's resolved inputs and omissions (not the direct undefined names, which miss what a selected member pulls in and include weak references that select nothing), and O2's census walk of each test unit, refused and gcc-assigned ones included; the gcc and `lean-cc` results of the API probes kept apart | (O7.1) A target or input of the upstream census missing from the record, with a control that changes an implicit edge of a goal the default run never visits (`musl/pleval.exe`) and one that changes a dependency edge with the recipes unchanged, each refused. (O7.2) A patched-census target or a build-log action missing from the record, or a claimed compile or link with no matching current successful action for the recorded artifact unless the runner validates the reuse explicitly (controls, each refused: one deletes one half of a declared split; one preserves an executable and skips its current link). (O7.3) A patched or split source whose cases differ from the pinned upstream source minus the individually approved omissions: the mixed `math/fpclassify.c` (its case tables and loops) and `math/isless.c` (its `T(...)` invocations and their conditionals) keep their `float` and `double` cases and omit the `long double` ones, and every source of Q3's API split (`api/math.c`, `api/complex.c`, `api/tgmath.c` among them: declarations and macro probes) keeps the rest. Controls: the `double` loop of `fpclassify.c` (`:105` on) deleted; `pow` and `powf` dropped from the retained `api/math.c`; in each the target graph, records, O2 census and every build and run status stay as before, and each is refused by O7.3's case comparison. (O7.4) A record entry that claims a patched target with no target in the patched census; an omission record whose target is neither upstream nor a child explicitly mapped to an upstream split (Q3's `mtest.o` split may omit its `long double` child), or that has no covering disposition; a record entry with no upstream target in the mapping; or a mapping that does not preserve its upstream test and its relevant prerequisites and names no approved transformation or omission. Controls: one retained and one omitted child of the same split, accepted; an unmapped omission, refused; a genuinely removed target (`math/coshl.exe`) recorded as an omission, accepted; a declared split, accepted; an unexplained extra target, refused; an absent `functional/argv.exe` mapped to the retained, passing `functional/basename.exe`, refused. (O7.5) An omitted target whose record does not name the exclusion, omission or ruling that covers it. (O7.6) A resolved link input with no disposition. (O7.7) An O2 hit in a test unit with no disposition, refused and gcc-assigned units included. Control: a `long double` cast left in a retained diagnostic of `math/fpclassify.c`, which changes O2's census of that unit by exactly the cast's hit and is refused here. (O7.8) A result not taken from the child's status and report of the current invocation for the current executable, or a pass whose current status and the suite's diagnostic output disagree (`regression/raise-race`'s parent can exit 0 after a child prints `lost signals` and exits 1). Controls, each recorded as a failure and never as a pass: one exits zero and emits a failure diagnostic; forced failed compile, link and run; an empty report with no execution; a preserved passing `*-static.err` from an earlier run, which `cleanerr` leaves and the dropped `.err` edge no longer forces to rerun, rejected when the current child never ran. (O7.9) An API probe record without both compilers' results kept apart, or a retained API probe without an affirmative successful status from its current strict gcc invocation (`-pedantic-errors -Werror`) on the current inputs and with no approved disposition. Controls, each refused: it fails while the `lean-cc` probe succeeds; a preserved gcc pass with no current gcc invocation. (O7.10) An expected consumer of the generated `options.h` whose current dependency trace, for either compiler (`lean-cc` and strict gcc, traced separately), does not read the generated header by path and content identity, an absent read included. The expected consumers are every probe that uses a generated option macro, derived from the pinned upstream probes and the approved mappings, not from the current traces or the includes; `api/pthread.c` uses five without the include, is patched to add it, and its advertised scheduling checks (`pthread_attr_getinheritsched` among them) must survive preprocessing in both compilers. Controls, each refused: a shadow copy read with only one compiler affected, in each direction; `api/sys_mman.c` with its `#include "options.h"` removed, which still passes strict gcc and silently drops the `shm_open` and `shm_unlink` checks guarded at `:57`. (O7.11) An `options.h` whose generation failed (the preprocessor's, the filter's and the publication's statuses for the same invocation, captured separately, since the stock recipe pipes `cpp` into `awk` and then renames), whose dependency trace from the successful generation invocation, recording every header it read (`-MD`, not `-MMD`, which omits system headers), does not affirmatively resolve `<unistd.h>` to the installed musl header, resolves it elsewhere or reaches a root outside the approved ones, or whose option macros differ from musl's under the API feature settings. Controls, each failing this item: three that emit the expected header and trace with the other two statuses successful, one each with the preprocessor, the filter and the publication exiting nonzero; the host-header control; correct macros and successful statuses but no `<unistd.h>` entry in the trace; successful statuses and the musl trace but one wrong option macro (asserting the macro-mismatch reason). |
| O8 | every `va_arg` in a selected unit whose fetched type can differ from the type a supported call passes: musl 1.2.5 has `va_arg` in 21 units (`fcntl.c`, `open.c`, `openat.c`, `semctl.c`, `ulimit.c`, `clone.c`, `prctl.c`, `ptrace.c`, `strfmon.c`, `ioctl.c`, `syscall.c`, `mremap.c`, `mq_open.c`, `execl.c`, `execle.c`, `execlp.c`, `vfprintf.c`, `vfscanf.c`, `vfwprintf.c`, `vfwscanf.c`, `sem_open.c`), each in scope | first every supported form, enumerated independently of the code from the interface's specification, each with its disposition and expected fetch sequence; then each selected unit's `va_arg` sites, with the forms that reach each, from the source and that specification (C17 and POSIX for the formatted I/O, POSIX's numbered `%n$` conversions and `*m$` widths and precisions and any retained musl extension included, POSIX and Linux for the request-dependent wrappers), the wide bridges' internal calls included (`vfwprintf.c` passes a `uintmax_t` to its generated `%jd`, and `vfwscanf.c` an `off_t *` to `%lln`; wide `%p` becomes a narrow `%jp` with an integer) and the generated format with the forwarded values, judged against the destination's declared contract | (O8.1) An enumerated form with no disposition or no expected fetch sequence. The enumeration includes every retained musl extension, such as GNU `%m` (`vfprintf.c:596`, `vfwprintf.c:289`), whose expected sequence is empty and whose output is checked. (O8.2) A `va_arg` site that no enumerated form reaches and that has no disposition of its own. (O8.3) A site or form with no disposition, and, for the non-variadic stdio operations O8.18 to O8.20 cover (`fputwc`, `getdelim`, `fread`, `fwrite`), an operation with no disposition of its own (the route of an engine does not settle them). A disposition is a typed patch, a recorded foreign ABI contract, a tested refusal or a named decision-72 blocker; outside the evidence is one only for a form outside C17's retained library, never for a retained C17 form such as `sscanf("1.25", "%a", &f)`. (O8.4) Under a typed patch, a supported form whose fetches disagree with the required fetch sequence of its path, early matching failure and positional traversal included, in order or promoted type, judged by `VaArgOK` and C17 7.16.1.1p2's exceptions (corresponding signed and unsigned types with a representable value, `void *` and character pointers); not the count of arguments supplied, since 7.21.6.1p2, 7.21.6.2p2, 7.29.2.1p2 and 7.29.2.2p2 allow surplus arguments, which are evaluated and ignored, as the wide scanner's own bridge supplies. The request forms of `fcntl`, `ioctl`, `prctl` and `ptrace` come from the POSIX and Linux interfaces, each followed through the selected path. Controls: a mixed-type positional call that inspects the skipped slot's fetch type in both scanner traversal helpers, or fails in the source model when that fetch alone becomes `void *` (`sscanf("3 word", "%2$d %1$ms", &s, &n)` and, for the wide helper, `swscanf(L"3 word", L"%2$d %1$ms", &s, &n)`, each asserting two assignments, `n == 3` and `s` holding `"word"`, the execution control required for each helper; the first conversion targets slot two, and a traversal from the start must pass slot one by its actual `char **` type); a valid surplus-argument call (`sscanf("7", "%d", &n, &unused)`), accepted; a deleted required fetch (`F_SETFD` left with none) and an added one (a fetch in an argument-free branch), refused. Items O8.5 to O8.20 apply to the route O8.3's disposition selects. Under a typed patch, each item's fixtures run against the patched source, with a stock control that must show the item's defect: the stock unit where it builds and the control reaches the operation under test, and otherwise the patched source with only that item's fix reverted, its prerequisite fixes kept (`vfprintf.c:105`, `vfwprintf.c:98` and `vfscanf.c:71` use `long double`; stock `vfwscanf.c` fetches `%jn`'s `intmax_t *` as `void *`, `:140`, `:206`, which `VaArgOK` rejects before O8.9's store or O8.10's destination changes are reached). Under a tested refusal, the refusal's diagnostic test takes the fixtures' place. A named blocker satisfies the item and keeps acceptance blocked. On a foreign ABI route, the fixtures run as foreign-backed runs against the recorded contract, with O8.21, each still asserting the observable result the item names (the classification alone does not tell the stock defect from its correction). (O8.5) A wide positional form whose discovery pass reads indeterminate values (K25 (h): `L"%3$*1$.*2$d"` with `5, 3, 7` fails in the source before any fetch; the patch collects types first as the narrow formatter does, with a source-level fixture that reaches the fetches and checks output and count, an assertion that discovery reads no argument values, and controls restoring the early width read, the early precision read and the conversion slot's read (`nl_arg[argpos]` for `L"%1$d"`, `vfwprintf.c:245`) one at a time, C17 6.2.6.1p5, 7.29.2.1p5). (O8.6) A wide bridge whose generated format or forwarded values do not meet the narrow destination's contract, judged by direction: for the output bridge C17 7.21.6.1p4–p9 (the conversion's specified type, so a `uintmax_t` passed to `%jd` fails even when `VaArgOK`'s exception admits a small positive value); for the scanner bridge 7.21.6.2p3 and p10–p12 (the bridge calls `fscanf(f, tmp, dest ? dest : &cnt, &cnt)`, whose first variadic argument has type `void *` (6.5.15p6), so for `swscanf(L"7", L"%*d")`, which becomes `%*d%lln`, `%lln` takes that `void *` and the trailing `off_t *` is surplus, while for an unsuppressed `%d` the `%d` takes the `void *` and `%lln` the `off_t *`; a patch fixes both branches, for example through a typed private helper that takes the destination and the count separately, and fixtures assert the promoted types at the bridge call in both, 7.16.1.1p2, 7.21.6.2p12); a bridge that forwards on the wide-oriented stream it has set (`fwide(f, 1)`) to the public narrow functions, which 7.21.2p5 forbids, without a private helper or a recorded musl-specific contract; or a wide formatter that adds a negative bridge result to its count. Fixtures: a wide `%p` (`swprintf(buf, n, L"%p", (void *)&x)`) whose output and count match the profile's pointer representation, a prefixed `L"x%p"` and a controlled bridge failure with the stream error indicator clear (`vfwprintf.c:367` turns a set indicator into `-1` on its own), asserting a negative return and that the count stays at the prefix length, a negative wide `%jd` and a negative ordinary signed `L"%d"` (asserting the forwarded type and output), a suppressed wide numeric conversion asserting that `%*d` fetches no caller destination while the bridge's `%lln` still fetches its typed count destination, both bridges on an explicitly wide-oriented stream (asserting the output and that the stream stays wide-oriented), and `pad()`'s literal `fprintf("%*s", ...)` exercised separately (`fwprintf` of `L"%5lc"` on a wide-oriented stream, asserting the padding, the count and the contract used). (O8.7) A scanner whose completion count is wrong: one that returns `EOF` after a completed suppressed conversion meets end of input (`sscanf("7", "%*d%d", &n)` and its wide form must return zero, 7.21.6.2p16, 7.29.2.2p16; a control restores `matches == 0` with the fetch and bridge fixes intact), or one that counts a `%n` or `%%` directive as a completed conversion (`sscanf("", "%n%d", &n, &value)` and `sscanf("%", "%%%d", &n)`, narrow and wide, must return `EOF`, with `n == 0` stored by the first and the `%d` destination keeping its sentinel in both, since neither directive converts an argument, p12, p16; a control that counts `%n` as a completion fails). (O8.8) A scanner whose width accumulation overflows for a width that fits in `int` (`10*width + *p - '0'` at `%2147483647d`, in both scanners, where `sscanf("7", "%2147483647d", &n)` and its wide form return 1 with `n == 7`, with the generated width surviving the wide forwarding; 6.5p5, 7.21.6.2p6–p9, 7.29.2.2p6–p9), or a width above `INT_MAX` that does not follow the stated large-width route (`"7"` with `%2147483648d`, asserting the represented width or remaining width budget at the scanning step and through wide forwarding, so a clamp to `INT_MAX` fails, in both scanners). (O8.9) A scanner `j` store, narrow or the wide scanner's local `%jn`, through an lvalue type other than the conversion's, found by inspecting the lvalue type since `long` and `long long` write the same bytes (6.5p7): `%jd%jn` and `%ju` with a `uintmax_t` destination, narrow and wide, with the `SIZE_ll` control. (O8.10) A scanner whose failed `%c`, `%lc`, `%ls` or `%l[` directive, by a matching failure on short input or an input failure from an encoding error, either changes the destination or returns other than the specified value (on a matching failure, such as short `%2c` input after one character, the assignment count so far, zero included; on an input failure before the first conversion completes, `EOF`; C17 7.21.6.2p9–p10, p16, 7.29.2.2p9–p10, p16), each failing on its own: `sscanf("A", "%2c", out)`, `swscanf(L"A", L"%2lc", wout)` and the mixed forms, and in a UTF-8 locale narrow `%2lc`, `%ls` and `%l[^ ]` of the bytes `A`, `0xFF`; and wide `%2c`, `%s` and `%[^ ]` without `l`, from a stream made wide-oriented in a UTF-8 locale and read after `LC_CTYPE` changes to `C`, on `L"A\u03BB"`, each with a sentinel-filled destination, asserting `EOF` and unchanged bytes (K25(q)). (O8.11) A `vswscanf` whose `%lc` does not read wide characters directly (`swscanf(L"A\u03BB", L"%lc", &wc)` assigning `L'A'` and `swscanf(L"\u03BB", L"%lc", &wc)` assigning `L'\u03BB'` in the C locale), or that consumes the character after a numeric item (`swscanf(L"7\u03BB", L"%d", &n)` assigning 7, and `L"%d%lc"` on that input making two assignments, `n == 7` and `L'\u03BB'`). (O8.12) An output engine that negates an `INT_MIN` star width, or whose `snprintf` or `swprintf` call with `"%*d"` or `L"%*d"` and that width does not return `-1` with `errno == EOVERFLOW` or writes beyond the capacity. C17 leaves an output count above `INT_MAX` undefined (J.2), so the profile adopts POSIX's result; the fixture passes a two-element array with capacity one and asserts that the second element keeps its sentinel and that the overflow guard runs before any negation, with a control per engine (7.21.6.5p2, 7.29.2.3p2). (O8.13) An `fmt_fp` whose `%g` precision arithmetic (`p - e`, `p -= e+1`) or zero-padding count (`p+9`, `p+18`) overflows, or, separately, one that does not give the specified result at those boundaries: the short output and count of `"%.*g"` with `INT_MAX` and `0.015625`, and the exact `INT_MAX` counts of `"%.*f"` with `INT_MAX - 2` and `"%.*e"` with `INT_MAX - 6` and `0.0` through a counting sink, narrow and wide, asserting defined source execution; an `EOVERFLOW` for any of them fails (7.21.6.1p8, 7.21.6.5p2–p3, 7.29.2.1p8, p14). (O8.14) An `EOVERFLOW` for a literal precision above `INT_MAX` whose output fits (`"%.2147483648g"` with `1.0`, narrow and wide), or for `"%.2147483648f"`, `"%.2147483648e"` and `"%.2147483648a"` with `INFINITY` and a NaN, whose spellings are short (7.21.6.1p8, 7.29.2.1p8; output and count, narrow and wide), or a result other than `EOVERFLOW` for `"%#.2147483648g"` with the same value, whose kept trailing zeros make the count exceed `INT_MAX`, or for the narrow `snprintf(b, 16, "%#.2147483648o", 1u)`, whose overflow the stock `#` branch loses (`vfprintf.c:569`), on every route including the foreign one (K25 (x)). (O8.15) A positional directive converted by another directive's type for the same slot (`"%1$hhu/%1$d"` with 257 and its reverse, narrow and wide, by output and count; K25 (w)). (O8.16) A `strfmon` that leaves no in-bounds terminator after a successful call (a literal-only format and a literal suffix) or reports success when the terminator cannot fit (`E2BIG`); whose `fw`, `lp`, `rp` or `lp + 1 + rp` arithmetic overflows, accumulation (`%2147483648n`) and the sum of representable fields (`%#2147483647.1n`) told apart; that ignores left justification or the fill character (`%-10n` and `%=_#4n`, output and count, with a control that disables each flag alone) or counts the sign in the left precision (`%#4n` with `-12.0`); or that leaves a retained flag or locale-sensitive form neither implemented nor refused (`%(n` with `-12.0`, and a distinguishing locale) (K25 (l)–(p)). (O8.17) A `vswprintf` that loses or fails on a wide character the C locale cannot encode (`swprintf(buf, 4, L"%lc", (wint_t)L'\u03BB')`, `%ls` and literal wide text, checking the count and the stored characters; K25 (t)). (O8.18) An `fputwc` that forms its capacity pointer from a null or nearly-full buffer (a direct `fputwc` on a fresh `tmpfile` and on a nearly-full buffer, in a UTF-8 locale, asserting the returned character and the bytes written, 7.29.3.3p3, beside the `fwprintf` witness; K25 (u)), or a `vfprintf` failure path that calls the write backend with null write pointers (`fprintf` on a read-only `_IONBF` file stream, asserting `-1`, the error indicator and no backend call; K25 (z)). (O8.19) A `getdelim` that forms or copies through null pointers when both allocations fail (a controlled failure with a null `*s` and an empty buffer, asserting `-1`, `ENOMEM` and no operation on invalid pointers; K25 (v)). (O8.20) An `fread` or `fwrite` with a zero size or count that changes the stream's orientation, mode or error indicator (a fresh `tmpfile`, an input-only stream and an already byte-oriented update stream, for both a zero size and a zero count, asserting the zero return, `fwide(f, 0)`, `ferror`, the read/write state and, for `fread`, a sentinel-filled destination byte for byte unchanged (7.21.8.1p3); K25 (y)). (O8.21) On a foreign ABI route for a stdio engine or `strfmon`, a foreign-to-checked entry, found transitively through the `v*` wrappers, into a definition that is not `DefCovered` (variadic, or with an inbound `va_list`): foreign `vfwprintf`'s `snprintf` and `fprintf`, `vfwscanf`'s `snprintf` and `fscanf`, `strfmon`'s `snprintf`, unless they are on the foreign side too, replaced by covered fixed-signature helpers, or blocked on a named inbound-ABI prerequisite; a control with only the variadic wrapper moved, leaving its `v*` callee checked, refused. |
| O9 | every selected unit whose word-at-a-time path can load beyond the object a valid call passes | the GNU branches the frontend's predefined macros select in the units with a `__may_alias__` word type (in musl 1.2.5: `mbsrtowcs.c`, `memccpy.c`, `memchr.c`, `memcpy.c`, `memmove.c`, `memset.c`, `stpcpy.c`, `stpncpy.c`, `strchrnul.c`, `strlcpy.c`, `strlen.c`, and `calloc.c`, whose access is in bounds and is K22's), each word load with the bound it assumes; O9 follows the source read through wrapper calls: a musl wrapper that forwards its caller's source storage (`mbsnrtowcs` and `mbstowcs` into `mbsrtowcs`, `strdup` into `strlen`) is covered by the callee path's disposition; `mbsnrtowcs`'s own temporary is a destination, not a source | a path with no disposition (bytewise branch or reviewed primitive with a defined-behaviour assertion, or an exclusion under decision 72's procedure: an enforced intake refusal with its diagnostic test, or a named blocking follow-up), a disposition that a post-patch check does not confirm, or an affected path with no fixture of its own, run in two phases: on the stock control it reaches the old load; on the selected disposition, a retained route (bytewise branch or reviewed primitive) asserts defined source execution and the specified result, reaching the old load only if it keeps it, and an exclusion asserts its diagnostic or names its blocker (for `mbsrtowcs`, a short aligned UTF-8 source with `dst == NULL` and with a destination of at least five elements, asserting defined source behaviour, C17 7.29.6.4.1p2 and p3) |
| O10 | every transfer from a foreign object into checked code | the selected link's branch relocations from each foreign object's code to a checked definition (address references that are not branches, such as `crt1.o`'s load of `main`'s address, `crt1.c:18`, are not transfers and are recorded apart), and every indirect `call` and `jmp` site in each foreign object's code, found from its instructions independently of any pointer record, each with the set of checked targets its pointer can hold (from the recorded pointers: `f->write` from the `FILE` initialisers, `stderr.c:12`, reached from `vfprintf.c:692`, which O8.21 covers; `clone.s:22`'s callback; `__libc_start_main`'s call of `main`; and, for a gcc-built test object under Q7, every checked function whose address the program can pass it, such as a callback a checked call returns; a site whose targets are not established counts as reaching checked code; the expected target set of each site is derived separately from the selected initialisers and pointer suppliers and compared with the record, and a control deleting one of at least two reachable targets of one site, `sn_write` beside `__stdio_write` at `vfprintf.c:692`'s `f->write` with a checked `vsnprintf`, `vsnprintf.c:42`, fails the census), each classified by its instruction: a `call`, whose return site is in the foreign object, or a jump (a sibling or tail call), which leaves the return address of whoever called the foreign code; a scan of the gcc-built objects at the merge base finds two jumps, `crt1.o`'s `_start_c` to `__libc_start_main` and `fma.o` to `scalbn`, beside the assembly ones already recorded (`dlsym.s` to `__dlsym`, `vfork.s` to `__syscall_ret`, `syscall_cp.s` to `__cancel`) | a jump into checked code with no disposition. The dispositions are a rebuild without the sibling call (`-fno-optimize-sibling-calls`) with a test that the linked return site is one `Open.ForeignRet` admits and that the open trace has the `callIn`, then the callee's own outcome: for `fma`, the `callIn` of `scalbn` from the foreign `fma`, its `retOut` to `fma`, and the outer `extRet` of `fma(1.0, 2.0, 3.0)` to the checked caller returning `5.0` in the default rounding mode (C17 7.12.13.1p2–p3); for `_start_c`, whose callee never returns (`__libc_start_main` ends in `exit(main(...))`), a `main` returning 37 and the trace's exit event with status 37 and no `retOut` (5.1.2.2.3p1, 7.22.4.4); the stock jump is the control that fails each, the callee built foreign as well, or the path classed outside the evidence (only where no retained C17 path reaches it). `fma`'s rebuild is MUSL-6's, beside `_start_c`'s; a `call` whose linked return site `ForeignRet` rejects fails too |

## 8. Audit of the cited premises and inventory predicates

The coordinator asked for this audit at the round-11 checkpoint, so
that review rounds check the claims against a fixed list. Lines are at
the merge base `cd4865425` and may drift; the name is authoritative.

### 8.1 Trusted premises and checks the design relies on

Each row cites the definition at the merge base and quotes its operative clause verbatim (lines joined, indentation and `--` comment lines dropped, `…` between non-adjacent lines, `|` escaped); the third column says only how this design uses it.

| Premise or check | Source and operative clause | How this design uses it |
|---|---|---|
| `C.Linked.ResolveOK` | `VerifiedCCSpec/C/LinkAttrs.lean:1269`: `structure Linked.ResolveOK (LE : LinkEnv) (L : Linked) (ch : LinkChoice) : Prop where` | the resolver's structure over the original units, whose fields are the rows below. 3.2, 3.4, 3.5, K1, K2, K11, K14 |
| `ResolveOK.visDef` (`Linked.visOK`) | `VerifiedCCSpec/C/LinkAttrs.lean:1365`: `visDef : ∀ (u : Nat) P, L.units[u]? = some P → L.visOK u P = true` ; `VerifiedCCSpec/C/LinkAttrs.lean:1240–1243`: `P.globals.toList.all (fun g => L.inertObj u P g \|\| !nonDefaultVis g.attrs \|\| g.linkage != .external \|\| !(liveUsedSyms P ++ liveTypedRefs P).contains g.symbol \|\| L.anyDef g.symbol) && P.functions.toList.all (fun f => L.inertFun u P f \|\| !nonDefaultVis f.attrs \|\| f.linkage != .external \|\| !(liveUsedSyms P ++ liveTypedRefs P).contains f.symbol \|\| L.anyDef f.symbol)` | the resolver's visibility gate, with no `plain` guard; through `anyDef` (`defsExt`, `:354`) an alias counts as a definition. 3.2, Q2 (a2), K2, K11, O1 |
| `WF.visDef` | `VerifiedCCSpec/C/Program.lean:596–599`: `visDef : ∀ s ∈ L.syms, s.unit = none → ((L.objDecls s).any (fun d => d.2.attrs.visibility == some .hidden && L.unitUses d.1 s.name) \|\| (L.funDecls s).any (fun d => d.2.attrs.visibility == some .hidden && L.unitUses d.1 s.name)) = true → (L.objDefs s ≠ [] ∨ L.funDefs s ≠ [])` ; `VerifiedCCSpec/C/Program.lean:321`: `(L.funDecls s).filterMap fun (u, f) => f.body.map fun b => (u, f, b)` | decided by `CLinkCheck.visDefB` (`Driver/CLinkCheck.lean:822`) on the original units: `funDefs` needs a body, so a weak alias without one does not count; vacuous for hidden declarations on the resolved units (next row). 3.2, Q2, K11, O1 |
| resolution clears attributes | `VerifiedCCSpec/C/LinkAttrs.lean:529`: `{ g with symbol := r.ren g.symbol, attrs := {}, status := if drop then .declaration else g.status,` ; `VerifiedCCSpec/C/LinkAttrs.lean:570`: `{ f with symbol := r.ren f.symbol, attrs := {}, definition := if drop then .none else f.definition,` ; `VerifiedCCSpec/C/LinkAttrs.lean:872`: `if L.plain then L else { L with units := L.units.zipIdx.map fun (P, u) => L.resolveUnit LE ch u P }` | why `WF.visDef` of the resolved units cannot fail on a hidden declaration in a non-plain link; a plain link keeps the original units, where an unused hidden declaration survives unchanged but is inert. 3.2, Q2 |
| `ResolveOK.objAlias`, `funAlias` (`Linked.AliasOK`) | `VerifiedCCSpec/C/LinkAttrs.lean:1125–1130`: `∀ t, a.aliasOf = some t → l = .external ∧ a.sectionName = none ∧ (L.dropped LE u s l a = false → t ≠ s ∧ declLinkage P t = some .external ∧ L.aliasable LE u P t ∧ L.aliasOf? LE t = none ∧ L.strongCount s ≤ 1 ∧ s ≠ "main" ∧ ∀ Q ∈ L.units, declLinkage Q s = some .external → declLinkage Q t = some .external ∨ declLinkage Q t = none)` | the alias gate; Q6 (a) widens it for internal targets, and O5 checks every alias against the result. 3.4, Q6, K1, O5 |
| `Linked.aliasable` | `VerifiedCCSpec/C/LinkAttrs.lean:1101–1104`: `(∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.symbol = t ∧ g.status ≠ .declaration ∧ g.attrs.aliasOf = none ∧ L.dropped LE u t g.linkage g.attrs = false) ∨ (∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.symbol = t ∧ f.definition = .external ∧ f.attrs.aliasOf = none ∧ L.dropped LE u t f.linkage f.attrs = false)` | external targets only, which is why Q6 (a) restates target identity for internal ones. Q6, O5 |
| `ResolveOK.weakProto` | `VerifiedCCSpec/C/LinkAttrs.lean:1497–1498`: `weakProto : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, f.definition ≠ .none → L.dropped LE u f.symbol f.linkage f.attrs = true → f.type.prototyped = true ∧ ∀ b, f.body = some b → b.knr = false` | its subject is the dropped definition itself: the external weak alias (`_fini`), which inherits its target `dummy()`'s unprototyped type; the internal target is never `dropped`, so checking it would pass vacuously. 3.4, O5 |
| `WF.noFunAttrs` | `VerifiedCCSpec/C/Program.lean:586`: `noFunAttrs : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, d.2.attrs.visOnly = true` | the original units' `WF` rejects musl's live weak aliases, so the merge-base theorem does not cover a musl link. 3.7 (evidence), section 4, K5 |
| `RefinesAt` | `VerifiedCCSpec/Correctness.lean:697–698`: `LinkedFrom compile units bases foreign envRet L prof → (srcOf T units).WF → Open.LinkLoaded L st (ifaceOf T units) s₀ prof →` | its premise is `WF` of the original units and its source is `C.openLTS` over them. 3.7 (evidence), section 4 |
| `openInitA` | `VerifiedCCSpec/C/LinkAttrs.lean:1618–1619`: `def openInitA (LE : LinkEnv) (L : Linked) (c : Linked × (State × List Event)) : Prop := L.Resolves LE c.1 ∧ openInit c.1 c.2` | the attributed semantics a musl-link theorem would refine. 3.7 (evidence), section 4 |
| `ResolveOK.weakRefs` | `VerifiedCCSpec/C/LinkAttrs.lean:1342–1343`: `weakRefs : ∀ (u : Nat) P, L.units[u]? = some P → ∀ s ∈ liveUsedSyms P ++ liveTypedRefs P, declLinkage P s = some .external → L.nullSym LE s = true → (declAttrs P s).map (·.weak) = some true` ; `VerifiedCCSpec/C/LinkAttrs.lean:399`: `LE.undefined s && !LE.overrides s && !L.anyDef s` | a reference left null must be weak. 3.4 |
| `ResolveOK.noBounds` | `VerifiedCCSpec/C/LinkAttrs.lean:1347`: `noBounds : ∀ P ∈ L.units, L.boundsFree LE P = true` ; `VerifiedCCSpec/C/LinkAttrs.lean:961`: `(liveUsedSyms P ++ liveTypedRefs P).all fun s => !L.boundRef LE P s` ; `VerifiedCCSpec/C/LinkAttrs.lean:956`: `declLinkage P s == some .external && !L.anyDef s && !LE.overrides s && L.units.any fun Q => (boundSyms Q).contains s` | musl uses none of the generated `__start_S` and `__stop_S` bounds this covers (the init and fini bounds are K11's); nothing needed |
| `ResolveOK.asmPlain` (`Linked.plain`) | `VerifiedCCSpec/C/LinkAttrs.lean:1357`: `asmPlain : (L.units.any fun P => (asmTemplates P).any (· != "")) = true → L.plain = true` ; `VerifiedCCSpec/C/LinkAttrs.lean:862–867`: `L.units.zipIdx.all fun (P, u) => P.globals.toList.all (fun g => (decide (g.attrs = {}) \|\| (L.inertObj u P g && g.attrs.aliasOf.isNone)) && !g.common) && P.functions.toList.all (fun f => (decide (f.attrs = {}) \|\| (L.inertFun u P f && f.attrs.aliasOf.isNone)) && decide (f.definition ≠ .inlineOnly))` | a musl unit with a template fails it in any non-plain link, so (A2) needs the TRUSTED change. 3.5 (A2), K14 |
| `ResolveOK.symSpell` | `VerifiedCCSpec/C/LinkAttrs.lean:1529–1531`: `symSpell : L.plain = false → ∀ P ∈ L.units, (∀ g ∈ P.globals.toList, emittedObj P g = true → symLinkOK g.linkage g.symbol = true) ∧ ∀ f ∈ P.functions.toList, symLinkOK f.linkage f.symbol = true` | non-plain links only; `symLinkOK` (`:1175`) also forbids a `.` for an entity with linkage. K11 |
| `ResolveOK.ldAssign` | `VerifiedCCSpec/C/LinkAttrs.lean:1537–1539`: `ldAssign : L.plain = false → ∀ P ∈ L.units, (∀ g ∈ P.globals.toList, emittedObj P g = true → ldAssigned.contains g.symbol = false) ∧ ∀ f ∈ P.functions.toList, ldAssigned.contains f.symbol = false` | non-plain only; the ordinary `extern weak hidden` declaration of `_DYNAMIC` fails it. K11 |
| `ResolveOK.ldRefs` (`ldRefOK`) | `VerifiedCCSpec/C/LinkAttrs.lean:1551, 1553–1554`: `ldRefs : L.plain = false → ∀ P ∈ L.units, … (∀ g ∈ P.globals.toList, g.linkage = .external → L.ldRefOK LE g.symbol = true) ∧ ∀ f ∈ P.functions.toList, f.linkage = .external → L.ldRefOK LE f.symbol = true` ; `VerifiedCCSpec/C/LinkAttrs.lean:1222–1226`: `if ldAssigned.contains s then false else if ldProvided.contains s then L.anyDef s \|\| LE.overrides s else if "__start_".toList.isPrefixOf s.toList \|\| "__stop_".toList.isPrefixOf s.toList then L.anyDef s \|\| LE.overrides s \|\| L.units.any fun Q => (boundSyms Q).contains s else true` | non-plain only, over every external declaration; rejects `_DYNAMIC` and unprovided init and fini bounds. K11 |
| `ResolveOK.ldEnv` (`LdEnvOK`, `usedExt`) | `VerifiedCCSpec/C/LinkAttrs.lean:1544`: `ldEnv : L.LdEnvOK LE` ; `VerifiedCCSpec/C/LinkAttrs.lean:1211`: `∀ s ∈ ldAssigned ++ ldProvided, L.usedExt s = true → L.anyDef s = false → LE.undefined s = false` ; `VerifiedCCSpec/C/LinkAttrs.lean:1042`: `L.units.any fun Q => (liveUsedSyms Q).contains s && declLinkage Q s == some .external` | no `plain` guard; `liveUsedSyms` (`VerifiedCCSpec/C/LinkAttrs.lean:777`, over `usedSyms`, `VerifiedCCSpec/C/Program.lean:219`) includes the `.addr` entries of flattened initialisers. K11 |
| `ImageCheck.visProblems` | `VerifiedCC/Target/ImageCheck.lean:1128–1140, 1146–1150`: `if hidden.contains l && libraryName l then some (.hiddenCallTarget l) else match globalDef[l]? with \| some s => if hidden.contains l && s.bind != Elf.STB_GLOBAL then some (.hiddenUndefined l) else if hidden.contains l && !hiddenDefs.contains l then some (.hiddenByReference l) else if s.vis == want then none else some (.visibility l want s.vis) \| none => if !hidden.contains l then if !shared && localised.contains l then some (.defaultLocalized l) else none else match localDef[l]? with \| some s => if shared then some (.hiddenLocalized l) else if !hiddenDefs.contains l then some (.hiddenByReference l) … else if localised.contains l then if s.vis == Elf.STV_HIDDEN \|\| s.vis == Elf.STV_DEFAULT then none else some (.visibility l Elf.STV_HIDDEN s.vis) else some (.hiddenLocalUnwitnessed l dynamic) \| none => some (.hiddenUndefined l)` ; `VerifiedCC/Target/ImageCheck.lean:1240`: `visProblems syms units (ours ++ [fc]) f.isShared localised f.isDynamic ++` | the image check's visibility verdicts; the profile's static GNU ld link takes the global branch for C definitions, but the script-provided init and fini bounds are `LOCAL` there (so a retained hidden reference to one gets `hiddenByReference` once the implementation-role exemption applies; without it the reserved name gets `hiddenCallTarget` first), and K5's weak winners and an unresolved hidden `_DYNAMIC` get `hiddenUndefined`. 3.2, K5 |
| `definedSymbols`, `rawSymbols` | `VerifiedCC/Target/Elf.lean:1039–1041`: `def definedSymbols : List Symbol := f.symbols.filter fun s => s.defined && s.index != 0 && s.type != STT_SECTION && s.type != STT_FILE && s.type != STT_TLS &&` ; `VerifiedCC/Target/Elf.lean:2329`: `if f.isShared \|\| f.isDynamic then` | a static image's local definition is found but is never a localised candidate, since `rawSymbols` collects candidates only under this guard. 3.2 |
| `CUnit.unitOfObj`, `CUnit.hiddenLibrarySymbol` | `Driver/CUnit.lean:712`: `def unitOfObj (name : String) (o : Backend.X64.Obj) : Target.ImageCheck.CompiledUnit where` ; `Driver/CUnit.lean:150–152`: `ob.asm.symbols.findSome? fun s => if s.binding != .local && s.visibility == .hidden && VerifiedCC.Target.ImageCheck.libraryName s.name then some s.name else none` | `unitOfObj` builds the image check's unit from an emitted object; `hiddenLibrarySymbol` is the post-emission check the implementation role lifts. 3.2, MUSL-5 |
| `driver.hidden-library`, `driver.visibility` | `Driver/Frontend.lean:1150`: `if let some n := hiddenCallTarget p then` ; `Driver/Frontend.lean:1141`: `if let some pos := if pa.isEmpty then (VisAttr.visAttrsIn fo'.dialect (displayName path) (text?.getD "")).head? else none then` | the pre-intake refusal of a hidden library name, which the implementation role lifts, and the visibility scan, which refuses an explicit hidden in a unit with a possible assembler label. 3.2, MUSL-5, K4 |
| `VisAttr.asmLabels` | `Driver/VisAttr.lean:343–345`: `if k == .kw .asm then match last with \| some (.ident _) \| some (.punct .rparen) \| some (.punct .rbracket) => out := out.push toks[i]!.pos` | a register variable's `__asm__` counts. K4 |
| `memberRecords` | `Driver/UnitRecord.lean:1438`: `if ms.size > 1 && idx.any (!·.2.isEmpty) then` | the stock archive's duplicate names. K18 |
| `hostCpp` | `Driver/Build.lean:242–244`: `def hostCpp : CppCommand := fun o i extra => ("gcc", #["-E"] ++ hostBaseline o ++ (if i.lang == .c then defaultCStd o ++ profileCppArgs else #[]) ++ cppUser o ++ extra ++ #["-x", langFlag i.lang, i.path])` | ordinary `-E` is `gcc -E`. 3.1, MUSL-2 |
| `uncheckedReason` | `Driver/Build.lean:1836`: `if hasDriverFlag items "-static" then some "-static links the host C library statically"` | the hosted `-static` exemption (#1051). 3.7 |
| `Open.declsFit` | `VerifiedCCSpec/Target/X64/Open.lean:784–806`: `def declsFit (L : Link.Linked) (F : Iface) : Bool := (F.objs.all fun (l, n, al) => decide (0 < al) && match addrNat L l with \| some a => decide (a % al = 0) && L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) && decide (a + n ≤ p.hi)) && L.symbols.any (fun d => d.name == l && !d.func) \| none => false) && (F.objs.all fun (l, n, _) => F.objs.all fun (l', n', _) => l == l' \|\| match addrNat L l, addrNat L l' with \| some a, some a' => decide (a + n ≤ a') \|\| decide (a' + n' ≤ a) \| _, _ => true) && ((F.extNames ++ L.externs.map (·.1)).all fun g => match addrNat L g with \| some a => L.pieces.any (fun p => p.foreign && p.kind == .text && p.labels.contains g && decide (p.base ≤ a) && decide (a < p.hi)) && L.symbols.any fun d => d.name == g && d.func \| none => false) && (F.objAligns.all fun (l, al, _) => decide (0 < al) && match addrNat L l with \| some a => decide (a % al = 0) \| none => false) && (ourMentionsOf L).all fun l => (addrNat L l).isSome` | empty init and fini arrays and the `__cp_*` labels cannot be declared objects. K11, K12 |
| `Open.extNamesOf`, `Open.objsOf`, `Open.objAlignsOf`, `ImageCheck.protosOf` | `VerifiedCCSpec/Target/X64/Open.lean:982`: `if f.linkage == .external && (S.funDefs ⟨none, f.symbol⟩).isEmpty && (C.usedSyms P).contains f.symbol then` ; `VerifiedCCSpec/Target/X64/Open.lean:999`: `if g.linkage == .external && (S.objDefs ⟨none, g.symbol⟩).isEmpty && S.syms.contains ⟨none, g.symbol⟩ then` ; `VerifiedCCSpec/Target/X64/Open.lean:1013–1014`: `if g.linkage == .external && (S.objDefs ⟨none, g.symbol⟩).isEmpty && S.syms.contains ⟨none, g.symbol⟩ && (C.objSize S.target P.composites g.type.ty).isNone then` ; `VerifiedCC/Target/ImageCheck.lean:2477–2478`: `if f.linkage == .external && f.type.prototyped && (S.funDefs ⟨none, f.symbol⟩).isEmpty && (C.usedSyms P).contains f.symbol then` | the foreign interface is built from the original units' `funDefs` and `objDefs`: a checked function alias winner looks foreign, and a foreign override of an object alias is left out. 3.2, K5 |
| `ImageCheck.weakTies` | `VerifiedCC/Target/ImageCheck.lean:881–882`: `def weakTies (fsyms : List RawSym) (weakOurs : List Label) : List Problem := ((fsyms.filter fun s => s.weak && weakOurs.contains s.name).map (·.name)).eraseDups.map .weakTie` | a foreign weak winner of a name a checked unit also defines weakly is refused. 3.4, K5, O5 (whose alias disposition checks both sets) |
| `ImageCheck.boundaryProblemsWith`, `X64.Boundary.extInj`, `Open.Boundary.extInj` | `VerifiedCC/Target/ImageCheck.lean:1333`: `let ext := L.externs.map (·.1)` ; `VerifiedCCSpec/Target/X64/Machine.lean:302–303`: `extInj : ∀ g g' n n' pc, I.extArity g = some n → I.extArity g' = some n' → I.addr g = some pc → I.addr g' = some pc → g = g'` ; `VerifiedCCSpec/Target/X64/Open.lean:700`: `extInj : ∀ g ∈ I.extNames, ∀ g' ∈ I.extNames, ∀ pc, I.base.addr g = some pc → I.base.addr g' = some pc → g = g'` | distinct addresses for the image's externals (`L.externs`) and for the foreign functions our units call (`extNames`); membership in `L.externs` and in `extNames` is what counts, not whether a checked unit names the alias: foreign symbols retained through foreign inputs with explicitly supplied `--foreign` contracts (`Driver/CheckImage.lean:720`, `ImageCheck.lean:1221`) enter `L.externs` too, and then may not share an address either. So `mremap` and `__mremap` both called from checked code fail if `mremap.o` is foreign. 3.4, K5, O5 |
| `Ops.alloc` | `VerifiedCCSpec/Target/X64/Open.lean:448–449`: `\| alloc {m h a n ops m' h'} : (∀ x, a ≤ x → x < a + n → (byte m x).isSome ∧ ¬ I.base.ReadOnlyAt x) → Ops I m ((a, a + n) :: h) ops m' h' → Ops I m h (.alloc a n :: ops) m' h'` | the target allocation rule. K9 |
| `LinkError.arity` | `VerifiedCCSpec/Target/X64/Link.lean:679`: `let arity := L.externs.filterMap fun (g, n) => if n ≤ 6 then none else some (LinkError.arity g)` ; `VerifiedCCSpec/Target/X64/Link.lean:894`: `externs := wins.filterMap fun (f, d) => if f && d.func then d.arity.map (d.name, ·) else none` | `__syscall_cp_asm` and an outlined `__syscall6`; `__clone`'s four fixed parameters pass. 3.5, K8 |
| `SigCovered` | `VerifiedCCSpec/C/AbiDomain.lean:154–157`: `\| .mk r ps v p => RetCovered T es r && p && ps.all (fun p => abiScalar T es p.ty && (d == .outbound \|\| !isVaListParam cs p.ty.nonAtomic)) && (d == .outbound \|\| !v)` | `__clone`'s outbound variadic signature is in the domain. section 4, K8 |
| `DefCovered` | `VerifiedCCSpec/C/AbiDomain.lean:176–182`: `def DefCovered (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ft : FunType) (body : FunctionBody) : Bool := (match ft with \| .mk r _ v _ => RetCovered T es r && !v) && body.params.toList.all (fun q => abiScalar T es q.incoming.ty && !isVaListParam cs q.incoming.ty.nonAtomic && !isVaListParam cs q.var.type.ty.nonAtomic && !isEnum q.var.type.ty.nonAtomic && !(body.knr && q.incoming.ty.isAtomic && promoChanges q.incoming.ty))` | the domain of a checked definition the environment may call (`Step.callIn` requires it): scalar parameters, no variadic definition, and neither the incoming nor the declared parameter type a `va_list`, so a foreign engine's call of a checked `v*` function is outside it. 3.5, O8.21 |
| `EnvSpec.imageArea`, `Open.footprint` | `VerifiedCCSpec/C/Env.lean:850`: `imageArea : Nat → Prop := fun _ => False` ; `VerifiedCCSpec/Correctness.lean:699`: `(∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →` ; `VerifiedCCSpec/Target/X64/Open.lean:963–964`: `(st.stackLo - 16 ≤ x ∧ x < (if L.profile = .lib then st.stackLo else st.top)) ∨ ((L.hull .text).1 ≤ x ∧ x < (L.hull .text).2) ∨ InRanges (ourRanges L ++ objRanges L fun _ => true) x` | the theorem requires `imageArea` to cover the footprint; entry-stack storage outside it needs the handoff. K15 |
| `Open.Step.exit` | `VerifiedCCSpec/Target/X64/Open.lean:651–652`: `\| exit {s ctl h st ops m' h'} : EnvMem I (envBound I ctl) s.data.dmem h ops m' h' → Step I (.wait s ctl h) (some (.exit st ops)) .halted` | the target's exit starts from `.wait`, so a `syscall` executed in checked code (from `.run`) has no matching step. section 4 (A2) |
| `Step.callIn` | `VerifiedCCSpec/C/Step.lean:2183–2185`: `\| callIn {stk m f args ops lo top u d body m₁ m₂ vs a' m₃ bs} : ContractOK L E log m₁ stk (.callIn f args ops lo top) → CallInTarget L m₁ f u d body → DefCovered L.target (L.comps u) (L.enums u) d.type body = true → m.EnvOps (E.area log) ops m₁ →` ; `VerifiedCCSpec/C/Step.lean:2189`: `Step (.wait stk m) (some (.callIn f args ops lo top))` | the open model's first call into checked code applies the environment's operations (`EnvOps`) before the body runs, so a foreign pre-`main` write to a shared checked object is carried on that transition. 3.7, K19 |
| `EnvOps.alloc` | `VerifiedCCSpec/C/Env.lean:289`: `\| alloc {m m' a n ops blk} : 0 < n → (∀ i, i < n → ¬ A (a + i)) →` | an announced allocation avoids the reserved area. K9, K15 |
| `EnvOps.free`, `Open.Ops.free` | `VerifiedCCSpec/C/Env.lean:297–298`: `\| free {m m' a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a → EnvOps A (m.free b blk) ops m' → EnvOps A m (.free a :: ops) m'` ; `VerifiedCCSpec/Target/X64/Open.lean:450`: `\| free {m h a ops m' h'} : Ops I m (unrecord a h) ops m' h' → Ops I m h (.free a :: ops) m' h'` | deallocation is of a whole live environment-heap block at its base in the source, and removes the whole heap record in the target, so a partial `munmap` has no operation and an unmap of the rounded mapping is one. 3.5, K9 |
| `AsmContract.allowed` | `VerifiedCCSpec/C/Env.lean:807`: `allowed : List Event → List (Option AbiVal) → List Event → Event → Prop := fun _ _ _ _ => True` | #699 extends it before (A2) runs are evidence. section 4 |
| `AsmAccess` | `VerifiedCCSpec/C/Asm.lean:119–123`: `def AsmAccess (mem : Bool) (rs : List AsmRegion) (m : Mem) (write : Bool) (a : Nat) (b : BlockId) (blk : Block) (base : Nat) : Prop := (∃ r ∈ rs, r.blk = b ∧ (write = true → r.writable = true) ∧ m.blocks b = some blk ∧ blk.alive ∧ blk.addr = some base ∧ base + r.off ≤ a ∧ a < base + r.off + r.size) ∨ (mem = true ∧ SharedAt m a b blk base ∧ (write = true → blk.isWritable = true))` | `%fs:0` is in neither branch, and the `(%rsp)` access has no permission when it addresses the private machine-stack word of the K21 witness (the second branch covers a `"memory"` clobber's live shared objects only). K20, K21 |
| `asmKill` | `VerifiedCCSpec/C/Asm.lean:93–96`: `def asmKill (rs : List AsmRegion) (m : Mem) : Mem := { m with blocks := fun b => (m.blocks b).map fun blk => { blk with contents := fun j => if asmCovers rs true b j && !asmCovers rs false b j then .undef else blk.contents j } }` | `"=m"`-only read-modify-write destinations become `.undef`. K23 |
| `AsmOps.read` | `VerifiedCCSpec/C/Asm.lean:147–150`: `\| read {m m₁ m₂ m' a v ops b blk base} : AsmAccess mem rs m false a b blk base → ExposeFrags m [blk.contents (a - base)] m₁ → (intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) → AsmShare mem [] m₁ m₂ → AsmOps A mem rs m₂ ops m' → AsmOps A mem rs m (.read a v :: ops) m'` | an indeterminate byte reads as any value. K23 |
| `AsmOps.write` | `VerifiedCCSpec/C/Asm.lean:151–152`: `\| write {m m' a v ops b blk base} : AsmAccess mem rs m true a b blk base → AsmOps A mem rs (m.update b (setBytes blk (a - base) [.int v])) ops m' → AsmOps A mem rs m (.write a v :: ops) m'` | a block's write stores integer bytes (`.int v`), so a pointer `a_cas_p` stores, or returns through `OfAbiList`, keeps its provenance only through the pointer-preserving route or reviewed rule K23 requires. 3.5, K23 |
| `EnvOps.write` | `VerifiedCCSpec/C/Env.lean:287–288`: `\| write {m m' a v ops b blk base} : SharedAt m a b blk base → blk.isWritable → EnvOps A (m.update b (setBytes blk (a - base) [.int v])) ops m' → EnvOps A m (.write a v :: ops) m'` | under (A3) the environment's write through the outlined `a_cas_p` likewise stores integer bytes. 3.5, K23 |
| `Step.extRet`, `OfAbi.ptr` | `VerifiedCCSpec/C/Step.lean:2168–2170`: `\| extRet {f args hist rt e c k a stk m r ops m₁ m₂ v fp e'} : (E.contract f).allowed (L.profile a.unit).std (Event.eraseLog (m.histView log)) args (Event.eraseLog hist) m.sharedView (.extRet r ops) → m.EnvOps (E.area log) ops m₁ → OfAbiRet L (L.comps a.unit) (L.enums a.unit) m₁ rt.ty.nonAtomic r m₂ v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →` ; `VerifiedCCSpec/C/Value.lean:928`: `\| ptr {q a p} : (∀ f, q.ty ≠ .function f) → m.IntToPtr a p → OfAbi T cs es m (.pointer q) (.mk 64 a) m.bumpAmb (.ptr p)` | under (A3) the outlined `a_cas_p`'s returned pointer is converted from an integer (`IntToPtr`), so its provenance is the one an integer gives. 3.5, K23 |
| `Mem.Resolve` | `VerifiedCCSpec/C/Mem.lean:701–703`: `inductive Resolve (m : Mem) : Ptr → Nat → Nat → BlockId → Nat → Prop \| blk {b off n al blk} : m.blocks b = some blk → blk.alive → blk.isObject → off + n ≤ blk.size → Aligned m (.blk b off) al → Resolve m (.blk b off) n al b off` | a word load past the object's end has no resolution. K24 |
| `Mem.SameObj.ambFirst` | `VerifiedCCSpec/C/Mem.lean:672–673`: `\| blk {b o₁ o₂} : m.isLiveObject b → SameObj m (.blk b o₁) (.blk b o₂) m b o₁ o₂ \| ambFirst {b₁ b₂ i o} : m.isLiveObject b₁ →` | an ambiguous reloaded pointer commits to the lower block when the other operand points into that block, as the K6 fixture's subtraction within its own array (`a`) does, so subtraction alone does not detect lost provenance; against the upper block `ambSecond` applies. 3.5, K6 |
| `Mem.Decode.indet` | `VerifiedCCSpec/C/Mem.lean:857–858`: `\| indet {c bs m'} : c ≠ .ptr → c ≠ .fnPtr → ExposeFrags m bs m' → intBytes m' bs = none → Decode m c bs m' (if c.isByte then .undef else .mixed (bs.map m'.intAByte))` | a word holding indeterminate padding decodes as mixed (`intBytes` fails); determinate zero padding decodes normally. K22 |
| `VaArgOK` | `VerifiedCCSpec/C/Varargs.lean:332–336`: `def VaArgOK (L : Linked) (u : Nat) (t : CType) (u' : Nat) (T : CType) (v : Val) : Prop := L.CompatTy u u' t T ∨ (∃ k k' x, ((t = .int k ∧ T = .int k') ∨ (t = .int k' ∧ T = .int k)) ∧ vaCorrUnsigned k = some k' ∧ v = .int x ∧ InRange L.target k x ∧ InRange L.target k' x) ∨ (isVoidPtr t = true ∧ isCharPtr T = true) ∨ (isCharPtr t = true ∧ isVoidPtr T = true)` | the fetch-type rule O8 checks. 3.5, O8 |
| `ExtVarAggs` | `VerifiedCCSpec/C/Step.lean:938–942`: `def ExtVarAggs (u₀ : Nat) (m : Mem) (args : Array Expr) (fty : FunType) (kids : List RExpr) : Prop := ∃ p vs fps b blk sym h t knr, valsOf kids = some (.ptr p :: vs, fps) ∧ m.norm p = .blk b 0 ∧ m.blocks b = some blk ∧ blk.kind = .function none sym ∧ ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs h t knr ∧ VarAggs t.params.length (args.toList.map (·.ty.ty))` | an aggregate variadic argument to a foreign call. section 4 |
| `Slice.checkVaArgs` | `VerifiedCCSpec/Frontend/Slice.lean:1791–1793, 1799–1800`: `def checkVaArgs (loc : SrcPos) (name : String) (fty : FunType) (args : Array Expr) : Result := if fty.variadic then (if intCount (callType fty args).params ≤ maxCallArgs then ok else … (args.toList.drop fty.params.length).foldl (fun acc a => acc ++ checkTy loc s!"a variadic argument of '{name}'" a.ty) ok` | the caller's variadic arguments are checked at intake, so `semctl`'s caller is gcc-built too. section 4, Q7 |
| `Slice.prune` | `VerifiedCCSpec/Frontend/Slice.lean:4803`: `f.body.isSome && f.linkage != .external && sys f.loc.file && f.attrs == {}` ; `VerifiedCCSpec/Frontend/Slice.lean:4806`: `g.status != .declaration && g.linkage != .external && sys g.loc.file && g.attrs == {}` ; `Driver/Frontend.lean:1149`: `let q := VerifiedCC.Frontend.Slice.prune r.systemFiles.contains p` | only system files are pruned, and musl's `-I` roots are not system files. O3 |
| `Red.memcpy`, `Red.memcpyZero` | `VerifiedCCSpec/C/Expr.lean:1330–1337`: `\| memcpy {args nm fe ty d s n fd fs fn m bd od bs os blkd blks} : NoConflict [fd, fs, fn] → 0 < n.toNat → Mem.Resolve m (m.norm d) n.toNat 1 bd od → Mem.Resolve m (m.norm s) n.toNat 1 bs os → m.blocks bd = some blkd → blkd.isWritable → m.blocks bs = some blks → (bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od) → Red X (.op (.builtin .memcpy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn]) m (.val (.ptr d) (fd ++ fs ++ fn).settleCall) (((m.commit d true).commit s true).update bd (Mem.setBytes blkd od (Mem.getBytes blks os n.toNat)))` ; `VerifiedCCSpec/C/Expr.lean:1357–1359`: `\| memcpyZero {args nm fe ty d s n fd fs fn m bd bs m₁ m₂} : NoConflict [fd, fs, fn] → n.toNat = 0 → Mem.ZeroPick m (Mem.ZeroDst m) (m.norm d) bd m₁ → Mem.ZeroPick m₁ (Mem.ZeroArg m₁) (m₁.norm s) bs m₂ →` | the builtin copy that keeps fragments, unlike the generic loops, for a positive size; a zero size validates both operands without accessing bytes. 3.3, K6 |
| `MainDef`, `mainArgs` | `VerifiedCCSpec/C/Closed.lean:80–83`: `∃ b blk, L.blockOf ⟨none, "main"⟩ = some b ∧ m.blocks b = some blk ∧ blk.kind = .function (some u) "main" ∧ L.funDefIn u "main" = some (d, body) ∧ (body.params = #[] ∨ ArgvParams body.params) ∧ d.type.ret.ty = .int .int ∧ d.type.variadic = false` ; `VerifiedCCSpec/C/Closed.lean:89–90`: `def mainArgs (body : FunctionBody) (args : ProgArgs) (argv : BlockId) : List Val := if body.params.isEmpty then [] else [.int args.length, .ptr (.blk argv 0)]` | the closed model's entry forms; the freestanding driver's gate (`mainProblem`, `Driver/CLinkCheck.lean:1170`) and the intake are narrower. K10 |
| `ForeignRet` | `VerifiedCCSpec/Target/X64/Open.lean:539–541`: `def ForeignRet (I : Image) (ra : BitVec 64) : Prop := (InRanges I.foreignCode ra.toNat ∧ ra.toNat ∉ I.foreignFuns ∧ ra.toNat ∉ I.ourRefs) ∨ (EnvCode I ra.toNat ∧ ¬ InRanges I.pieces ra.toNat)` | the stock `_start_c` tail jump and `dlsym.s` leave return addresses it excludes. 3.5, 3.7, MUSL-6 |
| `Open.Step.callIn` | `VerifiedCCSpec/Target/X64/Open.lean:635, 639`: `\| callIn {s ctl h pc ops m' h' d' ra} : OurCode I pc → … ForeignRet I ra → load64 m' d'.regs.rsp.toNat = some ra →` | a call into our code needs a return address `ForeignRet` admits in the return slot, which the CRT entry analysis and O10 rely on. 3.7, MUSL-6, O10 |
| `Open.Step.abort` | `VerifiedCCSpec/Target/X64/Open.lean:655–656`: `\| abort {s ctl h ops m' h'} : EnvMem I (envBound I ctl) s.data.dmem h ops m' h' → Step I (.wait s ctl h) (some (.abort ops)) .halted` | abnormal termination starts from `.wait`, so checked code's `abort` needs the handoff to the environment field 3 describes. 3.7 |
| `C.InitMem` (`InitBlock.objUnit`) and the startup premise | `VerifiedCCSpec/C/Program.lean:753`: `blocks : ∀ b s, L.syms[b]? = some s → ∃ blk, m.blocks b = some blk ∧ InitBlock L s blk ∧` ; `VerifiedCCSpec/C/Program.lean:669–672`: `\| objUnit {u g n bs blk} : L.objDefs s = [(u, g)] → objSize L.target (L.comps u) g.type.ty = some n → initBytes L u g n = some bs → blk.size = n → blk.align = g.align → blk.kind = objKind g.type → blk.owner = .unit → (∀ i, blk.contents i = bs.getD i .undef) → blk.volatile = volRanges L.target (L.comps u) n g.type →` ; `docs/TRUST.md:3196–3197`: `` So they are **trusted to change no byte our units can see** (our objects, the foreign objects our units declare) before `main` `` | the source starts with each object a unit defines holding its initialiser's bytes. The quoted premise is the closed model's `boot`, which carries no memory operations; in the open model, which starts in `.wait`, foreign startup's write to a writable shared checked object travels as `EnvOps` on the first `callIn` (`Step.callIn`), so K19 distinguishes closed boot, open foreign operations and checked startup. K19 |
| `Open.CStep.boot` | `VerifiedCCSpec/Target/X64/Open.lean:1113–1115`: `\| boot {s₀ s sv ra h d lo top} : I.base.addr "main" = some s.pc → Step I (init s₀) (some (.callIn s.pc.toBitVec.toNat d lo top [])) (.run s [.env sv ra] h) → CStep I (.start s₀) none (.run (.run s [.env sv ra] h))` | the closed target's boot is a `callIn` with no memory operations (`[]`), so on the closed route foreign startup's writes must already be in the initial state. K19 |
| `CheckImage` CFI admission | `Driver/CheckImage.lean:419–425`: `let unwind (r : UnitRecord.MapRow) : Bool := (r.name == ".eh_frame" \|\| r.name == ".eh_frame_hdr") && (match outSec r with \| some s => s.name == r.name \| none => false) && raw.any fun s => s.name == r.name && !s.write && !s.exec && !s.nobits && s.addr ≤ r.addr && r.addr + r.size ≤ s.addr + s.size` | the precedent MUSL-6's CFI rule replaces. 3.7, MUSL-6 |

Each K entry's owner and gates, as checked against the rows above:
K1 `AliasOK` (Q6, `attributes`); K2 the three visibility rules and
`driver.hidden-library` (the owners in its row); K4 `asmLabels` and
`driver.visibility`; K5 `visProblems`' `:1131` and `:1132`, `WF.visDef` (`visDefB`), the interface filters (`extNamesOf`, `objsOf`, `objAlignsOf`, `protosOf`), `weakTies`, the address-injectivity gates (`boundaryProblemsWith`, both `extInj`), and, for evidence, `WF.noFunAttrs`, `RefinesAt` and `openInitA`;  K6
`Red.memcpy`, `Mem.Decode` and `SameObj.ambFirst`; K8 `LinkError.arity` and `SigCovered`;
K9 `Ops.alloc`; K10 `MainDef`; K11 `declsFit`, `ldRefs` and `ldAssign`
(non-plain only), `ldEnv` and both `visDef`s (unguarded); K12 `declsFit`; K14
`asmPlain` and `plain`; K15 `imageArea`; K18 `memberRecords`; K19
`C.InitMem` and the startup premise; K20, K21 and K23 `AsmAccess`
and `asmKill`; K22 `Mem.Decode.indet`; K24 `Mem.Resolve`; K25 `VaArgOK`. K3, K7, K13,
K16 and K17 name no trusted premise of their own beyond those of the
PRs and documents in their rows.

### 8.2 The acceptance conjuncts of O7, O8 and O9

Each inventory fails if any conjunct fails. For O7 and O8 the
conjuncts are the numbered items of section 7's fails-on column, which
this section does not restate: each row names the item it relies on
and gives only what it is checked against (the evidence, the
dispositions and the per-test mapping). O9's conjuncts are stated
here.

| Item | Evidence it is checked against |
|---|---|
| O7.1 | the evaluated Make target graph (`make -p` database) of a fresh tree at the pin, with the generated families expanded and the direct edges of every enumerated goal resolved by a per-goal evaluation, omitted goals included (O7's census method); dry runs verify recipes and flags only |
| O7.2 | the patched census and the build log, compared both ways |
| O7.3 | the pinned upstream and the patched or split sources' case lists, and the approved omission list per source |
| O7.4 | the upstream and patched censuses and the per-test mapping, with the approved transformations and omissions |
| O7.5 | the manifest's dispositions and Kim's rulings |
| O7.6 | each executable's final link map |
| O7.7 | O2's census of every test unit |
| O7.8 | the per-test reports and the run's process log |
| O7.9 | the gcc and `lean-cc` probe logs of the current invocation |
| O7.10 | the upstream probes' generated-macro uses, the approved mappings, each consuming probe's two dependency traces and the generated header's identity |
| O7.11 | the generator's three statuses, its dependency trace and the generated header |
| O8.1 | the forms enumerated from C17, POSIX and Linux and the approved musl-extension list, independently of the code |
| O8.2 | the 21 units' `va_arg` sites |
| O8.3 | the manifest's per-site and per-form dispositions, the refusal tests and the named blockers |
| O8.4 | each form's expected sequence and the patched source's fetch trace |
| O8.21 | the selected link's foreign and checked sides, the call graph from each foreign engine through the `v*` wrappers, and `DefCovered` of each checked callee |
| O8.5–O8.20 | on the route O8.3's disposition selects: under a typed patch, the fixtures and controls each item names, run in the source model (output, count, destinations, store lvalue types and `errno`), with the stock or one-fix-reverted control, against the C17 and POSIX clauses cited there and K25's items; under a refusal, its diagnostic test; under a blocker, the blocker record; on a foreign ABI route, the foreign-backed runs with each item's observable result and O8.21; O8.18 to O8.20's operations by their own dispositions |

| | Conjunct (fails on) | Evidence it is checked against |
|---|---|---|
| O9 | a word-load path with no disposition, or an exclusion that leaves the call admitted with no source step unless a named blocking follow-up is recorded (decision 72; the blocker satisfies this conjunct and keeps milestone acceptance blocked) | the GNU branches of the eleven `__may_alias__` string and multibyte units, and `calloc.c`'s `mal0_clear`, classified in bounds, with its indeterminate-byte disposition recorded as K22's |
| O9 | a disposition a post-patch check does not confirm | the patched units' selected branches; for an exclusion, the refusal's diagnostic test or the named blocking follow-up |
| O9 | an affected path with no two-phase fixture of its own: the stock control reaching the old load, then the selected disposition, where a retained route (bytewise branch or reviewed primitive) asserts defined source execution and the specified result and reaches the old load only if it keeps it, and an exclusion asserts its diagnostic or names its blocker | the fixtures, `mbsrtowcs`'s `dst == NULL` and five-element cases among them; for `strlen`, the aligned two-byte `"x"` fixture, reaching the word load on the stock control and on the selected route returning 1 with a defined source step (C17 7.24.6.3p2) |
