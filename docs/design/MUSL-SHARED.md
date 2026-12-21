# A shared musl `libc.so` (milestone 12): design

Status: **design; nothing here is built yet.** Kim answered
`docs/design/MUSL.md`'s Q5 with (c) (ledger 190): milestone 12 builds
musl 1.2.5 as a shared `libc.so` as well as the static `libc.a`, so
that libc-test's tests that need a shared object to load run instead of
being omitted. This document is the "later design" that MUSL.md 3.6 (b)
and the end of its section 6 defer to. It changes no code and no rule.
PLAN.md stays the authority, and MUSL.md stays the design of the static
profile, which this document extends and does not replace. Where this
document and either of them differ, they win and this document is
wrong. Each question ends in a recommendation. A recommendation becomes
a rule only through the pull request that implements it, and one that
changes a guarantee, a trusted file or PLAN.md goes to Kim (section 8).

Snapshot base: `main` at `41d45639e` (2026-12-21). musl: the release
tarball MUSL.md pins (SHA-256
`a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4`).
libc-test: commit `63e36e9` of `git://repo.or.cz/libc-test` (the pin
itself is MUSL-7's). The measurements in section 2 were taken on this
host with the host's gcc 11.5.0 and GNU ld 2.41, musl's own `configure
--prefix=...` and `make`, and libc-test's sources; they describe musl's
stock shared build, not a `lean-cc` one.

## 1. What is asked

Kim's ruling makes these five tests run (MUSL.md, Q5):

* `functional/tls_align.exe`, which links `tls_align_dso.so` at startup;
* the run-time loading tests `functional/dlopen.exe`,
  `functional/tls_align_dlopen.exe`, `functional/tls_init_dlopen.exe`
  and `regression/tls_get_new-dtv.exe`.

PLAN.md's requirements apply to the shared build as to the static one:
*Testing*, item 3 (built with `CC=lean-cc`, passing its own tests, with
the objects, the tests run and the exclusions recorded), item 6 (every
compiled program's linked image checked against the program the
theorem describes; MUSL.md section 1 already notes that a shared
`libc.so`, if built, is such a program), and *Milestones*, item 12.

One consequence is wider than the five tests. libc-test's Makefile
gives every `functional` and `regression` test two executables,
`bin.exe` and `bin-static.exe` (`default_template`), except the four
run-time loading tests, whose `.mk` files list only `bin.exe`, and the
four DSO sources, whose `.mk` files build a `.so` instead; every `math`
test gets only `bin.exe`. Its `%.exe` rule links without `-static`, so once
a `libc.so` is installed, every ordinary `.exe` of the suite is a
dynamically linked program whose startup runs through musl's dynamic
linker, not only the five. Section 6 takes that up.

## 2. What musl's shared build is (measured)

**The link.** musl's `Makefile` (`:161–163`) links

```
$(CC) $(CFLAGS_ALL) $(LDFLAGS_ALL) -nostdlib -shared \
	-Wl,-e,_dlstart -o $@ $(LOBJS) $(LDSO_OBJS) $(LIBCC)
```

with every `.lo` object on the command line (1,347 of them, two the
loader's, `obj/ldso/dlstart.lo` and `obj/ldso/dynlink.lo`), each built
with `-fPIC` (`:132`). `configure` (`:589–615`) put into `LDFLAGS_AUTO`
`-Wl,--sort-section,alignment`, `-Wl,--sort-common`,
`-Wl,--gc-sections`, `-Wl,--hash-style=both`, `-Wl,--no-undefined`,
`-Wl,--exclude-libs=ALL` and `-Wl,--dynamic-list=dynamic.list`, and
into `LIBCC` `-lgcc -lgcc_eh`. No version script is used. The dynamic
list names musl's public data objects (`environ`, `stdin`, `optind`,
`tzname`, `__stack_chk_guard` and the rest) and the eight allocation
functions (`malloc`, `calloc`, `realloc`, `free`, `memalign`,
`posix_memalign`, `aligned_alloc`, `malloc_usable_size`).
`configure`'s comment (`:610–614`) gives the reason: public data must
stay interposable for copy relocations, everything else is bound at
link time, and the list is used rather than `-Bsymbolic-functions` so
that the allocation functions stay interposable too. The link map shows
three `libgcc.a` members selected, all for complex multiplication
(`_mulsc3.o`, `_muldc3.o`, `_mulxc3.o`, called by gcc's `cpowf`,
`cpow` and `cpowl`).

**The image.** `lib/libc.so` is `ET_DYN` with no `PT_INTERP`, no
`PT_TLS` and no `DT_SONAME`, and its `e_entry` is `_dlstart`. It is
also the dynamic linker: `make install` makes
`$(syslibdir)/ld-musl-x86_64.so.1` a link to it (`:212–213`), and that
path is the `PT_INTERP` of every program `musl-gcc` links dynamically
(`/lib/ld-musl-x86_64.so.1` by default). It has four `PT_LOAD`s, a
`PT_GNU_RELRO`, and 17 dynamic entries, the terminating `DT_NULL` included: `DT_INIT` and `DT_FINI` but no
`DT_INIT_ARRAY`, `DT_FINI_ARRAY`, `DT_BIND_NOW` or `DT_FLAGS`. Its
dynamic relocations are 72 `R_X86_64_RELATIVE`, 15
`R_X86_64_GLOB_DAT` (the data objects of the dynamic list that musl's
own code reads, `__environ` and `optind` among them) and 6
`R_X86_64_JUMP_SLOT` (`malloc`, `calloc`, `realloc`, `memalign`,
`aligned_alloc`, `free`): every one of the 21 symbolic relocations
names a symbol `libc.so` itself defines. There is no TLS relocation, and
musl's sources declare no `__thread` or `_Thread_local` object (the
only hit under `src`, `ldso`, `arch/x86_64` and `include` is
`threads.h`'s `#define thread_local`). Its `.dynsym` defines the 1,647
names of MUSL.md section 2, among them 210 weak ones and 33 objects,
and the loader's stage entries `_dlstart`, `__dls2b` and `__dls3`.
`DT_INIT` and `DT_FINI` name `_init` and `_fini`, which are weak
aliases of the empty `static` functions `dummy` in
`src/env/__libc_start_main.c:11` and `src/exit/exit.c:13`: musl's
`libc.so` has no CRT object. Without `-z now`, `.got.plt` straddles the
end of the RELRO range (`.got.plt` at `0x9ffe8`, size `0x48`; RELRO
ends at `0xa0000`).

**The loader.** `ldso/dlstart.c` (163 lines) and `ldso/dynlink.c`
(2,441 lines) are C; `src/ldso/x86_64/dlsym.s` and `tlsdesc.s` are
the assembly PLAN.md already excludes. It runs in stages:

* *Stage 1*, `_dlstart` (file-scope assembly from
  `arch/x86_64/crt_arch.h`, compiled into `dlstart.lo`) calls
  `_dlstart_c`, which runs before `libc.so` is relocated: it reads the
  auxiliary vector and its own `_DYNAMIC`, applies its own relative
  relocations, then finds `__dls2` with an inline-assembly `lea`
  (`reloc.h`'s `GETFUNCSYM`) and calls it. Until then nothing that needs
  a relocation may be read.
* *Stage 2*, `__dls2` (`dynlink.c:1710`), may call only static
  functions and use string literals and static data (its comment,
  `:1703–1708`). It applies `libc.so`'s symbolic relocations and finds
  `__dls2b` by name.
* *Stage 2b*, `__dls2b` (`:1776`), sets up the thread pointer by
  calling `__copy_tls` and `__init_tp` (`src/env/__init_tls.c`, libc's
  own code) and finds `__dls3` by name.
* *Stage 3*, `__dls3` (`:1799`), writes libc's globals (`__environ`,
  `__hwcap`, `__sysinfo`, `libc.auxv`, `libc.page_size`,
  `libc.secure`, the TLS fields), reads `LD_LIBRARY_PATH` and
  `LD_PRELOAD` unless the process is secure, maps and relocates the
  program's dependencies, relocates the program and `libc.so` again
  (so that the dynamic list's references bind to the program's copies),
  donates the unused parts of writable pages to `malloc`
  (`reclaim_gaps`, `:614`, called at `:1958–1959` and for each library
  loaded at startup, `:1200`), sets up the initial TLS, and jumps to
  the program's entry with `CRTJMP` (`:2075`), inline assembly that
  replaces `%rsp` and jumps.

At run time the same unit provides `dlopen`, `__dlsym`, `dladdr`,
`dl_iterate_phdr`, `__libc_start_init` (which runs the constructors,
`do_init_fini`) and `__libc_exit_fini`. `dlopen` reports failure by
`longjmp` to a `setjmp` in `dlopen` itself (`:2134–2135`; 12 `longjmp`
sites). `dlclose` (`src/ldso/dlclose.c`) only validates the handle:
musl never unloads a library. musl binds eagerly: `do_relocs` resolves
every `R_X86_64_JUMP_SLOT` when it relocates (`:425–447`; only a
`dlopen` with `RTLD_LAZY` defers the relocations whose symbol is still
missing), and it applies a library's RELRO protection with
`mprotect` after relocating (`:1425–1427`). Its symbol lookup accepts
weak definitions as definitions (`OK_BINDS`, `:303`). For dynamic TLS
it allocates a newly loaded module's block for every existing thread
inside `dlopen` (`install_new_tls`, `:1649`), so musl's
`__tls_get_addr` (`src/thread/__tls_get_addr.c`, C) is a lookup that
never allocates.

**The boundary between the loader and the rest of libc** (`nm` of the
two `.lo` files and of every other `.lo`). `dynlink.lo` has 64
undefined references; apart from `_GLOBAL_OFFSET_TABLE_` and the
linker's `__ehdr_start` they are libc's own: hidden functions
(`__copy_tls`, `__init_tp`, `__malloc_donate`, `__libc_malloc` and its
siblings, `__tl_lock`, `__block_app_sigs`, `__restore_sigs`,
`__inhibit_ptc`, `__release_ptc`, `__membarrier`, `__dl_vseterr`,
`___errno_location`), hidden objects (`__libc`, `__hwcap`,
`__sysinfo`, `__malloc_replaced`, `__aligned_alloc_replaced`,
`__default_stacksize`, `__libc_version`), public functions (`open`,
`read`, `mmap`, `mprotect`, `getenv`, `strlen`, `snprintf`,
`pthread_mutex_lock` and others), `__environ`, the assembly entries
`__tlsdesc_static`, `__tlsdesc_dynamic`, `setjmp` and `longjmp`, and
`__tls_get_addr`. In the other direction, libc's units refer to the
loader's `__init_tls`, `__init_array_start`/`__init_array_end`
(`__libc_start_main.lo`), `__fini_array_start`/`__fini_array_end`
(`exit.lo`; the loader defines both pairs as hidden null function
pointers, `dynlink.c:164–169`), `__dl_invalid_handle` (`dlclose.lo`, `dlinfo.lo`)
and `__dlsym` (`dlsym.s`). Nine of the loader's strong definitions win
over a weak definition in a libc unit: `__init_tls`, `__libc_start_init`,
`__libc_exit_fini`, `__ldso_atfork`, `dl_iterate_phdr`, `dlopen`,
`dladdr`, `__dlsym` and `__dlsym_redir_time64`.

**The five tests.** Built against that `libc.so` with `musl-gcc`
(`-O1`, the DSOs with `-fPIC -shared`, the executables `-no-pie`) and
run through the loader as a command, all five pass, which is the
reference run (MUSL.md's K13 for the static one). What each needs:

| Test | Its executable | Its DSO |
|---|---|---|
| `functional/tls_align` | imports the DSO's object `t` (an `R_X86_64_COPY` in the non-PIE executable) | `tls_align_dso.so`: eight `__thread` objects, a `static` constructor (`__attribute__((constructor))`) that stores four of their addresses into the exported object `t`; general-dynamic TLS (an `R_X86_64_DTPMOD64` and an `R_X86_64_DTPOFF64` for each of the four, and `__tls_get_addr` calls) |
| `functional/dlopen` | `-rdynamic`; `dlopen`, `dlsym`, `dlclose`, `dlopen(0)`; converts `dlsym`'s `void *` to a function pointer and calls it; compares `dlsym(g, "main")` with `(void *)main` | `dlopen_dso.so`: exports the object `i` and the function `f` |
| `functional/tls_align_dlopen` | `dlopen` then `dlsym` of the object `t` | `tls_align_dso.so`, loaded at run time, so its TLS is dynamic |
| `functional/tls_init_dlopen` | `dlopen(RTLD_NOW|RTLD_GLOBAL)`, `dlsym`, a call through the converted pointer | `tls_init_dso.so`: `__thread char *tls = buf;`, so its TLS initialisation image (`.tdata`) holds an `R_X86_64_RELATIVE` field |
| `regression/tls_get_new-dtv` | ten threads waiting at a barrier while the main thread `dlopen`s, each then calling the DSO's `f` through `dlsym` | `tls_get_new-dtv_dso.so`: `__thread` objects, one of them `long double` (`y`, returned by `h`) |

## 3. Question 1: what building `libc.so` with `CC=lean-cc` needs

Everything the static profile needs (MUSL.md sections 3 and 4, and its
PRs MUSL-1 to MUSL-7) is a prerequisite; this section lists only what
the shared build adds. Each row says what `lean-cc` does today and
where the gap is closed.

**Compiling musl's units as PIC.**

| Need | Today | Where |
|---|---|---|
| a PIC code model | `Opts.codeModel = .pic` for `-fpic` and `-fPIC` (PIC PRs 3 and 6a; `Driver.CUnit.codeModelOf`), with a local alias for every external function and calls of the unit's own functions through it (D1 of `docs/design/CODE-MODELS.md` section 10) | done |
| the address of an external function in a PIC unit (hidden ones included: `src/stdio/stdout.c:12–14` initialises `__stdout_FILE` with `__stdout_write`, `__stdio_seek` and `__stdio_close`) | refused in every PIC compile (`Driver.FnAddr`, `[driver.fn-addr-pic]`, fn-ptr F3a), because `-Bsymbolic-functions` binds the library's address of `f` locally while a non-PIE executable takes `f`'s canonical PLT entry (C17 6.5.9p6) | the GOT model, #859 (milestone 6); `&f` and function-pointer parameters and results also need fn-ptr F3b |
| a reference to a default-visibility object defined in another unit (`__environ`, `stdout`, `optind`) | the first slice imports and exports no object (D2, D3) | the GOT slice, #859: through the GOT, so that the dynamic list's objects stay interposable and the program's copy relocations bind musl's references too |
| a reference to a hidden object or function defined in another unit (`__libc`, `__hwcap`, `__stdout_FILE`, most of musl's internal calls) | a hidden definition is accepted in a static link (#245) | the GOT slice states the rule: PC-relative (`R_X86_64_PC32`, `R_X86_64_PLT32`), which GNU ld resolves inside the library; the image check confirms it (section 5.1) |
| own-unit calls of a name the dynamic list keeps preemptible | under `pic` a unit's calls of its own external functions go to the local alias (D1), so they would bind in the library whatever the loader binds the name to | a compile-side rule in the profile: no local alias for a listed name, so that its calls go through the PLT, with the list recorded in the unit's note and I5 refusing an image where an own-unit call bypasses the slot. In gcc's build no unit refers to a listed function it defines (measured with `readelf -r` over the defining `.lo` objects), so the rule is a guard, with a fixture that has such a call |
| `__overflow` and `__uflow` declared `protected` when `__PIC__` is defined (`src/internal/stdio_impl.h:69–70`) | refused by `driver.visibility` (MUSL.md 3.6 (a) avoids it by building non-PIC) | a recorded patch to musl that drops the attribute (recommended): under `--dynamic-list` every name outside the list is bound in the library anyway, so `protected` changes nothing at run time; or a TRUSTED admission of `protected` visibility with its own export rule |
| TLS models | `lean-cc` has no TLS lowering; the intake refuses `_Thread_local` (milestone 9 lowering, milestone 10 admission) | none for `libc.so`: it has no TLS of its own (section 2), and the thread pointer is `__get_tp`'s inline assembly, MUSL.md's Q4, ruled (A2): milestone 9's inline-assembly slice. The test DSOs need the general-dynamic model, which milestone 10 leaves out (`docs/design/CONCURRENCY.md`, decision D11); that is a new item, TLS-GD (section 7) |
| complex multiplication without `libgcc` | milestone 9's complex slice lowers multiplication and division to self-contained code with no helper call (PLAN.md, milestone 9) | the same slice: with `lean-cc`'s `cpow` and `cpowf` no `libgcc.a` member is selected (`cpowl` is `long double`, excluded), and the shared link asserts that (below) |

**The checked `-shared` link.** The driver's checked shared link
(`Driver/Build.lean`, `sharedRefusal`, `sharedLdOptions`,
`sharedZKeywords`; `docs/DRIVER.md`, *Shared objects*) is built for a
first-slice library: `lean-cc` units and GCC's four CRT objects,
authenticated, and nothing else. musl's rule differs in each of these:

* `-nostdlib`: refused ("a freestanding link (-nostdlib) has none of
  GCC's CRT objects"). musl's `libc.so` has no CRT object at all, and its
  `DT_INIT` and `DT_FINI` name checked code (section 2).
* `-Wl,-e,_dlstart`: `e` is outside `sharedLdOptions`. The entry is the
  process entry of every dynamically linked program, so the profile
  checks it (section 5.1) rather than ignoring it, as the shared check
  does today (`ImageCheck.entryProblemsOf`).
* `-Wl,--dynamic-list=dynamic.list`: outside the list. It decides which
  of the library's own references stay preemptible, so it changes the
  model (section 5.4, T-S1), not only the layout. The `-Wl,-Bsymbolic-functions`
  that the driver's `-shared` adds (D1) does not undo it: with GNU ld
  2.41 a listed function keeps its `R_X86_64_JUMP_SLOT` whichever of
  the two options comes first (measured with a two-function library),
  and an unlisted one is bound in the library either way. I5 checks the
  result, not the options.
* `-Wl,--sort-section,alignment` and `-Wl,--sort-common`: outside the
  list; they change only where sections and common symbols go, which
  the image check reads from the image.
* `-Wl,--exclude-libs=ALL`: outside the list; it keeps archive
  members' symbols out of `.dynsym`, which the export check reads.
* `--gc-sections`, `--hash-style=both` and `--no-undefined` are already
  listed.
* No `-z now`: the driver links with it and the check requires
  `DF_BIND_NOW` or `DF_1_NOW` (CODE-MODELS.md section 10). musl's loader
  binds eagerly whatever the flags say (section 2), but `.got.plt` is
  then partly outside RELRO. The profile adds `-Wl,-z,now -Wl,-z,relro`
  to musl's rule, a recorded build-flag change with no source change.
* Foreign objects: the assembly units, the loader if it is not
  `lean-cc`'s (section 4), and the units MUSL.md's Q7 builds with gcc.
  `link.shared.foreign` refuses any foreign object but the CRT's in a
  `-shared` link; a mixed library is CODE-MODELS.md section 10's
  *Open* item, which the GOT slice revisits.
* `LIBCC`: an archive the profile allows only with no member selected
  (by the link map) or each selected member recorded as a foreign
  object.

So the profile needs a checked shared link mode of its own, beside
MUSL-6's static one: musl's own rule with the two `-z`
keywords added and a closed option list, the no-glibc rule over the
link map's contributing inputs (MUSL.md 3.7: every allocated
contribution a replayed `lean-cc` piece or a recorded foreign object's
bytes, by content hash), and the image check of section 5.1. Like
MUSL-6's mode, it refuses every option outside its list (`--defsym`,
`--wrap`, a linker script, `-init`, `-fini`).

**Linking the test programs.** `musl-gcc`'s specs (`lib/musl-gcc.specs`)
link every executable with musl's `Scrt1.o` and every link, `-shared`
included, with musl's `crti.o` and `crtn.o` around GCC's `crtbeginS.o`
and `crtendS.o`, `-nostdlib`, `libgcc.a` and the dynamic linker
`/lib/ld-musl-x86_64.so.1`. So a dynamically linked test needs the
profile's executable link against `libc.so`: those start files, the
`lean-cc` units, `libtest.a`, `libc.so` as `DT_NEEDED`, `-Wl,-z,now`,
and `-Wl,-dynamic-linker` naming the profile's installed loader;
`-rdynamic` for `functional/dlopen`. A test DSO built by `lean-cc` needs
the driver's checked `-shared` link with the CRT authentication's
references changed for the profile: musl's `crti.o` and `crtn.o`, by
the recorded build's content hash, where the first slice compares the
host gcc's (`-print-file-name=crti.o`, glibc's here), and GCC's
`crtbeginS.o` and `crtendS.o` as today. The image checks are in
section 5.

## 4. Question 2: the dynamic loader and the correctness statement

### 4.1 What the statements say today

A dynamically linked executable's statement (lane D,
`docs/design/LINKING.md`; `docs/TRUST.md`, *The dynamic loader*) takes
the kernel, the dynamic loader and every shared library as the
environment, and the loader's behaviour as trusted facts: the loader
applies every relocation before `e_entry`, binds eagerly, writes no
other byte of the image, and so on. The reader fixes the interpreter
to glibc's `/lib64/ld-linux-x86-64.so.2` (`Elf.interpreter`,
`VerifiedCC/Target/Elf.lean:776`), and the premises are glibc 2.34's
(`LD_PROFILE` and `LD_AUDIT` unset, glibc's version rules). A shared
object's statement (the `.lib` profile, PIC PR 5; TRUST.md, *Shared
objects*) starts after the loader has relocated the library and applied
its RELRO protection, before any initialiser of the load runs, and has
as a premise that the environment makes no call into the library before
then.

musl's loader breaks two of these assumptions however it is built. It
is not glibc's. And it calls `libc.so`'s own units before its
relocation of `libc.so` is final: stage 2b calls `__copy_tls` and
`__init_tp`, stage 3 calls `getenv`, `__libc_calloc`, `open`, `mmap`,
`snprintf` and the rest of section 2's list, and stage 3 relocates
`libc.so` a second time afterwards. Under the `.lib` profile's premise
that is a call before the modelled start, which the premise forbids.

### 4.2 The options

* **(A) The loader is the environment, built by gcc.** `dlstart.lo`
  and `dynlink.lo` are recorded foreign objects. `dynlink.c` calls
  `setjmp` and `longjmp` (section 2), so it falls under the
  nonlocal-transfer exclusion exactly as MUSL.md 3.5 treats the other
  units that use the transfer ("The musl units that use the transfer
  are therefore foreign"), and `dlstart.lo`, file-scope assembly and a
  C function, takes `crt1.o`'s disposition under MUSL.md's Q7 (and the
  PLAN.md note that Q7 (a) asks for names it). `dlsym.s` and `tlsdesc.s`
  are excluded assembly. `__tls_get_addr` stays a checked unit.
  Consequences:
  * The theorem says what lane D says, with musl's loader in the
    environment: the executable refines its units under the loader
    facts, restated for musl (section 5.2, T-L1), and `libc.so` refines
    its units as a library whose start is moved to the loader's
    transfer to the program (below). Nothing is claimed about the
    loader's own code.
  * `libc.so` is a mixed library: it needs the mixed-library admission
    (section 3) and a rule for the hidden symbols that cross between
    the loader and libc's units in both directions (section 2's lists),
    which is MUSL.md's Q2 with the loader added to the foreign side,
    and K5's foreign-winner disposition for the nine loader definitions
    that win over weak libc ones (`weakTies`).
  * Every dynamically linked test's startup runs through gcc's code, as
    a glibc-linked program's runs through glibc's `ld.so`; and every
    `dlopen`, `dlsym` and `dladdr` result comes from it.
  * `lean-cc` compiles 2,604 fewer lines of musl. No PLAN.md change is
    needed beyond Q7's note, if Kim reads the nonlocal-transfer
    exclusion as covering `dynlink.c`.
* **(B) `lean-cc` compiles the loader; the statement still treats it as
  the environment.** The same theorem as (A), with the loader's pieces
  classed in the image check as environment code inside the image
  (their bytes accounted to their notes, but opaque to the model, as the
  CRT's are in a first-slice library). Theorem 1 holds of the loader's
  units as of any units, but it is not applied to them: no run of the
  program starts in their initial state, since stage 1 runs before its
  own image is relocated (so the image's pointer-valued data are not
  the values `C.InitMem` describes) and stage 3 ends in `CRTJMP`.
  Consequences, beyond (A)'s:
  * Robustness evidence only, of the kind PLAN.md's *Testing* item 4
    gives: every dynamically linked test runs `lean-cc`'s code for 2,604
    lines of real loader. No guarantee is added.
  * `dynlink.c`'s `setjmp` needs a ruling: MUSL.md 3.5 makes a `lean-cc`
    unit that calls `setjmp` foreign because nothing in `lean-cc`
    honours a second return. Under (B) the unit is outside the theorem
    anyway, but its compiled failure path after `longjmp` is then
    unguarded by any argument, and a miscompile there shows only when a
    `dlopen` fails.
  * Stage 1 must not read anything that needs a relocation before it
    has applied them: no absolute address in data or a jump table, no
    GOT load. GCC gets this by construction for this code; for `lean-cc`
    it is a new obligation, checked on the image (every load and every
    data word that `_dlstart_c` reaches before its call of `__dls2` is
    outside every relocation's field).
  * `CRTJMP` and `GETFUNCSYM` are inline assembly that milestone 9's
    contracts cannot describe as ordinary blocks (`CRTJMP` replaces
    `%rsp` and never returns); they need a recorded patch that moves
    them into a foreign assembly object.
* **(C) `lean-cc` compiles the loader and the theorem covers startup
  from process entry.** The loader's run would be part of the open
  trace. That needs a source semantics for code that runs before its
  own image is relocated, integer-to-pointer conversions into the ELF
  structures it reads (C17 6.3.2.3p5 makes them implementation-defined),
  calls through function pointers computed from symbol tables and into
  newly mapped code (`docs/C-SEMANTICS.md`, [c17-151](../C-SEMANTICS.md#c17-151)),
  the `CRTJMP` transfer, and, to discharge the loader facts rather
  than assume them, a functional specification of an ELF loader that
  `dynlink.c` is proved to meet. That is a verification project of its
  own, beyond milestone 14's C function specifications, and nothing in
  PLAN.md schedules it.

**Recommended: (A).** It follows from rulings the static profile
already has (the nonlocal-transfer exclusion and Q7), it adds no
obligation to `lean-cc`'s code generation, and (B) would add no
guarantee in return. (B) can follow later, as a robustness addition,
once a ruling on `setjmp` units allows it.

### 4.3 What the theorem says about a program whose startup runs through the loader

Under (A) there are two statements and no composition. Under (B) they
are the same two statements: that `lean-cc` compiled the loader adds
nothing to either, since neither applies Theorem 1 to the loader's run.

* **The executable** (lane D's statement, with musl's loader facts,
  T-L1): its image refines its own units' open semantics, from the
  first call into them (`main`, called by `libc.so`'s
  `__libc_start_main`) on, with every call to `libc.so` an external call
  under the source semantics' contract for that function (C17's library
  clauses as `docs/C-SEMANTICS.md`'s external contracts state them).
  This is what a glibc-linked program gets today.
* **`libc.so`** (the `.lib` profile, changed as T-S3 states): its image
  refines musl's checked units' open semantics, from a modelled start
  at the loader's transfer to the program's entry, under the trusted
  premise that the loader's earlier calls into libc's units left the
  state that the initial state describes (with the loader's listed
  writes to libc's globals in it, K19's library form), and with the
  loader's later work (`dlopen`, constructors, `__tls_get_addr`'s map)
  as environment steps.

What is missing, and what the static profile has, is a statement about
the whole program: that the executable and `libc.so` together refine
the C program made of the test's units and musl's units. The two
statements meet at the external-call boundary, where the executable
assumes C17's library contracts and `libc.so` proves only that it
refines musl's C. A composition theorem across a dynamic boundary
(two open statements, with run-time symbol resolution and
interposition) is a new statement (section 8, SQ2). Until it exists,
a dynamically linked test is evidence for the executable's units and,
separately, for `libc.so`'s, but not for the program.

There is a second gap, inside `libc.so`'s statement:
`__libc_start_main` calls `main` through a pointer that the
executable's `_start_c` passes in. To `libc.so`'s units that is a
function the units neither refer to nor were given, so the call is
`callUB` ([c17-151](../C-SEMANTICS.md#c17-151)) and the statement says
nothing after it. The same holds for every callback a test hands to
`libc.so` (`atexit`, `qsort`, `pthread_create`, `bsearch`, signal
handlers) and for the executable's own call of a `dlsym` result
(`functional/dlopen`, `tls_init_dlopen`, `tls_get_new-dtv`). Milestone
14's callback registration (#236) is what closes it: a call through
such a pointer becomes an external call under a declared callback
contract. Until then `libc.so`'s statement covers its startup work
before `main` and nothing a test does.

## 5. Question 3: what the checks must verify, and the trusted changes

Each item names what must be checked and where; the trusted ones are
collected in 5.4 for Kim. "Trusted tooling" is the linked-image check
(`VerifiedCC/Target/LinkCheck.lean`, `Elf.lean`, `Disasm.lean`,
`ImageCheck.lean`, `ImageUnits.lean`) and the driver adapters that
choose its input (TRUST.md, *Trusted tooling outside the
specification*); "specification" is `VerifiedCCSpec`.

### 5.1 `libc.so` itself

* **I1. The entry.** `e_entry` is the address of the approved
  `dlstart.lo`'s `_dlstart` contribution in the link map, not merely the
  value of a global `_dlstart`, as MUSL.md 3.7 asks of `crt1.o`'s
  `_start` in the static mode. The shared check reads no entry today
  (`ImageCheck.sharedStartProblems`, `entryProblemsOf`). A checker-level
  negative sets `e_entry` to another approved foreign address.
* **I2. Hidden definitions made local.** GNU ld makes each of the
  library's hidden definitions `STB_LOCAL`. `ImageCheck.visProblems`
  refuses a shared object's localised hidden definition
  (`hiddenLocalized`). The rule becomes the executable's since #245's
  second part: a localised hidden definition of ours is accepted at its
  checked address in our pieces, and every reference to it from our
  pieces is PC-relative and lands there.
* **I3. Weak and aliased exports.** `ImageCheck.sharedExportProblems`
  requires an export to be `STB_GLOBAL` and refuses a second name at an
  entry's address. musl's lookup takes weak definitions (`OK_BINDS`),
  and 128 addresses carry more than one exported name. The rule
  accepts a weak export and an export that is a modelled alias of the
  entry at its address (by the source resolution, T-S1), and keeps
  refusing any other dynamic name at an entry. Since the loader is
  musl's, "found by the loader's lookup" (`Elf.File.lookupFinds`) is
  musl's lookup, not glibc's (T-L1).
* **I4. Exported objects.** The 33 exported objects (`stdin`,
  `environ`, `__stack_chk_guard`, the `optind` family) are refused by
  D2's rule today. The GOT slice's export rule: each is a checked
  object's definition at its checked address, and every reference to it
  from our pieces goes through its `R_X86_64_GLOB_DAT` slot (which the
  program's copy relocation can redirect), never PC-relative.
* **I5. Preemptible definitions.** CODE-MODELS.md's D1 check accepts an
  `R_X86_64_JUMP_SLOT` only for a name the library does not define.
  Under the dynamic list, exactly the listed names that the library
  defines keep their `JUMP_SLOT` and `GLOB_DAT` slots, and every other
  name the library defines has none: the check reads the list the link
  used, refuses a slot for an unlisted defined name and a direct
  reference from our pieces to a listed one, and models each listed
  call as an import (T-S1).
* **I6. `DT_INIT` and `DT_FINI` in our pieces.** The shared check
  refuses a `DT_INIT` or `DT_FINI` address in our pieces and requires
  CRT targets. musl's are the checked `dummy` functions under the weak
  aliases `_init` and `_fini`. The rule accepts a direct initialiser or
  finaliser tag at the entry of one of our functions, whose run by the
  loader is then an ordinary call in at that entry (T-S3). The
  aliases of a `static` target are MUSL.md's Q6 (a).
* **I7. Foreign objects inside the library.** Every contributing input
  is a `lean-cc` unit by its note or a recorded foreign object by its
  content hash (MUSL.md 3.7's no-glibc rule, on the shared link's map),
  with no `libgcc.a` member selected (section 3). Since GNU ld binds the
  foreign objects' references inside the library too (the dynamic list
  binds every unlisted name locally, CODE-MODELS.md's *Mixed libraries*
  concern), the check reads, for each recorded foreign object, its
  relocations against our names from the object itself and requires
  each to resolve to our checked definition, and refuses a foreign
  object that defines one of our names.
* **I8. Donated gaps.** The loader gives `malloc` the parts of each
  writable `PT_LOAD`'s first and last pages that lie outside the
  segment (`reclaim_gaps`), clipped to exclude the RELRO range
  (`dynlink.c:605–608`). The check computes those ranges as the loader
  does and requires each to meet no piece of ours, no other segment's
  range and none of the loader's metadata (`Elf.File.loaderMeta`); the
  same check applies to every executable and DSO the profile links,
  since the loader donates their gaps too. In the source, the donated
  memory reaches checked `malloc` through `__malloc_donate`'s pointer
  arguments on a call in, which needs it outside `Open.footprint`
  (T-S3).
* **I9. No TLS and no stage-1 obligations.** `libc.so` has no
  `PT_TLS`, no thread-local symbol and no TLS relocation, which the
  reader already requires (TRUST.md, *Foreign thread-local storage*);
  the check keeps requiring it. Under (A) the stage-1 code is foreign
  and has no further check; under (B) the relocation-free check of
  4.2 is added here.
* **I10. RELRO and binding.** `DF_BIND_NOW`, and the GOT, the
  `.dynamic` section and `.data.rel.ro` inside the single
  `PT_GNU_RELRO` range, as the shared check already requires, with the
  rounding musl uses (the range's start and end both rounded down to
  the page, `dynlink.c:734–735`, `:1447–1448`).

### 5.2 A program linked against `libc.so`

* **I11. The interpreter.** `PT_INTERP` is the profile's installed
  loader path, which the profile fixes at configure time, instead of
  `Elf.interpreter`'s glibc path. The run harness verifies that the
  file at that path is the checked `libc.so` (by content hash) before
  each run.
* **I12. Startup bindings.** MUSL-6's startup binding checks, with
  `__libc_start_main` now an import: `e_entry` is `Scrt1.o`'s `_start`
  contribution (`Scrt1.o` is `crt/crt1.c` built with `-fPIC`, with
  `crt1.o`'s gcc disposition under Q7), `_start`'s call reaches that
  object's `_start_c`, `_start_c`'s reference to `main` resolves to the
  executable's checked `main`, and its call of `__libc_start_main` goes
  through a `JUMP_SLOT` that names `__libc_start_main`, which I3 checks
  is `libc.so`'s checked export. The `ForeignRet` condition of MUSL.md
  3.7 (no sibling call in `_start_c`) now applies to `libc.so`'s
  statement, whose first call in it is.
* **I13. Exported functions of an executable.** Under `-rdynamic` the
  executable exports its functions, and a DSO or a `dlsym` can bind to
  them. Each such export is checked as a shared object's export is
  (an entry of ours, at its checked address, found by musl's lookup).
* **I14. Copy relocations.** An `R_X86_64_COPY` in the executable for a
  `libc.so` object (`stdout`, `environ`) or a DSO's (`t`) is lane D's
  rule already; the GOT slice's statement must say that `libc.so`'s
  object then lives at the copy (I4).

### 5.3 A program that loads a shared object at run time

The executable's image needs nothing beyond 5.2: `dlopen` is an
external call, and what it does is the loader's (T-L1). A DSO that
`lean-cc` builds is checked by its own shared link as a `.lib` library,
whose start is the end of the loader's relocation of it in `dlopen`,
before its constructors (musl's order, `do_init_fini` after
`reloc_all` and the RELRO `mprotect`). Beyond today's shared check it
needs:

* **I15.** exported objects (`i`, `t`): the GOT slice (I4);
* **I16.** a constructor in our units (`tls_align_dso.c`'s `init`): an
  `DT_INIT_ARRAY` slot whose target is one of our functions, run by the
  loader as a call in, where the first slice requires CRT targets (I6);
* **I17.** TLS in a shared object: a `PT_TLS` with our thread-local
  symbols, `R_X86_64_DTPMOD64` and `R_X86_64_DTPOFF64` relocations
  (`Elf.File.dynRelocErrors` accepts none), thread-local dynamic
  symbols (`Elf.File.dynamicErrors` refuses them), a relocated pointer
  in the TLS initialisation image (`tls_init_dso.c`), and the
  general-dynamic call sequence, with the anchor rule
  (`ImageCheck.place`'s `.anchorTls`) extended to our thread-local
  pieces. This is TLS-GD (section 7).

musl never unloads a library (section 2), so the `.lib` statement's
"one loaded instance" ends only at process exit.

### 5.4 The trusted changes

Specification (`VerifiedCCSpec`):

* **T-S1. Interposition in a library link** (`VerifiedCCSpec/C/LinkAttrs.lean`).
  `LinkEnv.overrides` lets the environment's definition prevail over a
  weak one only. Under `--dynamic-list` the program's `malloc` prevails
  over `libc.so`'s strong one, and `libc.so`'s own calls reach it
  (`regression/flockfile-list` defines `malloc`, `calloc`, `realloc`,
  `free` and `aligned_alloc` so that musl's internal allocations use
  them, then checks freed memory for clobbering; without interposition
  those allocations bypass its allocator, and the test passes without
  testing what it is for). The change: a library link carries its
  preemptible set (the dynamic list's names), and resolution lets the
  environment's definition of a preemptible name prevail over any of
  the units' (a call of it from the units is then a call out); together
  with exported aliases of the same entity for I3.
* **T-S2. Callbacks** (`VerifiedCCSpec/C/Step.lean`, the source
  semantics' call rule). Milestone 14's callback registration (#236),
  without which `libc.so`'s statement stops at `main` (4.3). This is an
  existing plan item, listed because the shared profile depends on it.
* **T-S3. The library's start under musl's loader**
  (`VerifiedCCSpec/Correctness.lean`, *Executables and shared objects*,
  and the `.lib` premises in TRUST.md, *Shared objects*). (i) The
  modelled start of `libc.so` is the loader's transfer to the program,
  and the premise that nothing calls our units before the start becomes:
  the loader's earlier calls into our units (stages 2b and 3) leave the
  state the initial state describes. (ii) That initial state holds the
  loader's writes to libc's globals (section 2's stage 3 list), one of
  K19's three routes in its library form; the list is an inventory item
  checked against `dynlink.c`. (iii) A direct initialiser or finaliser
  tag at our function is a call in (I6, I16). (iv) The donated gaps
  are outside the footprint (I8).
* **T-S4. Dynamic TLS** (the source and target semantics of milestone
  10's TLS). The general-dynamic model: `__tls_get_addr` with musl's
  contract (the module's block for the calling thread, which exists
  from `dlopen`'s return or the thread's start, and never allocated by
  the call), the TLS map extended at `dlopen`, and the target's
  `DTPMOD64` and `DTPOFF64` slots. This extends decision D11, which
  leaves dynamic TLS out of milestone 10's first version.

Trusted tooling:

* **T-I1** to **T-I10**: the checks I1 to I10 of 5.1 in
  `ImageCheck.lean` and `Elf.lean`, and the profile's shared link mode's
  adapters in `Driver/CheckImage.lean`.
* **T-I11** to **T-I17**: the checks of 5.2 and 5.3.

Trusted facts (`docs/TRUST.md`):

* **T-L1. musl's dynamic loader.** A section beside *The dynamic loader*
  for musl 1.2.5's: it maps the program's dependencies outside the
  executable's pages; it relocates every object eagerly before the
  program's entry (and before `dlopen` returns), binding a `JUMP_SLOT`
  or `GLOB_DAT` to the first definition in its lookup order, weak
  definitions included, and a copy relocation's references to the
  copy; it writes no other byte of a checked image but the listed ones
  (its own globals in `libc.so`, the donated gaps after they are
  donated, `DT_DEBUG`); it applies each RELRO range after relocating;
  it runs constructors after relocation and RELRO, dependencies first;
  it never unloads. Run premises: `LD_PRELOAD` unset and
  `LD_LIBRARY_PATH` set only by the run harness to the profile's
  directories. Under (A) these are facts about gcc's compilation of
  musl's loader; under (B), about `lean-cc`'s.

## 6. Question 4: the test plan

**Two runs.** MUSL-7's static run stays as MUSL.md designs it: every
test linked against `libc.a`. The shared build adds a dynamic run of the
stock suite: every `.exe` target linked against `libc.so` as libc-test
intends, which is every `functional`, `regression` and `math` test and
`api/main.exe`, the five tests of section 1 and `musl/pleval.exe`, with
the `*-static.exe` targets left to the static run. A narrower dynamic
run of the five alone would leave out the 199 `math` tests' and the
other 139 `functional` and `regression` tests' dynamic variants, which
are libc-test's own tests and the only ones that exercise `libc.so` under
real programs. **Recommended: the whole dynamic run.**

**The record.** Each dynamic test's record carries MUSL.md 3.7's three
fields for its executable, and two more:

4. the `libc.so` verdict (its image checked, the same for every test of
   the run) and the foreign objects of `libc.so` that the test's run can
   reach: under (A) always the loader, so every dynamic test is
   foreign-backed in this field, as every glibc-linked program's
   startup runs through glibc's `ld.so`;
5. for a test with a DSO, the DSO's verdict and the objects it holds.

A dynamic pass is evidence for the executable's units under the
conditions MUSL.md gives for field 1 to 3, the loader facts (T-L1) and
the external-call contracts. It is not evidence about musl's code in
`libc.so` until the composition (SQ2) and the callback registration
(T-S2) exist; until then field 4 records `libc.so`'s runs as
structural. The static run remains the evidence for musl's code.

**The five tests.**

| Test | Executable | DSO | Evidence |
|---|---|---|---|
| `functional/tls_align` (dynamic) | `lean-cc` (application role) | gcc until TLS-GD and the constructor and object-export rules (I15–I17), then `lean-cc` | foreign-backed (loader; DSO until it is `lean-cc`'s) |
| `functional/tls_align` (`-static`) | MUSL.md's static run (gcc for the DSO object, Q7) | — | MUSL.md |
| `functional/dlopen` | `lean-cc`; its `(void (*)(void))dlsym(...)` and `(void *)main` are conversions between object and function pointers, which C17 does not define (J.5.7 lists them as a common extension; POSIX requires the first for `dlsym`); they need a recorded disposition (an extension contract the profile states, or the test classed outside the evidence) | `lean-cc` after the GOT slice (I15) | foreign-backed (loader); the call of `f` is `callUB` until T-S2 |
| `functional/tls_align_dlopen` | `lean-cc` | as `tls_align` | foreign-backed |
| `functional/tls_init_dlopen` | `lean-cc` | gcc until TLS-GD | foreign-backed; the call through `f` is `callUB` until T-S2 |
| `regression/tls_get_new-dtv` | gcc until milestone 10 and musl's own thread runtime (MUSL.md's K17) | gcc: it also holds a `long double` object, which a recorded patch could drop with `h`, but the threads keep the test outside the evidence anyway | outside the evidence (threads) |

**Which stay foreign-backed.** Under (A) every dynamic test, through the
loader; and the TLS DSOs' tests until TLS-GD. None of the five is
evidence for the loader under any option but (C).

**New fixtures** (each beside the PR that adds its rule):

* `libc.so` checker-level negatives, one per check of 5.1: `e_entry`
  moved; a hidden definition referenced through the GOT; an unlisted
  defined name with a `JUMP_SLOT`; a listed one called directly; an
  export alias that is not a modelled alias; `DT_INIT` at an address
  inside one of our functions that is not its entry; a foreign object that
  defines one of our names; a donated gap that meets a piece (a linker
  script that puts a section there, refused by the mode's option list,
  so the negative is checker-level); a selected `libgcc.a` member.
* An interposition pair: a program defining `malloc` (as
  `regression/flockfile-list` does) whose `fopen` allocation reaches it,
  and its control without the definition.
* The startup chain: a minimal dynamically linked `int main(void) {
  return 0; }`, its `Scrt1.o`-to-`libc.so` bindings asserted (I12), and a
  checker-level negative whose `_start_c` reference to `main` is changed
  to another function of the executable, refused.
* A `dlopen` of a `lean-cc` DSO with a constructor that calls one of
  its exports (the existing PR 6b fixture's shape, with musl's loader).
* A copy relocation of `stdout` in a non-PIE executable whose `printf`
  output and `libc.so`'s own `stdout` use agree.

## 7. Question 5: the implementation plan

The shared build comes after MUSL-7: it reuses every static-profile
rule. Sizes are rough review sizes (S: under a day, M: about a day, L:
several PRs).

1. **MUSL-SH-1: this design.** Docs only.
2. **MUSL-SH-2 (S): the inventory.** A script that rebuilds the
   measurements of section 2 from the pinned sources (the link's
   objects and options, the relocation and symbol counts, the loader's
   boundary lists, the stage-3 writes of T-S3 (ii)), with a stock
   control, so that the checks of 5.1 can cite it. Depends on MUSL-3's
   manifest.
3. **MUSL-SH-3 (M, TRUSTED): musl's loader facts** (T-L1) and the
   interpreter path (I11) in `Elf.lean`, with the run harness's
   content-hash check. Goes to Kim.
4. **The GOT slice (L, milestone 6, #859)**: function addresses in PIC
   units, data imports and exports through the GOT, copy relocations'
   statement premise, mixed libraries. Not this design's; every later
   step needs it, and #645 (the library statement's simulation) with it.
5. **MUSL-SH-4 (M, TRUSTED spec): interposition and exported aliases**
   (T-S1), and the library's start under musl's loader (T-S3). Goes to
   Kim; depends on the attributed-link theorem MUSL.md section 4 already
   requires (K5) and on the GOT slice's statement.
6. **MUSL-SH-5 (L, TRUSTED tooling): the image check of `libc.so`**
   (I1 to I10), with the checker-level negatives of section 6. Depends
   on 4 and 5.
7. **MUSL-SH-6 (M): the profile's shared link mode** in the driver
   (section 3), with the `protected` patch to `stdio_impl.h` recorded
   in MUSL-3's manifest, and the loader's disposition (gcc, under (A))
   recorded as foreign objects. Depends on 6 and on MUSL-6 (whose
   no-glibc rule and archive naming it reuses).
8. **MUSL-SH-7 (M): the profile's dynamic executable link** (I11 to
   I14) and the `-rdynamic` export check. Depends on 3 and 7.
9. **MUSL-SH-8 (M): the dynamic run** of libc-test (section 6), with
   records carrying fields 4 and 5, the test DSOs gcc-built where the
   table says so. Depends on 8 and MUSL-7. This is where the five tests
   first run.
10. **Later, outside milestone 12's exit:** TLS-GD (T-S4, I17, the
    general-dynamic lowering; after milestone 9's TLS lowering and
    milestone 10's admission, extending D11), which moves the TLS DSOs
    to `lean-cc`; callback registration (T-S2, milestone 14); the
    composition statement (SQ2); option (B)'s loader compile, if it
    is ruled.

Dependencies on milestones 6, 9 and 10:

* **Milestone 6 (PIC):** the GOT slice (#859) and the library statement's
  remaining part (#645). Nothing in the shared build is reachable
  without them: musl's PIC units take external function addresses and
  read external objects.
* **Milestone 9 (inline assembly; Q4 ruled (A2)):** every musl unit's
  system calls and the thread pointer, as for the static profile; the
  shared build adds none of its own under (A), and under (B) the
  loader's `CRTJMP` and `GETFUNCSYM` need the foreign-stub patch.
  Milestone 9's TLS lowering and complex slice are also prerequisites
  (TLS-GD; no `libgcc` helper).
* **Milestone 10 (concurrency, TLS):** `regression/tls_get_new-dtv`'s
  threads, the admission of `_Thread_local` units, and D11's extension
  to dynamic TLS. `libc.so` itself has no TLS and needs none of it.

## 8. Questions for Kim

These change a guarantee, a trusted file or PLAN.md's reading.

* **SQ1. The loader (4.2).** (A) gcc-built loader as the environment,
  under the nonlocal-transfer exclusion and Q7's note (recommended);
  (B) `lean-cc` compiles it, still the environment in the statement,
  which needs a ruling on `setjmp` units and adds robustness evidence
  only; (C) the loader inside the theorem, a verification project
  nothing schedules.
* **SQ2. Composition (4.3).** Whether the dynamic run's tests should
  ever be evidence for musl's code: that needs a composition theorem
  for an executable and a library each with its own statement. (a) Not
  in milestone 12: the dynamic run is evidence for the executables'
  units only, and the static run carries the evidence for musl
  (recommended); (b) plan the composition as a milestone 12 or 14 item.
* **SQ3. Interposition (T-S1).** (a) Keep musl's `--dynamic-list`,
  with the trusted interposition change (recommended:
  `regression/flockfile-list`'s dynamic variant needs it); (b) link
  with `-Bsymbolic-functions` instead, a recorded build deviation that
  needs no interposition change but binds musl's internal allocation
  calls in the library, so an application's allocator no longer sees
  them and that test no longer tests what it is for; it is recorded as
  such.
* **SQ4. The dynamic run's scope (section 6).** The whole stock suite
  (recommended) or only the five tests.
* **SQ5. The trusted changes of 5.4** (T-S1, T-S3, T-S4, T-L1, and the
  tooling checks T-I1 to T-I17), each through its own PR.
