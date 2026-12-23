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
linker, not only the five. One target is the exception:
`musl/pleval.mk` replaces its dynamic report with a `touch` ("`__pleval`
is no longer public"). Section 6 takes that up.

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
into `LIBCC` `-lgcc -lgcc_eh`. No version script is used.
`dynamic.list` is an explicit list of names: most of musl's public data
objects (`environ`, `stdin`, `optind`, `tzname`, `__stack_chk_guard`
and others) and the eight allocation functions (`malloc`, `calloc`,
`realloc`, `free`, `memalign`, `posix_memalign`, `aligned_alloc`,
`malloc_usable_size`). It is not every exported object: seven defined
dynamic objects are not listed, `in6addr_any`, `in6addr_loopback`,
`_ns_flagdata`, `_dl_debug_addr` and `__optpos`, and the alias spellings
`_environ` and `___environ` of the listed `__environ`, so the library's
references to them are bound inside it. The inventory
(`scripts/musl_shared_inventory.py`, MUSL-SH-2) reports the exported
objects and the listed names separately.
`configure`'s comment (`:610–614`) gives the reason for the list:
public data must stay interposable for copy relocations, everything
else is bound at link time, and the list is used rather than
`-Bsymbolic-functions` so that the allocation functions stay
interposable too. The link map shows three `libgcc.a` members selected,
all for complex multiplication (`_mulsc3.o`, `_muldc3.o`, `_mulxc3.o`,
called by gcc's `cpowf`, `cpow` and `cpowl`).

**The image.** `lib/libc.so` is `ET_DYN` with no `PT_INTERP`, no
`PT_TLS` and no `DT_SONAME`, and its `e_entry` is `_dlstart`. It is
also the dynamic linker: `make install` makes
`$(syslibdir)/ld-musl-x86_64.so.1` a link to it (`:212–213`). The
`PT_INTERP` of a program `musl-gcc` links dynamically is fixed by the
generated specs, not by the installation: the measured build used a
private `--prefix`, its `make install` could not create the link under
`/lib`, and still its `lib/musl-gcc.specs` and every test executable
name `/lib/ld-musl-x86_64.so.1`. The profile therefore passes its own
interpreter path to the linker explicitly (`-Wl,-dynamic-linker`,
section 3) and does not infer it from an installed link. `libc.so` has
four `PT_LOAD`s, a `PT_GNU_RELRO`, and 17 dynamic entries, the
terminating `DT_NULL` included: `DT_INIT` and `DT_FINI` but no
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
The stock `DT_INIT` and `DT_FINI` target `_init` and `_fini`, which are
weak aliases of the empty `static` functions `dummy` in
`src/env/__libc_start_main.c:11` and `src/exit/exit.c:13`: musl's
`libc.so` has no CRT object. Without `-z now`, `.got.plt` straddles the
end of the RELRO range (`.got.plt` at `0x9ffe8`, size `0x48`; RELRO
ends at `0xa0000`).

**The loader.** `ldso/dlstart.c` (163 lines) and `ldso/dynlink.c`
(2,441 lines) are C; `src/ldso/x86_64/dlsym.s` and `tlsdesc.s` are
the assembly PLAN.md already excludes. In an ordinary launch the kernel
maps the program and its `PT_INTERP`, and starts the interpreter at
`libc.so`'s `e_entry`, `_dlstart`; the loader later transfers to the
program's `e_entry`, normally `Scrt1.o`'s `_start`. These are two
different control transfers, and the profile checks both (I1, I12). The
loader runs in stages, in this source order:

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
* *Stage 2b*, `__dls2b` (`:1776`), writes `__hwcap`, `libc.auxv`,
  `libc.tls_size` and `libc.tls_align`, then sets up the thread pointer
  on the loader's static `builtin_tls` by calling `__copy_tls` and
  `__init_tp` (`src/env/__init_tls.c`, libc's own code), and finds
  `__dls3` by name.
* *Stage 3*, `__dls3` (`:1799`):
  1. writes `__environ`, `libc.page_size` and `libc.secure`, and reads
     `LD_LIBRARY_PATH` and `LD_PRELOAD` unless the process is secure;
  2. donates the unused parts of the executable's and `libc.so`'s
     writable pages to `malloc` (`reclaim_gaps`, `:614`, called at
     `:1958–1959`), and later those of each library loaded at startup
     (`:1200`, only while `runtime` is false);
  3. maps the preloads and the program's dependencies (`load_preload`,
     `load_deps`), each mapping raising `__default_stacksize` to its
     `PT_GNU_STACK` size if larger (`:737–738`, `:1450–1451`);
  4. computes the static TLS layout (`update_tls_size`) and, if the
     builtin block is too small, allocates the initial block with
     `calloc`;
  5. relocates every object after the executable, `libc.so` included,
     then the executable last (`reloc_all(app.next)`,
     `reloc_all(&app)`, `:2028–2029`), applying each RELRO range after
     its object's relocations. `libc.so` is thus relocated twice, in
     stage 2 and here; the executable comes last because its copy
     relocations copy objects whose pointers the earlier passes
     relocate, so the copies of `stdout`, `environ` or `t` hold the
     relocated values;
  6. copies the TLS images into the initial block (`__copy_tls`, then
     `__init_tp` on the new block), after relocation, "since the TLS
     images might have contained relocated addresses";
  7. sets `__malloc_replaced` and `__aligned_alloc_replaced` when the
     program's lookup of the allocation functions finds a definition
     outside `libc.so`, fills `DT_DEBUG`'s debug record, switches to
     run-time mode (`runtime = 1`), sets `errno` to 0, and jumps to the
     program's entry with `CRTJMP` (`:2075`), inline assembly that
     replaces `%rsp` and jumps.

  The writes listed are the loader's own stores; the calls it makes
  (`__copy_tls`, `__init_tp`, `calloc`, `__malloc_donate` through
  `reclaim_gaps`, `open`, `mmap`, `snprintf` and the rest) write through
  libc's code, and the inventory lists them apart (MUSL-SH-2).

At run time the same unit provides `dlopen`, `__dlsym`, `dladdr`,
`dl_iterate_phdr`, `__libc_start_init` (which runs the constructors,
`do_init_fini`) and `__libc_exit_fini`. `dlopen` fails in two ways:
an ordinary return through its `end` label (a missing file: `load_library`
returns null), and a `longjmp` to a `setjmp` in `dlopen` itself, which
rolls the load back (`:2134–2135`; 12 `longjmp` sites, reached from a
relocation or dependency failure). `dlclose` (`src/ldso/dlclose.c`) only
validates the handle: musl never unloads a library.

musl binds eagerly in the common case: `do_relocs` resolves every
`R_X86_64_JUMP_SLOT` when it relocates (`:425–447`), with no
call-time PLT resolution. The exception is a run-time `dlopen` with
`RTLD_LAZY`: `prepare_lazy` (`:2079`) keeps the `JUMP_SLOT` and
`GLOB_DAT` relocations whose symbol is still missing for a later load to
resolve, unless the image's flags mark it `DF_BIND_NOW` or `DF_1_NOW`.
musl applies a library's RELRO protection with `mprotect` after
relocating it (`:1425–1427`). Its symbol lookup accepts weak definitions
as definitions (`OK_BINDS`, `:303`).

For dynamic TLS a newly loaded module's storage is reserved with the
DSO's own allocation in `load_library`; `install_new_tls` (`:1649`)
then initialises the module's block for every existing thread and
publishes the new DTV entries, before the load's constructors run. So
musl's `__tls_get_addr` (`src/thread/__tls_get_addr.c`, C) is a lookup
that never allocates.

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
run through the loader as a command (`ld-musl-x86_64.so.1 ./t.exe`,
which bypasses the executable's `PT_INTERP`), all five pass, which is
the reference run (MUSL.md's K13 for the static one). The reference
path under `/lib` is not writable here, so the ordinary interpreter
launch was first measured through the run guard, as a smoke run of the
guard (MUSL-SH-3, `scripts/musl_run_guard.py`, 2026-12-22): an
unprivileged user and mount namespace with an overlay that places the
hash-checked `libc.so` at `/lib/ld-musl-x86_64.so.1`. A `musl-gcc -pie
-fPIE -Wl,-z,now` program (`PT_INTERP` `/lib/ld-musl-x86_64.so.1`,
`DT_NEEDED` `libc.so` only), launched by its interpreter against the
gcc-built `libc.so` of this build (`--libc=` that file, `--sha256=` and
`--exe-sha256=` the two files' digests), printed its output and returned
its status (3), with `evidence` true in its record; the host's `/lib`
was unchanged. Neither image was checked: the smoke run says nothing of
image acceptance, and this build's `libc.so` lacks the eager-binding tag
the reader requires. The five tests have not been run that way: the
guard refuses `functional/tls_align`, whose executable needs another
library at startup (its `DT_NEEDED` list); the other four pass the
guard's name check, but they load a DSO after the entry, which is
outside Theorem 2D's application. What each test needs:

| Test | Its executable | Its DSO |
|---|---|---|
| `functional/tls_align` | `DT_NEEDED` for `tls_align_dso.so` as well as `libc.so`; imports the DSO's object `t` (an `R_X86_64_COPY` in the non-PIE executable) | `tls_align_dso.so`: eight `__thread` objects, a `static` constructor (`__attribute__((constructor))`) that stores four of their addresses, converted to `unsigned long` (C17 6.3.2.3p6), into the exported object `t`; general-dynamic TLS (an `R_X86_64_DTPMOD64` and an `R_X86_64_DTPOFF64` for each of the four, and `__tls_get_addr` calls) |
| `functional/dlopen` | `-rdynamic`; finds its DSO beside `argv[0]` (`t_pathrel`); `dlopen(RTLD_LAZY\|RTLD_LOCAL)`, `dlsym` of `i` and of `f`, a call of `f` through the converted pointer that changes `i`; then `dlopen(0)`, where `dlsym(g, "i")` must fail (the DSO is local) and `dlsym(g, "main")` must equal `(void *)main`; then the same DSO again with `RTLD_GLOBAL`, after which `dlsym(g, "i")` must find the original `i`; `dlclose` | `dlopen_dso.so`: exports the object `i` and the function `f` |
| `functional/tls_align_dlopen` | `dlopen("src/functional/tls_align_dso.so")`, a path relative to the working directory, then `dlsym` of the object `t` | `tls_align_dso.so`, loaded at run time, so its TLS is dynamic |
| `functional/tls_init_dlopen` | `dlopen("src/functional/tls_init_dso.so", RTLD_NOW\|RTLD_GLOBAL)`; assigns `dlsym`'s `void *` to a function pointer without a cast and calls it | `tls_init_dso.so`: `__thread char *tls = buf;`, so its TLS initialisation image (`.tdata`) holds an `R_X86_64_RELATIVE` field; `gettls` returns `tls`, which the executable reads with `strcmp` |
| `regression/tls_get_new-dtv` | `-Wl,-rpath='$ORIGIN'`; creates ten threads, which wait at a barrier, before `dlopen("tls_get_new-dtv_dso.so", RTLD_NOW)`; the main thread joins the barrier after the load, so each worker's first arrival can come after it; each worker then calls the DSO's `f` (assigned from `dlsym` without a cast), which returns the address of the `__thread` object `v` | `tls_get_new-dtv_dso.so`: `__thread` objects, one of them `long double` (`y`, whose address `h` returns; nothing calls `h`) |

## 3. Question 1: what building `libc.so` with `CC=lean-cc` needs

Everything the static profile needs (MUSL.md sections 3 and 4, and its
PRs MUSL-1 to MUSL-7) is a prerequisite; this section lists only what
the shared build adds. Each row says what `lean-cc` does today and
where the gap is closed.

**Compiling musl's units as PIC.**

| Need | Today | Where |
|---|---|---|
| a PIC code model | `Opts.codeModel = .pic` for `-fpic` and `-fPIC` (PIC PRs 3 and 6a; `Driver.CUnit.codeModelOf`), with a local alias for every external function and calls of the unit's own functions through it (D1 of `docs/design/CODE-MODELS.md` section 10) | done |
| the address of an external function in a PIC unit (hidden ones included: `src/stdio/stdout.c:12–14` initialises `__stdout_FILE` with `__stdout_write`, `__stdio_seek` and `__stdio_close`) | refused in every PIC compile for every function with external linkage, whatever its visibility (`Driver.FnAddr`, `[driver.fn-addr-pic]`, fn-ptr F3a). Two different needs lie behind it: an exported function's address must be the same in the library and in a non-PIE executable, which takes the function's canonical PLT entry (C17 6.5.9p6), and a hidden function's address needs a rule for an address taken in one unit of a definition in another, though no consumer can import it by that hidden name | the GOT model, #859 (milestone 6), with a rule for each; `&f` and function-pointer parameters and results also need fn-ptr F3b |
| a reference to a default-visibility object defined in another unit (`__environ`, `stdout`, `optind`) | the first slice imports and exports no object (D2, D3) | the GOT slice, #859: a listed object through the GOT, so that it stays interposable and the program's copy relocations bind musl's references too; an unlisted one (`in6addr_any`) bound in the library |
| a reference to a hidden object or function defined in another unit (`__libc`, `__hwcap`, `__stdout_FILE`, most of musl's internal calls) | a hidden definition is accepted in a static link (#245) | the GOT slice states two rules. Code refers PC-relatively (`R_X86_64_PC32`, `R_X86_64_PLT32`), which GNU ld resolves inside the library. An address constant in static data cannot be PC-relative: `stdout.lo` has `R_X86_64_64` fields for `__stdout_FILE`, `__stdio_close`, `__stdout_write` and `__stdio_seek`, which become `R_X86_64_RELATIVE` words of the library, adjusted by its load bias (static address initialisers, C17 6.6p7–p9 and 6.7.9p4). The image check confirms both (I2) |
| own-unit calls of a name the dynamic list keeps preemptible | under `pic` a unit's calls of its own external functions go to the local alias (D1), so they would bind in the library whatever the loader binds the name to | a compile-side rule in the profile: no local alias for a listed name, so that its calls go through the PLT, with the list recorded in the unit's note and I5 refusing an image where an own-unit call bypasses the slot. In gcc's stock objects no relocation of a defining `.lo` names a listed function it defines (`readelf -r`); that does not rule out a call the assembler resolved locally or an inlined one, so the guard compares the image's retained transfers with the replayed source call sites, and its fixture has a self-call whose result differs when it is bound locally |
| `__overflow` and `__uflow` declared `protected` under `#if defined(__PIC__) && (100*__GNUC__+__GNUC_MINOR__ >= 303)` (`src/internal/stdio_impl.h:69–70`); the stock image exports both as `STV_PROTECTED` | refused by `driver.visibility` (MUSL.md 3.6 (a) avoids it by building non-PIC) | a recorded patch to musl that drops the attribute (recommended), turning the two exports into `STV_DEFAULT`. Neither is in the dynamic list, so both stay bound in the library and the profile's checked bindings (I5) are the same; the only difference is that a program's own definition of either name would no longer be refused by a protected-symbol rule, which the profile does not rely on. Or a TRUSTED admission of `protected` visibility with its own export rule |
| TLS models | `lean-cc` has no TLS lowering; the intake refuses `_Thread_local` (milestone 9 lowering, milestone 10 admission) | none for `libc.so`: it has no TLS of its own (section 2), and the thread pointer is `__get_tp`'s inline assembly, MUSL.md's Q4, ruled (A2): milestone 9's inline-assembly slice. The test DSOs need the general-dynamic model, which milestone 10 leaves out (`docs/design/CONCURRENCY.md`, decision D11); that is a new item, TLS-GD (section 7) |
| complex multiplication without `libgcc` | milestone 9's complex slice lowers multiplication and division to self-contained code with no helper call (PLAN.md, milestone 9) | the same slice, for `lean-cc`'s own units: `cpow` and `cpowf` then select no `libgcc.a` member. Whether the link as a whole selects none depends on every other input: `cpowl` is `long double`, whose disposition is MUSL.md's Q3; if it is a gcc-built foreign object, it selects `_mulxc3.o`. The link's rule is one (below): a selected member is admitted only as a recorded foreign object, derived from the map |

**The checked `-shared` link.** The driver's checked shared link
(`Driver/Build.lean`, `sharedRefusal`, `sharedLdOptions`,
`sharedZKeywords`; `docs/DRIVER.md`, *Shared objects*) is built for a
first-slice library: `lean-cc` units and GCC's four CRT objects,
authenticated, and nothing else. musl's rule differs in each of these:

* `-nostdlib`: refused ("a freestanding link (-nostdlib) has none of
  GCC's CRT objects"). musl's `libc.so` has no CRT object at all; its
  stock `DT_INIT` and `DT_FINI` target the two `dummy` aliases (section
  2), and the profile's link checks the selected implementations and
  their provenance (I6).
* `-Wl,-e,_dlstart`: `e` is outside `sharedLdOptions`. The entry is the
  interpreter's entry for every dynamically linked program of the
  profile (the program's own entry is its `_start`, I12), so the
  profile checks it (I1) rather than leaving it unvalidated, as the
  shared check does today (`ImageCheck.entryProblemsOf`).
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
* `-Wl,--exclude-libs=ALL`: outside the list. GNU ld makes the symbols
  of the archives' members hidden, so they are neither exported nor
  preemptible. The export check reads the outcome in `.dynsym`; the
  internal references to a selected member and its winner are I7's
  member check.
* `--gc-sections`, `--hash-style=both` and `--no-undefined` are already
  listed.
* No `-z now`: the driver links with it and the reader accepts any of
  `DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW` (CODE-MODELS.md section 10).
  The profile adds `-Wl,-z,now -Wl,-z,relro` to musl's rule, a recorded
  build-flag change with no source change; GNU ld then emits
  `DF_BIND_NOW` and `DF_1_NOW`, and the whole `.got.plt` lies inside
  RELRO. At startup musl binds eagerly with or without the flags; at
  run time the flags decide whether `prepare_lazy` may defer an
  unresolved relocation under `RTLD_LAZY` (section 2), so for a test
  DSO they change behaviour too.
* Foreign objects: the assembly units, the loader if it is not
  `lean-cc`'s (section 4), and the units MUSL.md's Q7 builds with gcc.
  `link.shared.foreign` refuses any foreign object but the CRT's in a
  `-shared` link; a mixed library is CODE-MODELS.md section 10's
  *Open* item, which the GOT slice revisits.
* `LIBCC`: allowed, with each member the map shows selected admitted
  only as a recorded foreign object by content hash, and any other
  selected member refused (I7). With `cpowl` built by `lean-cc` or left
  out, the expected set is empty.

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
and `-Wl,-dynamic-linker` naming the profile's installed loader; and,
per target, the inputs its `.mk` adds: `-rdynamic` for
`functional/dlopen`, `tls_align_dso.so` as a second `DT_NEEDED` for
`functional/tls_align`, `-rpath='$ORIGIN'` for
`regression/tls_get_new-dtv`. Two tests open their DSO by a path
relative to the working directory (`src/functional/...`), so the run
harness runs every dynamic test from libc-test's root, as its Makefile
does, and records any path adaptation in the test's record.

A test DSO built by `lean-cc` needs a checked `-shared` link of its
own: the specs' recipe is a `-nostdlib` link, which the existing shared
driver refuses, and changing the CRT hashes alone would leave the driver
choosing the host's start files, search paths and dependencies. The
profile's DSO mode (MUSL-SH-7) owns that recipe: musl's `crti.o` and
`crtn.o`, by the recorded build's content hash, where the first slice
compares the host gcc's (`-print-file-name=crti.o`, glibc's here), GCC's
`crtbeginS.o` and `crtendS.o` as today, `libc.so` as the only
dependency, and the same input and dependency checks as the library
mode. The image checks are in section 5.

## 4. Question 2: the dynamic loader and the correctness statement

### 4.1 What the statements say today

A dynamically linked executable's statement (lane D,
`docs/design/LINKING.md`; `docs/TRUST.md`, *The dynamic loader*) takes
the kernel, the dynamic loader and every shared library as the
environment, and the loader's behaviour as trusted facts: the loader
applies every relocation before `e_entry` and binds eagerly, and the
only other bytes of the image it writes are its own metadata
(`DT_DEBUG`, and on the PIE path its adjustments to the dynamic pointer
tags), and so on. In the glibc lane the reader fixes the interpreter to glibc's
`/lib64/ld-linux-x86-64.so.2` (`Elf.Loader.glibc.interp`,
`VerifiedCC/Target/Elf.lean`), and the premises are glibc 2.34's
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
    which is MUSL.md's Q2 with the loader added to the foreign side.
    The nine loader definitions that win over weak libc ones are K5's
    strong foreign override (a foreign strong definition prevailing
    over a checked weak one), not `ImageCheck.weakTies`, which detects a
    selected foreign *weak* definition; K5's source link and the foreign
    interfaces carry the nine winners.
  * Every dynamically linked test's startup runs through gcc's code, as
    a glibc-linked program's runs through glibc's `ld.so`. The lookup
    and loading policy of every `dlopen`, `dlsym` and `dladdr` result is
    gcc-built `dynlink.lo`'s, though the runs are mixed: the public
    `dlsym` entry is `dlsym.s`, a TLS address goes through checked
    `__tls_get_addr`, and `dlopen` runs constructors that can be checked
    units, and calls checked libc functions such as `calloc`, `open` and
    `mmap`.
  * `lean-cc` compiles 2,604 fewer lines of musl. No PLAN.md change is
    needed beyond Q7's note, if Kim reads the nonlocal-transfer
    exclusion as covering `dynlink.c`.
* **(B) `lean-cc` compiles the loader; the statement still treats it as
  the environment.** The same theorem as (A), with the loader's pieces
  classed in the image check as environment code inside the image
  (their bytes accounted to their notes, but opaque to the model, as the
  CRT's are in a first-slice library). No run of the program starts in
  the loader units' initial state, since stage 1 runs before its own
  image is relocated (so the image's pointer-valued data are not the
  values `C.InitMem` describes) and stage 3 ends in `CRTJMP`; so no
  theorem is applied to them. Theorem 2 would not even hold of them
  unconditionally: `dynlink.c`'s rollback resumes after `setjmp`, which
  `lean-cc` does not model, and a non-`volatile` automatic object
  changed between the `setjmp` and the `longjmp` has the indeterminate
  value of C17 7.13.2.1p3. A unit theorem for the loader is therefore
  conditional on admitted source and on stated transfer semantics, which
  do not exist; under (B) the loader is a compile-only route.
  Consequences, beyond (A)'s:
  * Robustness evidence only, of the kind PLAN.md's *Testing* item 4
    gives: every dynamically linked test runs `lean-cc`'s code for 2,604
    lines of real loader. No guarantee is added.
  * `dynlink.c`'s `setjmp` needs a ruling: MUSL.md 3.5 makes a `lean-cc`
    unit that calls `setjmp` foreign because nothing in `lean-cc`
    honours a second return. Under (B) its compiled rollback path after
    `longjmp` is unguarded by any argument, and a miscompile there shows
    only when a `dlopen` fails by rollback (a relocation or dependency
    failure, not a missing file, which returns normally).
  * Each bootstrap phase must use only what is usable when it runs.
    Stage 1 reads the relocation records and writes the fields they
    designate, so it, and everything it reaches before its call of
    `__dls2`, must use no operand that needs a relocation not yet
    applied: no absolute address in data or a jump table, no GOT load,
    and no linked absolute address even where there is no dynamic
    relocation for it. Stage 2 has its own interval before its symbolic
    relocations are applied, in which it may reach only static
    functions, literals and static data. GCC gets this by construction
    for this code; for `lean-cc` it is a new obligation, checked on the
    image phase by phase: the code and data each phase reaches,
    transitively, including generated address constants, against the
    relocation processing permitted at that point.
  * `GETFUNCSYM` and `CRTJMP` are inline assembly with different needs.
    On x86-64 `GETFUNCSYM` is a returning RIP-relative `lea` with an
    output and a memory clobber: milestone 9's inline-assembly slice can
    take it if it states the symbolic-address operand and the ordering
    that the clobber gives, or a recorded patch moves it into a foreign
    stub. `CRTJMP` replaces `%rsp` and jumps, and never returns, which
    milestone 9's contracts cannot describe as an ordinary block; it
    needs a recorded patch that moves it into a foreign assembly object
    with the nonreturning transfer rule.
* **(C) `lean-cc` compiles the loader and the theorem covers startup
  from process entry.** The loader's run would be part of the open
  trace. That needs a source semantics for code that runs before its
  own image is relocated, integer-to-pointer conversions into the ELF
  structures it reads (C17 6.3.2.3p5 makes them implementation-defined),
  calls through function pointers computed from symbol tables and into
  newly mapped code (`docs/C-SEMANTICS.md`, [c17-151](../C-SEMANTICS.md#c17-151)),
  the `setjmp` rollback, the `CRTJMP` transfer, and, to discharge the
  loader facts rather than assume them, a functional specification of an
  ELF loader that `dynlink.c` is proved to meet. That is a verification
  project of its own, beyond milestone 14's C function specifications,
  and nothing in PLAN.md schedules it.

**Recommended: (A).** It follows from rulings the static profile
already has (the nonlocal-transfer exclusion and Q7), it adds no
obligation to `lean-cc`'s code generation, and (B) would add no
guarantee in return. (B) can follow later, as a robustness addition,
once a ruling on `setjmp` units allows it.

### 4.3 What the theorem says about a program whose startup runs through the loader

Under (A) there are two statements and no composition. Under (B) they
are the same two statements: that `lean-cc` compiled the loader adds
nothing to either, since neither applies Theorem 2 to the loader's run.

* **The executable** (lane D's statement, with musl's loader facts,
  T-L1): its image refines its own units' open semantics from the
  checked startup state, the state the loader and the startup code leave
  at the first call into the executable's checked code. That first call
  is the first eligible call-in, which need not be `main`: a startup
  DSO's constructor can call an executable export, and `fopen` in a
  constructor can reach a preempting executable allocator before
  `main`. The effects of such earlier call-ins reach `main`'s state
  through the trace. Every call to `libc.so` is an external call under
  the source semantics' contract for that function (C17's library
  clauses as `docs/C-SEMANTICS.md`'s external contracts state them).
  C17 states no contract for `dlopen`, `dlsym`, `dlerror` or `dlclose`,
  and a name without a contract gets `Contract.any`
  (`VerifiedCCSpec/C/Env.lean`), which allows any result; the profile
  therefore states their POSIX and musl contracts (results, memory,
  the loaded objects' callbacks) before a claim rests on them, and a
  run that relies on the default contract is recorded so. This is what
  a glibc-linked program gets today.
* **`libc.so`** (the `.lib` profile, changed as T-S3 states): its image
  refines musl's checked units' open semantics, from a modelled start
  at the loader's transfer to the program's entry, under the trusted
  premise that the loader's earlier calls into libc's units left the
  state that the initial state describes (with the loader's listed
  writes to libc's globals in it, K19's library form). The loader's
  later work is placed on the trace's boundaries: what it does inside a
  pending external call (`dlopen`, `dlsym`, `__libc_exit_fini`) is that
  call's environment step (`envStep`); a constructor or finaliser it
  runs is a call-in, nested inside the pending call; and its change of
  a new module's DTV entries in `install_new_tls` is an environment step
  inside the pending `dlopen`, while checked `__tls_get_addr`'s later
  read of them is an ordinary step of libc's units.

What is missing, and what the static profile has, is a statement about
the whole program: that the executable and `libc.so` together refine
the C program made of the test's units and musl's units. The static
guarantee is itself conditional: a static image is compared with the
combined checked units under its attributed-link and startup
prerequisites, its recorded foreign parts and its supported domain, and
a run that crosses a foreign call or lacks those premises does not get
the comparison. A dynamic run has no such statement at all. The two
dynamic statements meet at the external-call boundary, where the
executable assumes the library contracts and `libc.so` proves only that
it refines musl's C. A composition theorem across a dynamic boundary
(two open statements, with run-time symbol resolution and
interposition) is a new statement (section 8, SQ2). Until it exists, a
dynamically linked test is evidence for the executable's units and,
separately, for each covered invocation of `libc.so`'s, but not for the
program.

There is a second gap, inside each statement, at the first call through
a pointer the units were not given:

* **`main`.** `__libc_start_main` calls `main` through a pointer that
  the executable's `_start_c` passes in, typed
  `int (*)(int, char **, char **)`. To `libc.so`'s units that is a
  function they neither refer to nor were given, so the call is
  `callUB` ([c17-151](../C-SEMANTICS.md#c17-151)). Callback registration
  alone does not make it a compatible C call: the platform ABI permits
  the startup convention, but a test's `int main(void)`, or
  `functional/dlopen`'s two-argument `main`, called through that type
  is outside C17 6.5.2.2p9 and 6.7.6.3p15 whatever contract the
  function has. The call needs a hosted startup adapter modelled
  separately, under C17 5.1.2.2.1p1, with a test for each supported
  `main` form. The joint statement, Theorem 2D, carries the same
  obligation (section 5.4, the application's acceptance item after
  T-S5).
* **Other callbacks.** Every callback a test hands to `libc.so`
  (`atexit`, `qsort`, `pthread_create`, `bsearch`, signal handlers), and
  the executable's own call of a `dlsym` result (`functional/dlopen`,
  `tls_init_dlopen`, `tls_get_new-dtv`), is `callUB` for the caller's
  statement. Milestone 14's callback registration (#236) closes this
  part: a call through such a pointer becomes an external call under a
  declared callback contract. A `dlsym` result compared with a
  function's address (`dlsym(g, "main") == (void *)main`) also needs
  the GOT slice's function-identity rule (C17 6.5.9p6).

The loss is per invocation and per trace (decision 72): a statement
covers each trace up to its first uncovered call or identity
operation, including the checked effects before it, and covers
independent call-ins (a library call the executable makes, a callback
already representable by a used foreign symbol) that do not pass
through one. Until the adapter and #236 exist, `libc.so`'s statement
covers its startup work before `main` and each later library call-in
whose trace reaches no uncovered call.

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
  `_start` in the static mode. The reader parses `header.entry`, but the
  shared-image path skips the executable's startup-address validation
  (`ImageCheck.sharedStartProblems`, `entryProblemsOf`); I1 is a new
  validation rule whose witness is the authenticated contribution. A
  checker-level negative sets `e_entry` to another approved foreign
  address.
* **I2. Hidden definitions made local.** GNU ld makes each of the
  library's hidden definitions `STB_LOCAL`. `ImageCheck.visProblems`
  refuses a shared object's localised hidden definition
  (`hiddenLocalized`). The executable's rule since #245's second part
  cannot be reused unchanged: it accepts a localised hidden definition
  only for a strong checked definition with a localisation witness,
  while this image has weak aliases, foreign winners (the loader's) and
  reserved names. The rule decides by the selected winner: a localised
  hidden definition whose winner is checked is accepted at its checked
  address in our pieces, a foreign winner's at its recorded
  contribution, and every reference to it from our pieces lands on the
  winner's address, a code reference PC-relatively and an address
  constant in data by an `R_X86_64_RELATIVE` word (section 3).
* **I3. Weak and aliased exports.** `ImageCheck.sharedExportProblems`
  has two branches: an export in our pieces must be a strong `STT_FUNC`
  entry, and an export outside them is checked separately. musl's
  lookup takes weak definitions (`OK_BINDS`), 128 addresses carry more
  than one exported name, and option (A) needs real foreign exports
  (`dlopen`, `dlsym`, `dladdr`, `dl_iterate_phdr`). The rule accepts a
  weak export and an export that is a modelled alias of the entry at
  its address (by the source resolution, T-S1), keeps refusing any other
  dynamic name at an entry, and authenticates each foreign export the
  profile relies on against its recorded object. Since the loader is
  musl's, "found by the loader's lookup" (`Elf.File.lookupFinds`) is
  musl's lookup, not glibc's (T-L1). That is a check of this file's hash
  tables only; the provider a run actually selects is established
  separately, in the run's lookup scope (I5, I12, T-L1).
* **I4. Exported objects.** The 33 exported objects (`stdin`,
  `environ`, `__stack_chk_guard`, the `optind` family) are refused by
  D2's rule today. The GOT slice's export rule distinguishes: a checked
  object's definition is at its checked address; a foreign one
  (`_dl_debug_addr`, the loader's, under (A)) is at its recorded
  contribution; a listed object that our pieces refer to is reached
  only through its `R_X86_64_GLOB_DAT` slot (which the program's copy
  relocation can redirect), never PC-relatively; an unlisted object
  (`in6addr_any`) is referred to locally; and an export that no unit
  refers to needs no slot (33 objects, 15 `GLOB_DAT` slots in the stock
  image).
* **I5. Preemptible definitions.** CODE-MODELS.md's D1 check accepts an
  `R_X86_64_JUMP_SLOT` only for a name the library does not define.
  Under the dynamic list a listed name the library defines is eligible
  for a slot, and an unlisted one is not. The check reads the list the
  link used and requires a slot for each reference from our pieces whose
  selected binding needs one: a call through a `JUMP_SLOT`, and an
  address-valued reference (a function pointer initialiser or `&f`)
  through a `GLOB_DAT`, so that a direct pointer cannot bypass
  interposition. It refuses a slot for an unlisted defined name and a
  direct reference to a listed one, and accepts a listed export with no
  slot when nothing refers to it (`posix_memalign` and
  `malloc_usable_size` in the stock image). A slot can resolve either
  way: to the library's own definition when nothing overrides it (a
  default `fopen` reaches libc's `malloc` through its slot), or to the
  program's (an interposed run). The existing `.lib` premise puts every
  import's destination outside our pieces, so T-S1 models both cases,
  and function identity is kept across direct calls, slot loads and
  addresses (C17 6.5.9p6).
* **I6. `DT_INIT` and `DT_FINI` in our pieces.** Two gates refuse them
  today: the driver's map-based check requires the targets to be the
  CRT's, and `ImageCheck.initFiniProblems` requires the target's bytes
  to be foreign executable bytes. musl's mode replaces both: the target
  is the entry of one of our functions, at its checked address, selected
  by the source resolution (the weak aliases `_init` and `_fini` and
  their winners), whose type is `void (void)` (musl calls a nonzero tag
  with that ABI and skips a zero one, which the rule also admits), so
  that a function with parameters at an entry does not pass (C17
  6.5.2.2p6, p9). Its run by the loader is then an ordinary call in at
  that entry (T-S3). The aliases of a `static` target, and `dummy`'s
  prototype, are MUSL.md's Q6 (a).
* **I7. Foreign objects inside the library.** MUSL.md 3.7's no-glibc
  rule on the shared link's map: every allocated contribution is a
  replayed `lean-cc` piece whose bytes match the replay, or a recorded
  foreign object's bytes by content hash, and the final relocated bytes
  are those the selected relocations give. A selected `libgcc.a` member
  is admitted only as a recorded foreign object (section 3). Since GNU
  ld binds the foreign objects' references inside the library too (the
  dynamic list binds every unlisted name locally, CODE-MODELS.md's
  *Mixed libraries* concern), the check takes an inventory of the live
  edges in both directions (a checked unit's reference to a foreign
  definition, `__libc_start_main` to the loader's `__init_tls`; a
  foreign object's reference to a checked definition, `dlsym.s` to
  `__dlsym` or the loader to `__environ`), from the objects' own
  relocations, and requires each to have its expected result: a direct
  reference, a bias-relocated word or a dynamic slot. A foreign object
  that defines one of our names is refused unless it is one of the
  enumerated winners with a matching source resolution (the loader's
  nine, K5); the negative uses an unapproved definition.
* **I8. Donated gaps.** The loader gives `malloc` the parts of the first
  and last pages of each `PF_R|PF_W` `PT_LOAD` that lie outside the
  segment (`reclaim_gaps`), clipped to exclude the RELRO range
  (`dynlink.c:605–608`), for the executable and `libc.so` at stage 3 and
  for each library loaded at startup, but not for a library loaded at
  run time (`load_library` donates only while `runtime` is false). The
  check computes those ranges by load role as the loader does and
  requires each to meet no part of the image's applicable
  `Open.footprint` (the checked pieces, the text hull, the symbol
  objects' extents) and none of the loader's metadata
  (`Elf.File.loaderMeta`). The donation has happened before the modelled
  start, so the initial state holds the donated regions as already live
  allocator storage, and the allocator state that `__malloc_donate`
  built (T-S3), rather than receiving them later through a call in.
* **I9. No TLS and no stage-1 obligations.** The reader admits a
  passive foreign `PT_TLS` and excludes only checked TLS pieces and the
  dynamic TLS relocations it does not support (TRUST.md, *Foreign
  thread-local storage*). That this `libc.so` has no `PT_TLS`, no
  thread-local symbol and no TLS relocation is a new profile check.
  Under (A) the stage-1 code is foreign and has no further check; under
  (B) the phase-by-phase check of 4.2 is added here.
* **I10. RELRO and binding.** The existing checks: the reader accepts
  any of `DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW`, and
  `sharedLoadProblems` checks the actual jump slots and the loader's
  metadata ranges against the single `PT_GNU_RELRO` range. New for the
  profile: the whole `.got`, `.got.plt` and `.dynamic` inside that
  range, with the rounding musl uses (the range's start and end both
  rounded down to the page, `dynlink.c:734–735`, `:1447–1448`). A
  checked read-only object whose initialiser holds an address, such as
  `stdout`, a `FILE *const` initialised to `&__stdout_FILE`, lands in
  `.data.rel.ro`, inside RELRO, where the current check refuses a
  checked object. The rule admits a checked object there only if it is
  const-defined (C17 6.7.3p6 makes a write that modifies it undefined,
  so the model can rule writes out) and its words are the relocated
  values its initialiser gives.

### 5.2 A program linked against `libc.so`

* **I11. The interpreter.** `PT_INTERP` is the profile's installed
  loader path, which the profile passes to the linker (section 3),
  instead of the glibc lane's path (`Elf.Loader.glibc.interp`). The run harness launches
  the executable by its interpreter, not with the loader as a command,
  and verifies before each run that the file at the `PT_INTERP` path is
  the checked `libc.so` (by content hash). A run that uses the loader as
  a command instead records the mode, its loader arguments, and the
  hash of the file it invoked.
* **I12. Startup bindings.** MUSL-6's startup binding checks, with
  `__libc_start_main` now an import: `e_entry` is `Scrt1.o`'s `_start`
  contribution (`Scrt1.o` is `crt/crt1.c` built with `-fPIC`, with
  `crt1.o`'s gcc disposition under Q7), `_start`'s call reaches that
  object's `_start_c`, and `_start_c`'s call of `__libc_start_main`
  goes through a `JUMP_SLOT` that names `__libc_start_main`. Which
  definition that slot gets is established in the run's startup scope:
  the executable's `DT_NEEDED` closure in musl's lookup order, with
  `libc.so`'s checked export as the provider and no earlier definition
  in the admitted dependencies. The stock `Scrt1.o` tail-jumps to
  `__libc_start_main`, which leaves the kernel's return address; as
  MUSL.md 3.7 does for `crt1.o`, the profile builds `_start_c` with
  `-fno-optimize-sibling-calls`, and the check is that the linked return
  site of that call is one `Open.ForeignRet` admits in `libc.so`'s image
  (a return address in the executable, outside `libc.so`'s pieces).
  `main` has two cases. A checked `main`: `_start_c`'s reference to
  `main` resolves to the executable's checked `main`. An approved
  foreign `main` (a gcc-built executable of section 6): the reference
  resolves to that object's recorded `main`. In both, `_start_c` passes
  that `main` to `__libc_start_main`.
* **I13. Exported functions of an executable.** Under `-rdynamic` the
  executable exports its functions, and a DSO or a `dlsym` can bind to
  them. The stock `dlopen.exe` also exports CRT functions (`_start_c`,
  `_init`, `_fini`), data (`t_status`) and linker symbols. Each export
  is accounted for: a checked function is checked as a shared object's
  export is (an entry of ours, at its checked address, found by musl's
  lookup), an approved foreign export is authenticated against its
  recorded object, a data export follows I4's rule, a linker symbol is
  recorded, and any other export is refused.
* **I14. Copy relocations.** An `R_X86_64_COPY` in the executable for a
  `libc.so` object (`stdout`, `environ`) or a DSO's (`t`). Lane D
  recognising the relocation does not establish a model of a checked
  provider; the check also verifies the provider (musl skips the
  executable and copies from the first other definition), that the
  executable symbol's size, which musl copies, is the provider's
  object's extent, that the source bytes are the provider's relocated
  initialiser, and that every import of the object, in the executable,
  `libc.so` and the DSO, binds to the copy. The GOT slice's statement
  then says that the provider's object lives at the copy (I4), for a
  writable object (`t`, which the startup DSO's constructor then writes
  through its `GLOB_DAT`) and a read-only one (`stdout`). Aliases are
  resolved per spelling: `__environ`, `environ`, `_environ` and
  `___environ` share one address in the stock image, but only the first
  two are listed, and musl binds by name; the check determines which
  spellings bind to the copy and verifies they denote one object (C17
  6.2.2p2, 6.5.9p6) before the model treats them as one location.

### 5.3 A program that loads a shared object at run time

The executable's image needs nothing beyond 5.2: `dlopen` is an
external call, and what it does is the loader's (T-L1). A DSO that
`lean-cc` builds is checked by its own shared link as a `.lib` library.
It has two possible uses, each with its own start:

* *A run-time load.* The start is the end of the loader's relocation
  and RELRO `mprotect` of it in `dlopen`. After that, before the
  constructors, `dlopen` still runs `install_new_tls` and publishes the
  module, then releases its lock and runs the constructors
  (`do_init_fini`). The admitted case is sequential: the constructors
  run as call-ins nested in the pending `dlopen`, after TLS publication,
  and no other thread looks the module up before `dlopen` returns. A
  test where another thread can (an `RTLD_GLOBAL` load while threads
  run) is outside the evidence until milestone 10's concurrency covers
  it.
* *A startup dependency* (`tls_align_dso.so` under `tls_align.exe`).
  The start is the loader's transfer to the program, as for `libc.so`
  (T-S3); its constructors run later through `__libc_start_init`, as
  call-ins after the startup TLS installation, and their writes (to the
  executable's copy of `t`, I14) are trace events.

Beyond today's shared check it needs:

* **I15. Exported objects** (`i`, `t`): the GOT slice (I4). A consumer
  that reaches an object only through `dlsym` (`dlopen.c`'s `i`) has no
  used external declaration that gives it the object, so `dlsym`'s
  contract (4.3) must announce the shared object to the caller: the
  result is a pointer to that live object, the same pointer for repeated
  lookups and after the `RTLD_GLOBAL` promotion (`i2 == i`). Otherwise a
  valid load through it fails for missing provenance (C17 6.5.3.2p4).
* **I16. A constructor in our units** (`tls_align_dso.c`'s `init`,
  declared `__attribute__((constructor))`). The frontend refuses GNU
  `constructor` today (a refusal test exists); the prerequisite is
  either its admission or a recorded patch that places the function's
  address in `.init_array` explicitly. The check: a `DT_INIT_ARRAY` slot
  with an `R_X86_64_RELATIVE` relocation to the entry of one of our
  functions of type `void (void)`, eligible for a foreign call-in, run
  by the loader as a call in, where the first slice requires CRT
  targets (I6).
* **I17. TLS in a shared object**: a `PT_TLS` with our thread-local
  symbols, `R_X86_64_DTPMOD64` and `R_X86_64_DTPOFF64` relocations
  (`Elf.File.dynRelocErrors` accepts none), thread-local dynamic
  symbols (`Elf.File.dynamicErrors` refuses them), and the
  general-dynamic call sequence, with the anchor rule
  (`ImageCheck.place`'s `.anchorTls`) extended to our thread-local
  pieces. Beyond the anchor: each `DTPMOD64`/`DTPOFF64` pair names this
  module and the symbol's offset in its block (an offset of 0 is valid,
  as for `tls` in `tls_init_dso.so`); the template's file extent
  (`.tdata`) and memory extent (`.tbss`, zero-filled), and its alignment,
  match the checked pieces (C17 6.2.4p4, 6.7.9p10). A relocated pointer
  in the template (`tls_init_dso.c`'s `tls = buf`, a static
  initialiser under C17 6.6p7–p9 and 6.7.9p4) is carried as a pointer
  to the live object `buf` through each thread's copy of the template
  and across the external-call boundary when `gettls` returns it
  (decision 72), not as relocated bytes. This is TLS-GD (section 7).

musl never unloads a library (section 2), so the `.lib` statement's
"one loaded instance" ends only at process exit.

### 5.4 The trusted changes

Specification (`VerifiedCCSpec`):

* **T-S1. Interposition across images** (`VerifiedCCSpec/C/LinkImages.lean`).
  `LinkEnv.overrides` lets the environment's definition prevail over a
  weak one only. Under `--dynamic-list` the program's `calloc`, `free` or
  `aligned_alloc` prevails over `libc.so`'s strong one (the stock
  `malloc` is itself weak, `weak_alias(default_malloc, malloc)`), and
  `libc.so`'s own calls reach it. The change (ledger 195, SQ3 (a), with
  the restriction ruled for the joint theorem): the units of all images
  are resolved together in lookup order, after each definition that an
  earlier image's definition of the same name beats is demoted to weak
  (`Linked.demoteLosers`). The admission (`Linked.ImagesOK`) requires
  that the units come in lookup order (each image's in its static link's
  input order, for weak ties); that such a name be exported by every
  image defining it, with default visibility and no common entry; that a
  losing image have at most one strong definition of it; that a
  reference to a name some unit defines, but no unit of its own image,
  come from a default-visibility declaration and go to exporting images;
  that no losing alias target exist; that a name the environment
  overrides be defined by the units of at most one image; and that a
  unit's definition of a name a foreign object of an image defines be in
  that image. The resolution's own admission (`ResolveOK`) and `WF`
  still apply. The binding is the one after the loader's final
  relocations; the bootstrap state is T-S3's. Only relocations bind to
  the winner. The joint theorem is to add, as premises: that the real
  images' check establish the machine fact that a losing image binds none
  of its references to the name inside itself; and that the run make no
  lookup that is not a relocation (`dlsym` other than with
  `RTLD_DEFAULT`, the `dlopen` family). A program outside this is
  refused.
  The motivating test, `regression/flockfile-list`, defines `malloc`,
  `calloc`, `realloc`, `free` and `aligned_alloc` so that `tmpfile`'s
  `FILE` is allocated by its bump allocator and freed through its
  `free`, then checks the freed memory for clobbering. Those definitions
  use names C17 reserves (7.1.3p1–p2), and the bump allocator does not
  meet 7.22.3p1's general contract, so the test is a musl interposition
  experiment with an explicit extension disposition in its record, not
  ordinary application evidence.
* **T-S2. Callbacks** (`VerifiedCCSpec/C/Step.lean`, the source
  semantics' call rule). Milestone 14's callback registration (#236),
  outside milestone 12's exit. What depends on it: `libc.so`'s
  statement past each callback, and the executable's past its call of a
  `dlsym` result (4.3). Distinct from it, and also needed for `main`:
  the hosted startup adapter (4.3), and the GOT slice's
  function-identity rule for `dlsym(g, "main") == (void *)main`. The
  dynamic run of section 6 does not wait for any of them; its records
  say which evidence they would add.
* **T-S3. The library's start under musl's loader**
  (`VerifiedCCSpec/Correctness.lean`, *Executables and shared objects*,
  and the `.lib` premises in TRUST.md, *Shared objects*). (i) The
  modelled start of `libc.so`, and of a startup DSO, is the loader's
  transfer to the program, and the premise that nothing calls our units
  before the start becomes: the loader's earlier calls into our units
  (stages 2b and 3) leave the state the initial state describes. (ii)
  That initial state is a loaded state, not a byte snapshot of named
  globals: the loader's writes by stage (section 2: stage 2b's
  `__hwcap`, `libc.auxv` and TLS fields, stage 3's `__environ`,
  `libc.page_size`, `libc.secure`, `__default_stacksize`, the
  replacement flags, `errno`), the allocator metadata that checked
  `__malloc_donate` built over the donated gaps (I8) and the initial
  heap they own, the live TLS block, DTV and thread pointer that
  `__copy_tls` and `__init_tp` established, and the startup storage
  that `__environ` and `libc.auxv` point into, as live blocks with their
  provenance, under `ImageStart`. It is one of K19's three routes in its
  library form; the inventory is checked against `dynlink.c` (MUSL-SH-2).
  (iii) After the start, the chronology: the startup DSOs' and the
  executable's constructors, run by `__libc_start_init`, are call-ins
  (matched events), each with the nested call-ins it can make; the
  executable's first eligible call-in (4.3) follows; the finalizers run
  later through `__libc_exit_fini`, a separate loader entry, as call-ins
  inside the pending `exit`. A direct initialiser or finaliser tag at
  our function is a call in (I6, I16). (iv) The donated gaps are outside
  the footprint (I8).
* **T-S4. Dynamic TLS** (the source and target semantics of milestone
  10's TLS). The general-dynamic model: `__tls_get_addr` with musl's
  contract (for the calling thread, `DTV[module] + offset`, the address
  of the object at that offset in the module's block; never allocating),
  available for a startup module from the initial thread's DTV, which
  the loader initialises before the transfer, and for a run-time module
  from `install_new_tls`'s publication, before the load's constructors,
  which can call it before `dlopen` returns. Per thread: a successful
  load creates the module's instance for every existing thread, a later
  thread starts with its own copy, and each instance lives until its
  thread ends (C17 6.2.4p4); a failed load rolls the module state back
  and creates none. The TLS map is extended at `dlopen`, synchronised
  by the loader's lock, and the target's `DTPMOD64` and `DTPOFF64`
  slots are modelled. An invalid slot passed by a foreign caller is the
  environment's fault, an invalid address produced by our code is
  ours. This extends decision D11, which leaves dynamic TLS, and so
  run-time loads, out of milestone 10's first version.
* **T-S5. The joint link's layout and the loader's objects**
  (`VerifiedCCSpec/Correctness.lean`, *Theorem 2D*;
  `VerifiedCCSpec/Target/X64/DynLink.lean`). (i) Each image is a loaded
  object of its own: `DynLinkedFrom` marks the executable's pieces as of
  object `0` and `libc.so`'s as of object `1` (`Link.inImage`). The
  checks then run in stages. `Link.link` (`Linked.wfErrors`) checks, in
  address order, that no two consecutive pieces overlap, over all
  objects, and section rank only between consecutive pieces of one
  object. The loader assumption, not the link, asks each object's pieces
  to form one run (`Link.LinkLoaded.images`, `Linked.imageErrors`), after
  which rank holds throughout each object's run. The machine has one code
  range per object (`Image.code`, #1291). (ii) Theorem 2's placement
  premise (`Main.Placed`, `Main.Apart`, one global section order) stays
  as it is: Theorem 2D does not use it. Its placement is `BasesFit` (one
  aligned base per section, supplied independently), the link's checks
  and the loader assumption's run check. Combined, they still differ from
  `Placed`: non-overlap is global, section order holds only within each
  object, and each object's pieces form one run, which `Placed` does not
  ask. (iii) `Link.link` and `linkWith` refuse a writable object that
  overlaps any loaded object's `.rodata` range
  (`Linked.readOnlyObjects`, #1381), not one hull over both images, which
  would refuse a writable object of the lower image that lies between the
  two images' `.rodata` ranges, as the executable's `counter` and `buf`
  do in `LinkTests.two_object_writable_links`. `ImageCheck`'s `segmentProblems`, `roSegmentProblems`
  and `codeUnmapped` still read one hull; for the joint image each is an
  obligation of the joint image check, to be made per object there. (iv)
  The loader's hidden data objects (`Link.loaderDataObjs`, the inventory's
  `loader_data_objects_hidden`) are listed by the joint source and target
  (`Main.dynSrc`, `Main.dynImage`), those that `libc.so`'s units define
  and it does not export (`Main.dynLoaderObjs`). The private-object rule:
  a listed object is private at startup unless a block the environment
  reaches there holds a pointer to it or the environment owns it
  (`C.ExportReach`, #1304), and a checked unit's pointer to it, passed
  out later, shares it. The environment's loader write
  (`C.EnvOp.loaderWrite`) is judged by the source: before the handoff,
  an integer byte within the object, where it is writable; the target's
  `Open.Ops.loaderWrite` checks only that the label is listed and the
  byte mapped. Ordinary shared writes are separate: once a listed object
  is shared, an ordinary environment write (`C.EnvOp.write`) may modify
  a byte of it while the environment has control, where it is writable,
  as of any live, shared object with an address. Sharing does not make a
  byte writable: a checked unit can share the address of the listed
  `const` `__libc_version`, and no ordinary write modifies it.
  `__environ` is exported and not listed. When the list is empty (a
  `libc.so` whose units define no listed object, or export each one they
  define; `DynLocalTests.local_crt_names` checks `dynLoaderObjs lib =
  []`), the startup memory has `Mem.loaderOn` false, the trace has no
  `.handoff`, and a handoff is the environment's violation
  (`Mem.EnvBadOps.handoffBad`; the target's `Open.Ops.handoff` asks for a
  nonempty list), as in any link with no list. The loader's contract
  (docs/TRUST.md) says the real loader hands off once, before its
  transfer to the executable's entry; the trace carries that only as a
  `.handoff` marker in the operation list of an environment response at
  a boundary (a return to checked code or a call in), since the foreign
  transfer itself is no event. So the marker is represented only for a
  nonempty list, in a response at a boundary after the real handoff, and
  a run that reaches no boundary after the handoff has no marker in its
  trace. The statement asks that no
  foreign component other than the loader's (`ldso`) names one of them
  directly (`OnlyLoaderNames`, reading each foreign component's
  mentions, definitions and input symbols, `Component.extSyms`, B(iv)b);
  it does not restrict pointers. The inventory scans, fail-closed, its
  selected libc, CRT and archive inputs of the `lean-cc`-built `libc.so`
  (MUSL-SH-6) against the candidate spellings; the scan is pending until
  that build exists. The scan and `OnlyLoaderNames` are not
  interchangeable: the scan reads a larger candidate set (`__environ`
  included) over its own selected inputs, and the premise reads the fixed
  list `Link.loaderDataObjs` over the foreign components of the joint
  inputs, less `ldso`. A hit of the scan need not falsify the premise,
  and an empty scan with complete inputs is sufficient evidence for the
  premise only on components that are the authenticated per-object
  components of both images (the `libc.so` check's acceptance item
  below). It does not establish `OnlyLoaderNames` over an
  arbitrary executable's selected foreign inputs, which the application
  checks (the application's acceptance item below). (v) The load interface (`Main.dynIface`) is the units'
  after resolution across the images with no inline copy called, fixed
  by that construction, so a checked alias is ours and a foreign
  override is foreign. That it equals the chosen resolution's interface,
  which the run reads, follows from the premise `DynNoInlineOnly`
  (`DynIfaceAgree.dynIface_agree`), a completeness limit. (vi) A common request is refused in the joint link
  (`Link.imageOwnOK`), a completeness limit. (vii) RELRO. With
  per-object foreign components, a `PT_GNU_RELRO` range that spans
  several input objects is not represented in the joint link:
  `Link.link`'s candidates (`Linked.relroCandidates`) drop a range that
  meets another component's piece. Theorem 2D does not need the
  modelled RELRO. A checked store reaches only a writable object (a
  modification of an object defined `const` is undefined, C17 6.7.3p6),
  and the `libc.so` and executable image check's RELRO item below keeps
  every writable checked object out of each image's `PT_GNU_RELRO`,
  declarations included at their resolved provider's address. C17
  6.7.3p6 excludes modifying an object defined `const`; it does not
  exclude a store to a mutable object that ELF placed in RELRO. Foreign
  writes are the environment's.

Obligations the statement leaves to other steps (from its reviews):

* **The PIC step (MUSL-SH, `-fPIC` code generation), acceptance item:**
  a call or address of a name another image can interpose goes through
  that name's public label, which the image check ties to its `@PLT` or
  GOT reference, never through a unit-local alias. The `.pic` backend
  today calls a unit's own function through a local alias
  (`Backend/X64/Seq.lean`, `callLabel`), which the joint link's demotion
  leaves bound to the losing body. The step also specifies the checked
  representation, or projection, of a call between the two images. The
  fixtures place the executable near `0x401000` and `libc.so` near
  `0x7f0000000000` (`DynLoadedTests`), farther apart than a 32-bit
  displacement reaches, while emission writes `call f` (`rel32`) and the
  link model computes the full target address; `Link.link` refuses a
  retained modifier (`f@PLT`, `LinkError.modifier`). The real call goes
  through a PLT stub and a GOT slot, foreign bytes, which replayed
  instruction by instruction in `Open` would look like an external call,
  where the joint source has a call between checked units. The item
  states the relocation width and actual target of that transit and
  adds a real cross-image call fixture.
  Every checked reference to an interposable name goes through its
  public label in every mode `lean-cc` offers for Theorem 2D; otherwise
  2D's statement gains an `Opts` premise selecting the interposable
  mode. Its acceptance test: the interposition fixture with the library
  compiled `.pic` (executable `f` returning 1, library `f` returning 2,
  library `g` calling `f`), checking that a call in to `g` returns 1,
  the executable's `f`. With today's backend it returns 2 through the
  unit-local alias (`Backend/X64/Seq.lean`, `callLabel`), so Theorem 2D
  cannot be proved for today's `.pic` mode until this step lands.
* **The static-target-alias PR, acceptance item:** a `DT_INIT` or
  `DT_FINI` entry (or an `.init_array` entry) that reaches a checked
  function through an alias to a `static` target is a startup root of the
  source, shared at startup, and the image check confirms that the tag
  reaches the same resolved function; otherwise the loader's call in is
  the environment's violation. Exported init/fini names of both images
  are refused by foreignOne or modelled as interposed; this PR gives a
  tag target an image-local identity where the real image binds it
  locally.
* **The `libc.so` check (MUSL-SH-5), acceptance item:** each foreign
  component of either image is built from one input object, the way the
  commons check builds its evidence components, so that its `extSyms`
  are that object's external names, which the check authenticates.
  `OnlyLoaderNames` and `dynEnv.bounds` read `extSyms` only of such
  components. The image check's merged foreign component has lossy
  `extSyms`: it misses a reference between two foreign objects, a hidden
  name the link made local, and everything in an image linked without
  `--emit-relocs`. Nothing in Theorem 2D reads it. The check's run must
  cover the actual gcc-built `libc.so` and nauty objects. Bytes the
  linker creates come from no input object: the pinned `libc.so` has
  `.plt`, `.got` and `.got.plt`. The check represents them as a residual
  opaque component, as the commons check adds one beside its per-input
  evidence components (`ImageCommons.lean`), authenticates it against
  the image, and keeps it out of the input references that
  `OnlyLoaderNames` and `dynEnv.bounds` read.
* **The `libc.so` and executable image check (MUSL-SH-5), acceptance
  item, RELRO:** the check refuses any writable extent of a checked
  unit, in either image, that overlaps that image's `PT_GNU_RELRO`
  range, as rounded by musl, and the PR adds a negative test: a checked
  writable object placed inside an image's RELRO range is refused. The
  check reads each writable extent at its resolved provider's address
  and compares it with the provider image's rounded RELRO, a foreign
  provider included: a checked executable can store through
  `extern int x` to an object in `libc.so`'s foreign data, and
  `Component.writable` includes declarations. It adds a negative test
  for that case beside the owning-image one. This
  is code in the check, not a trusted fact. Theorem 2D does not model a
  RELRO range that spans several input objects (T-S5 (vii)), so this
  check is what keeps the loader's `mprotect` of RELRO away from every
  byte a checked store may reach.
* **The application of Theorem 2D (MUSL-SH-5, MUSL-SH-6), acceptance
  item (the loader identity obligation):** `ldso` is the caller's
  choice in the statement, so the application must fix it: it uses the
  authenticated loader occurrences
  among `libc.so`'s foreign components as `ldso`, never all of
  `lib.foreign`, which would make `OnlyLoaderNames` vacuous for the
  library. `OnlyLoaderNames` is checked over the authenticated foreign
  components of both images, the executable's selected foreign inputs
  included, not only the libc and CRT inputs the inventory enumerates.
  The premise `∀ c ∈ ldso, c ∈ lib.foreign` cannot establish either
  fact. The application also states its route for the call of `main`,
  which Theorem 2D does not make a valid C call (`Correctness.lean`,
  *Hosted startup*). musl's `libc_start_main_stage2` calls `main`
  through `int (*)(int, char **, char **)`. If that caller is checked, a
  `main` in either hosted form of C17 5.1.2.2.1p1 is called through an
  incompatible type (6.7.6.3p15), which is undefined (6.5.2.2p9); if it
  is foreign, the call of `main` is an ABI call in from the environment.
  Either route carries the hosted startup adapter of section 4.3, with a
  test for each supported `main` form.
* **Contract names under the joint spelling (Theorem 2D):** the
  environment's contracts (`C.EnvSpec.contract`) are keyed by the name
  an external call names. The joint link qualifies only names an image
  defines and does not export (`s$i`), and resolution binds those inside
  the image, so no call to a qualified name reaches the environment and
  a contract table keyed by the names as written needs no translation.
  The exception is a name the statement asks the environment about
  directly: `dlopen` and `dlsym`, which `libc.so` defines, are read
  under both spellings (`dynSpellings`). No test or statement path of
  Theorem 2D looks a qualified name up by its original spelling. An
  application that adds a premise on another contract by name reads it
  through `dynSpellings` the same way.
* **The startup bridge (the loader's contract and the image checks),
  acceptance item:** the relation from process entry to the open trace
  compares each boundary before the handoff with the evolving modelled
  state, not one initial snapshot. musl's stage 2b (`__dls2b`) stores
  `libc.tls_size` and then calls `__copy_tls` on the loader's
  `builtin_tls`, which reads it, so a fully relocated initial `.bss`
  and the state at that call differ. The item specifies how the adapter
  chooses the stack boundary and represents or announces the kernel's
  `argv`, `envp` and auxiliary vector (C17 5.1.2.2.1p2 for the hosted
  argument strings): the startup memory has no block for them
  (`ImageMem`), and an announcement inside the executable's modelled
  stack interval breaks the footprint premise. It adds a first-call
  fixture that reaches checked code with neither an environment
  violation nor source undefined behaviour.

Trusted tooling:

* **T-I1** to **T-I10**: the checks I1 to I10 of 5.1 in
  `ImageCheck.lean` and `Elf.lean`, and the profile's shared link mode's
  adapters in `Driver/CheckImage.lean`.
* **T-I11** to **T-I17**: the checks of 5.2 and 5.3.
* The driver modes of MUSL-SH-6 and MUSL-SH-7 and the compile-side
  configuration they set (the dynamic list they pass, the inputs they
  authenticate, the checker path they choose): a mode that fed the wrong
  list or relocations would give a false image verdict with every check
  correct, so they are trusted adapters, marked in the PRs that add them.

Trusted facts (`docs/TRUST.md`):

* **T-L1. musl's dynamic loader.** A section beside *The dynamic loader*
  for musl 1.2.5's. Each fact is stated for the admitted images and
  runs:
  * *Identity.* The loader and every object it loads are the files the
    profile admits: the run harness pins the working directory,
    `LD_PRELOAD` (unset) and `LD_LIBRARY_PATH` (set only to the
    profile's directories), and records the actual transitive providers
    of each run (relative paths, `$ORIGIN` and the system path can
    otherwise select another file), and the loader's arguments when it is
    run as a command (I11).
  * *Mapping.* It maps the program's dependencies outside the
    executable's pages.
  * *Success and binding.* A startup load and an admitted `dlopen`
    relocate every object before the program's entry or before
    `dlopen` returns. The profile requires `DF_BIND_NOW` on every
    admitted object (section 3), so no relocation is deferred; a
    `dlopen` that fails returns null (by its normal path or after its
    rollback) and leaves no admitted object loaded. The stock test DSOs
    have no NOW marker, so they are linked with it or recorded as
    outside this fact.
  * *Lookup.* A `JUMP_SLOT` or `GLOB_DAT` binds to the first definition
    in the lookup order, weak definitions included; a local symbol binds
    without a global search; a `JUMP_SLOT` needs a definition; a copy
    relocation's references bind to the copy; `dlsym` searches the
    scope its handle gives. With `RTLD_DEFAULT` that is the same global
    search order as the eligible startup relocations of the admitted
    profile (`do_dlsym` calls `find_sym2(head, s, 0, 0)`), without
    relocation's local-symbol binding, its `JUMP_SLOT` definition
    requirement or its large-file spelling fallback; Theorem 2D promises
    no `dlsym` result. The admitted images have no unresolved weak
    reference (which musl binds to zero, not a callable target), no
    canonical undefined entries used as definitions, and do not use the
    large-file spelling fallback; the image check refuses those shapes.
  * *Writes.* It writes no byte of a checked image but those it lists:
    relocation and initialisation (the relocated fields, copy targets,
    TLS templates' copies), its own metadata (`DT_DEBUG`, the PIE path's
    dynamic tags), its writes to libc's globals in `libc.so` (T-S3), and
    the donated gaps once donated. Its own objects (`gencnt`, the module
    list, the debug record) and libc's TLS bookkeeping are opaque loader
    state; a change to them inside a pending call is that call's
    environment step, and a change by compiled code it calls is that
    code's checked step.
  * *Protection.* It applies each RELRO range after relocating.
  * *Construction.* It runs constructors after relocation and RELRO,
    dependencies first, each object once (a cycle is broken, an object
    already constructed is skipped), `DT_INIT` before `DT_INIT_ARRAY`;
    at exit it runs the finalizers of the objects that finished
    construction, in the reverse order, `DT_FINI_ARRAY` before
    `DT_FINI` (I6's order).
  * *Unloading.* It never unloads.

  Under (A) these are facts about gcc's compilation of musl's loader;
  under (B), about `lean-cc`'s.

## 6. Question 4: the test plan

**Two runs.** MUSL-7's static run stays as MUSL.md designs it: every
test linked against `libc.a`. The shared build adds a dynamic run of the
stock suite's dynamic targets: every `.exe` target linked against
`libc.so` as libc-test intends, which is every `functional`,
`regression` and `math` test and `api/main.exe`, the five tests of
section 1 among them, with the `*-static.exe` targets left to the static
run. `musl/pleval.exe`'s dynamic variant is skipped as libc-test skips
it (its `.mk` writes an empty report with `touch`, since `__pleval` is
not public); its static case stays. The dynamic run keeps every
exclusion and adaptation the static profile records (the `long double`
variants among the 199 `math` targets are dispositioned as MUSL.md's Q3
rules, and so on), and the record states the inventory total, the
retained run total and the recorded dispositions separately. MUSL-7's
checks carry over: a test passes only if its compile, its link and its
executable succeeded, the child ran and exited 0, and its report is
present and empty, since libc-test's recipes can succeed after a failed
compile, a failed executable or a missing child. A narrower dynamic run
of the five alone would leave out the dynamic variants of the `math`
tests and of the other 139 `functional` and `regression` tests, which
are libc-test's own tests and the only ones that exercise `libc.so`
under real programs. **Recommended: every retained dynamic target.**

**The record.** Each dynamic test's record carries MUSL.md 3.7's three
fields for its executable, and two more:

4. *`libc.so`*: its image verdict (the same for every test of the
   run), the foreign objects selected into it (an image inventory from
   the link map, independent of any run), and the verdict that applies
   to each part: the executable's (fields 1 to 3), the library's for
   each covered invocation (4.3), and the composed run's, which is
   "structural" until the composition (SQ2) exists. Under (A) the loader
   is always among the foreign objects, as every glibc-linked program's
   startup runs through glibc's `ld.so`.
5. for a test with a DSO, the DSO's loaded identity (the file and its
   hash, from the run's recorded providers, T-L1) and, for a
   `lean-cc`-built DSO, its image verdict; a gcc-built DSO has no
   `lean-cc` unit to replay, and the TLS ones exceed the reader's
   relocation set, so it gets a structural and provenance result
   instead.

A dynamic pass is evidence for the executable's units under the
conditions MUSL.md gives for fields 1 to 3, the loader facts (T-L1) and
the external-call contracts, and, separately, for each covered
invocation of `libc.so`'s units (4.3). It is not evidence for the whole
program until the composition (SQ2) exists, and it covers nothing past
an uncovered callback until T-S2 and the startup adapter exist. The
static run remains the evidence for musl's code as a whole program.

**The five tests.**

| Test | Executable | DSO | Evidence |
|---|---|---|---|
| `functional/tls_align` (dynamic) | `lean-cc` (application role) | gcc until TLS-GD, the constructor admission and the object-export rules (I15–I17), then `lean-cc` | foreign-backed (loader; DSO until it is `lean-cc`'s) |
| `functional/tls_align` (`-static`) | MUSL.md's static run (gcc for the DSO object, Q7) | — | MUSL.md |
| `functional/dlopen` | gcc, recorded: `slice.conv` refuses both `(void (*)(void))dlsym(...)` and `(void *)main`. C17 defines a conversion between an object pointer and a function pointer only for a null pointer (6.3.2.3p4); J.5.7 lists the others as a common extension, and POSIX requires the first for `dlsym`. An extension in `lean-cc` with a contract the profile states is a later item | `lean-cc` after the GOT slice, the DSO mode and I15 | foreign-backed (loader, executable) |
| `functional/tls_align_dlopen` | `lean-cc` | as `tls_align` | foreign-backed |
| `functional/tls_init_dlopen` | gcc, recorded: assigning `dlsym`'s `void *` to a function pointer is a constraint violation (C17 6.5.16.1p1), which the intake rejects, before any question about the later call | gcc until TLS-GD | foreign-backed (loader, executable, DSO) |
| `regression/tls_get_new-dtv` | gcc until milestone 10 and musl's own thread runtime (MUSL.md's K17); it also assigns `dlsym`'s result to a function pointer without a cast, as `tls_init_dlopen` does | gcc: it also holds a `long double` object, which a recorded patch could drop with `h`, but the threads keep the test outside the evidence anyway | outside the evidence (threads) |

The two alignment tests check `t[i].addr & (t[i].align - 1)` for each
named entry, which a TLS address of zero passes. MUSL-7 adds a nonzero
check to the static variant; the dynamic and run-time variants get the
same correction, and the record distinguishes the nonzero-address
obligation from the alignment one.

**Which stay foreign-backed.** Under (A) every dynamic test, through the
loader; the gcc-built executables above; and the TLS DSOs' tests until
TLS-GD. As for the loader: under (A) the suite runs gcc's loader, a
reference only; under (B) it exercises `lean-cc`'s compiled loader,
robustness evidence with no guarantee; only (C) would cover the
loader's behaviour in the theorem.

**New fixtures** (each beside the PR that adds its rule):

* `libc.so` checker-level negatives, one or more per check of 5.1, each
  with a verdict naming the intended check: `e_entry` moved (I1); a
  hidden definition referenced through the GOT (I2); a weak export that
  is not a modelled alias (I3); an object referenced through the wrong
  slot, and a listed object referenced directly (I4); an unlisted
  defined name with a `JUMP_SLOT`, and a listed one called directly
  (I5); `DT_INIT` at an address inside one of our functions that is not
  its entry (I6); a foreign object that defines one of our names
  without approval, with an approved loader override as its control,
  and an unrecorded selected `libgcc.a` member (I7); a donated gap that
  meets a piece (a linker script that puts a section there, refused by
  the mode's option list, so the negative is checker-level) (I8); a
  passive `PT_TLS` and a thread-local dynamic symbol (I9); an image
  without the NOW flags, and a jump slot outside RELRO (I10).
* An interposition pair: a program defining a matching `malloc` and
  `free` pair (or a wrapper that delegates to the library's) that
  records each allocation it serves, whose `fopen` must be observed to
  allocate through it and `fclose` to free through it, and its control
  without the definitions, which must observe neither. Its record gives
  the reserved names their extension disposition (T-S1).
* The startup chain: a minimal dynamically linked `int main(void) {
  return 0; }`, its `Scrt1.o`-to-`libc.so` bindings asserted (I12), and
  checker-level negatives each refused by its own premise: `_start_c`'s
  reference to `main` changed to another function of the executable; a
  dependency that defines `__libc_start_main` before `libc.so`; a
  `_start_c` with the sibling call, whose return site `ForeignRet`
  rejects; and a startup state missing one of T-S3's listed writes
  (K19).
* A `dlopen` of a `lean-cc` DSO with a constructor that calls one of its
  exports to change a value the host reads after `dlopen` (the existing
  PR 6b fixture's shape, with musl's loader), through I16's checked
  entry, and its control with the call removed, which must read the
  unchanged value.
* A copy relocation in a non-PIE executable: the check asserts that
  `libc.so`'s `stdout` slot binds to the executable's copy, and a
  writable-object control, `tls_align`'s `t`, whose constructor update is
  visible through the executable's copy. (An output comparison alone
  passes even when libc reads the original, since both hold the same
  `FILE *`; writing to the const-defined `stdout` is no control, C17
  6.7.3p6.)

## 7. Question 5: the implementation plan

The shared build comes after MUSL-7: it reuses every static-profile
rule. Sizes are rough review sizes (S: under a day, M: about a day, L:
several PRs).

1. **MUSL-SH-1: this design.** Docs only.
2. **MUSL-SH-2 (S): the inventory.** A script that rebuilds the
   measurements of section 2 from the pinned sources (the link's
   objects and options, the relocation and symbol counts, the exported
   objects and the listed names, the loader's boundary lists, the
   stage-wise writes of T-S3 (ii)), and the data to reproduce the five
   reference runs (per-test compile and link arguments, the DSO
   outputs, the launch mode, the working directory, the search paths
   and the link-map command), with a stock control, so that the checks
   of 5.1 and I11 to I14 can cite it. Depends on MUSL-3's manifest.
   Its first part, `scripts/musl_shared_inventory.py`, reports the
   link's objects (the link map's inputs with `--map`, else every `.lo`
   under `obj/`, `objects_from` saying which), the `libgcc.a` members,
   the image, the dynamic list against the exports and the loader's
   outgoing references, and makes the pre-handoff binding check of the
   PIE ruling (2026-12-22). That ruling's profile has no copy
   relocations: its executable link check, still to be written, is to
   refuse an `R_X86_64_COPY`, in a PIE too, since GCC and GNU ld can emit
   one there (docs/design/CODE-MODELS.md); the current executable check
   (VerifiedCC/Target/Elf.lean) admits one. The check walks a conservative
   relocation closure from the loader's objects over the link's `.lo`
   inputs (a relocation through a local or section symbol followed to its
   own section, any other followed to every `.lo` definition of the name
   it names, the runtime paths' included; 293 code symbols in the stock
   build). The selected `libgcc.a` members are listed, not walked. It
   fails on any relocation in the closure through a non-local symbol of a
   listed name that the link's objects do not define only as objects:
   such a relocation is a candidate slot. When the image makes it a
   preemptible slot of a function, its binding changes between the
   loader's symbolic relocation of `libc.so` in stage 2 and its final
   symbolic relocation in stage 3 (stage 1 does the relative ones) if the
   stage-3 winner under T-L1's lookup is an earlier image's definition. The stock build has no candidate of that
   kind. It has data candidates of the listed `__environ` (the loader's
   own store in `__dls3`, and `getenv`'s read), whose binding can change
   only when an image other than `libc.so` has an eligible definition of
   `__environ` under T-L1 (which excludes a canonical undefined symbol
   with a nonzero value). The script
   emits such names (`data_symbols`). By the coordinator's ruling of
   2026-12-22, the future joint link's admission consumes them: it will
   refuse a program in which an image other than `libc.so` defines one,
   so a program that defines its own `__environ` is refused, a
   completeness limit. It also emits `pre_handoff.loader_data_objects`,
   a conservative list of candidates: each name that a relocation in a
   loader object's sections names through a non-local symbol, that no
   loader object defines (common requests included), and that the other
   objects define only as objects (`STT_OBJECT` or common). On the pinned
   build it is `__aligned_alloc_replaced`, `__default_stacksize`,
   `__environ`, `__hwcap`, `__libc`, `__libc_version`,
   `__malloc_replaced`, `__sysinfo`. With the image, the script splits
   them by whether `libc.so` exports them (a defined dynamic symbol, not
   hidden or internal, lies in the object's definition, aliases
   included): `pre_handoff.loader_data_objects_hidden` is
   `__aligned_alloc_replaced`, `__default_stacksize`, `__hwcap`,
   `__libc`, `__libc_version`, `__malloc_replaced`, `__sysinfo`, and
   `pre_handoff.loader_data_objects_exported` is `__environ`, exported as
   `__environ`, `___environ`, `_environ` and `environ`. Only the hidden
   ones are `C.Linked.loaderObjs`: `dlsym(RTLD_DEFAULT, "__environ")`
   returns `__environ`'s address, so it is the environment's to reach
   from startup and cannot be private (the B review's P1.8); the alias
   check of MUSL-SH-6's acceptance uses `exported_as`. Not every candidate is written in
   every run: `__environ` is in every run that reaches the store in
   `__dls3`, `__malloc_replaced`
   only when lookup finds a replacement `malloc`, and `__libc_version` is
   `const` and only read, so the environment's writes stay subject to the
   const rule (C17 6.7.3p6). Beside it the script emits
   `pre_handoff.loader_data_refs`: every input the link selects outside
   the loader (the objects of the loader-defined names' rule,
   `ldso/dynlink.lo` and `ldso/dlstart.lo`), that is the map's `.lo`
   objects and the archive members its records show selected (`libgcc.a`'s
   `_mulsc3.o`, `_muldc3.o` and `_mulxc3.o` on the pinned build, read with
   `ar p`), every startup object under `obj/crt/`, and GCC's `crtbeginS.o`
   and `crtendS.o` (the paths the build's `CC`, with its arguments, prints
   for `-print-file-name` in the build directory), whose symbol table names
   a listed candidate through a non-local symbol. A map input that is
   neither a `.lo` object nor an archive, or a member it cannot read, is
   an input error, and without `--map` the members are not enumerated
   (`loader_data_inputs_complete` is false). Two fields derive from it.
   `pre_handoff.loader_data_foreign_refs`, the evidence, fails closed:
   the entries whose object `lean-cc` is not shown to have compiled, that
   is every entry but an object with a unit record note whose AST record
   beside it `lean-cc --check-ast-record` accepts (the check compares
   the object's SHA-256 and size with the record's, compiles the record's
   unit again and compares its assembly with the digest the record names,
   and compares the note's tag, level and assembly hash with that
   compilation); an archive member or GCC startup object is never shown.
   `pre_handoff.loader_data_refs_planned_split`, the design's
   expectation and not evidence, is the entries whose planned source is
   not a `lean-cc` C unit: `assembly`, `unknown` (no source found),
   `crt`, `gcc-crt`, `archive`, and `gcc-c`, a C unit the design builds
   with gcc. The paths fixed in the script (`Q7_GCC_UNITS`) are Q7's
   (`fma`, `fmaf`, `ilogb`, `ilogbf`, `nearbyint`, `nearbyintf`, the
   `lrint` family, `crt/crt1.c`), section 3.5's nonlocal-transfer C units
   (`siglongjmp.c`, `sigsetjmp_tail.c`, `timer_create.c`), and the
   conditional ones whatever route is chosen (`semctl.c`, `mremap.c`, the
   `lround` family, the four formatted I/O engines, and O8.21's
   `strfmon.c`, `snprintf.c`, `fprintf.c` and `fscanf.c`); a route's other
   selections, such as (A3)'s outlined object, come from its record
   (`--planned-foreign FILE`). The planned split can be incomplete: a unit
   built with gcc that no list names counts as a `lean-cc` unit there.
   The script fails on a nonempty planned split, and with
   `--require-checked` also on a nonempty evidence field or incomplete
   inputs. On the pinned gcc build `loader_data_refs` has 47 objects, all
   `.lo` C units (`__libc` is named in 29, `__environ` in 10,
   `__default_stacksize` in 5, `__malloc_replaced` in 4, `__sysinfo` in 3,
   `__hwcap` and `__aligned_alloc_replaced` in 2 each, `__libc_version`
   in 1), the planned split is empty (none of the 31 fixed-path units in
   the link, none of its 30 assembly objects, none of the three `libgcc.a`
   members, none of `Scrt1.o`, `crt1.o`, `rcrt1.o`, `crti.o` and `crtn.o`,
   and neither of GCC 11's `crtbeginS.o` and `crtendS.o` names one), and
   all 47 are in the fail-closed evidence field, since gcc built every
   object (no object carries a unit record note). The joint theorem's
   premise that no foreign component but the loader names a listed object
   (#1304, OnlyLoaderNames) is therefore checked on the `lean-cc`-built
   `libc.so` (MUSL-SH-6) and is pending until it exists; the empty planned
   split on the reference build is the design's expectation for that
   check, not evidence for the premise. In the joint theorem's admitted runs (the startup
   scope only, no `dlopen`; run-time loading writes `__libc` after the
   handoff and is modelled separately, section 5.3) the environment may
   write the listed candidates before the handoff and not after (ruling of
   2026-12-22 on ledger 195's T a, (b)). musl's bootstrap interleaves
   those writes with its calls into checked code: the loader's `calloc`
   is the hidden `__libc_calloc` (`src/malloc/libc_calloc.c`, a second
   build of `calloc.c`), which, when the allocation succeeds, reads
   `__malloc_replaced` during `load_deps`; the loader stores 1 to it later
   only when lookup finds a replacement `malloc` (dynlink.c:2054). An
   initial value chosen at the start would show the final flag too early
   on the interposed run. The second part, with the reference runs, records
   the link options, the loader's incoming boundary, the runs' data and
   the stage-wise writes.
3. **MUSL-SH-3 (M, TRUSTED): musl's loader facts** (T-L1) and the
   interpreter path (I11) in `Elf.lean`, with the run harness's
   content-hash and launch-mode checks. In three PRs: the facts, in
   docs/TRUST.md, *musl's dynamic loader* (D1); then the reader's musl
   interpreter path and its refusals under musl's loader (version tables
   and counts, `R_X86_64_COPY`, a file without a lookup table, a name
   musl's lookup finds otherwise than the reader's walk, and a name whose
   first entry is undefined with a nonzero value; D2a); then the run
   guard (D2b). The coordinator approves each, as it approves
   TRUST.md content and trusted diffs that leave Correctness.lean's text
   unchanged.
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
7. **MUSL-SH-6 (M, TRUSTED adapters): the profile's shared link mode**
   in the driver (section 3), with the `protected` patch to
   `stdio_impl.h` recorded in MUSL-3's manifest, and the loader's
   disposition (gcc, under (A)) recorded as foreign objects. Depends on 6
   and on MUSL-6 (whose no-glibc rule and archive naming it reuses).
   Acceptance includes: the fail-closed `loader_data_foreign_refs` is
   empty on the `lean-cc` build (the inventory with `--map`, `--lean-cc`
   and the route's `--planned-foreign` record, under `--require-checked`),
   which checks OnlyLoaderNames (#1304). For that check to be evidence,
   the inventory must also (Codex round 2 on #1333; #1357):
   tie the objects it scans, the map and the image to one link
   invocation, so that a rebuilt object or a stale map cannot stand in
   for the linked one; locate GCC's startup objects with the link's own
   search arguments (musl's `CFLAGS_ALL` and `LDFLAGS_ALL`, such as a
   `-B` prefix), not `CC` alone; and treat every spelling that binds to a
   listed object (musl's alias `_environ` for `__environ`) as naming it.
8. **MUSL-SH-7 (M, TRUSTED adapters): the profile's dynamic executable
   link and DSO link** (I11 to I14, and I15's export check), and the
   `-rdynamic` export check. Depends on 3 and 7.
9. **MUSL-SH-8 (M): the dynamic run** of libc-test (section 6), with
   records carrying fields 4 and 5, and the test DSOs and executables
   gcc-built where the table says so: in the first dynamic run
   `dlopen_dso.so` is gcc-built too, until step 10's I15 and I16 land.
   Depends on 8 and MUSL-7. This is where the five tests first run, and
   it is milestone 12's shared exit.
10. **Later, outside milestone 12's exit:** I16's constructor admission
    with its fixture (after the frontend's `constructor` admission or the
    recorded patch), which with I15 moves `dlopen_dso.so` to `lean-cc`;
    TLS-GD (T-S4, I17, the general-dynamic lowering; after milestone 9's
    TLS lowering and milestone 10's admission, extending D11), which
    moves the TLS DSOs to `lean-cc`; the function-pointer conversion
    extension that would move `functional/dlopen`'s executable to
    `lean-cc`; the hosted startup adapter and callback registration
    (T-S2, milestone 14); the composition statement (SQ2); option (B)'s
    loader compile, if it is ruled.

Dependencies on milestones 6, 9 and 10. The checked shared exit (step
9) needs:

* **Milestone 6 (PIC):** the GOT slice (#859) and the library statement's
  remaining part (#645). Nothing in the shared build is reachable
  without them: musl's PIC units take external function addresses and
  read external objects.
* **Milestone 9 (inline assembly; Q4 ruled (A2)):** every musl unit's
  system calls and the thread pointer, as for the static profile, and
  the complex slice (no `libgcc` helper). The shared build adds none of
  its own under (A); under (B) the loader's `GETFUNCSYM` needs the slice
  or a stub, and `CRTJMP` the foreign-stub patch.
* **Milestone 10 (concurrency, TLS):** nothing. `libc.so` itself has no
  TLS, and the exit runs the TLS DSOs and `tls_get_new-dtv` gcc-built.

Replacing those foreign components and claiming their coverage (step
10) needs, beyond that, milestone 9's TLS lowering and milestone 10's
`_Thread_local` admission and threads, with D11 extended to dynamic TLS.

## 8. Questions for Kim

These change a guarantee, a trusted file or PLAN.md's reading.

* **SQ1. The loader (4.2).** (A) gcc-built loader as the environment,
  under the nonlocal-transfer exclusion and Q7's note (recommended);
  (B) `lean-cc` compiles it, still the environment in the statement,
  which needs a ruling on `setjmp` units and adds robustness evidence
  only; (C) the loader inside the theorem, a verification project
  nothing schedules.
* **SQ2. Composition (4.3).** Whether milestone 12 requires composed
  whole-program evidence from the dynamic run: (a) not in milestone 12:
  the dynamic run is evidence for the executables' units and for
  `libc.so`'s covered invocations separately, and the static run carries
  the whole-program evidence for musl (recommended); (b) plan the
  composition theorem as a milestone 12 or 14 item. Under either, a
  trace through `main` or a callback also needs the hosted startup
  adapter and #236 (T-S2), which composition alone does not give.
* **SQ3. Interposition (T-S1).** (a) Keep musl's `--dynamic-list`, with
  the trusted interposition change (recommended:
  `regression/flockfile-list`'s dynamic variant needs it). (b) Link with
  `-Bsymbolic-functions` and no list, a recorded build deviation that
  needs no function interposition change: musl's internal allocation
  calls are then bound in the library, so `flockfile-list`'s `tmpfile`
  allocates with libc's `malloc` and frees with libc's `free`, its
  allocator sees neither, and the test no longer tests what it is for
  (recorded as such). Data stay interposable either way: (b) leaves
  every exported object preemptible, so the GOT slice's copy-relocation
  and `GLOB_DAT` obligations (I4, I14) apply to all of them, where (a)
  applies them to the listed ones.
* **SQ4. The dynamic run's scope (section 6).** (a) Every retained
  dynamic target: the stock dynamic graph with `musl/pleval`'s dynamic
  variant skipped and the static profile's exclusions and dispositions
  carried over (recommended); (b) only the five tests, with every other
  target's dynamic variant recorded as skipped.
* **SQ5. The trusted changes of 5.4.** Approval of each change by name
  (T-S1, T-S3, T-S4, T-L1, the tooling checks T-I1 to T-I17 and the
  trusted adapters), within the grouped PRs of section 7 (T-S1 with
  T-S3 in MUSL-SH-4, I1 to I10 in MUSL-SH-5), or a different split.
