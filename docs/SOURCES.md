# Sources

Implementers work only from `PLAN.md`, the sources recorded here, the
companion repositories and this repository (PLAN.md, *Ground rules*).
A further source is added only for a stated design question, recording its
edition, the sections used and the purpose. Additions are reviewed like
code. Individual WG14 papers and textbook chapters are screened too: a
work whose primary subject is an existing verified C compiler, its memory
models or systems derived from it is excluded, as is the source code or
proof script of any existing C compiler, verified compiler or formal C
semantics.

## Standards

| Work | Edition | Sections used | Purpose |
|---|---|---|---|
| ISO/IEC 9899:2011 (C11) | WG14 N1570 (committee draft, April 2011) | all, as needed | the C semantics; cited clause by clause in `docs/C-SEMANTICS.md` |
| ISO/IEC 9899:2018 (C17) | final draft (WG14 N2176) | all, as needed | C17 differences from C11 |
| ISO/IEC 9899:2024 (C23) | final draft; WG14 document number recorded when first used | the frontend's C23 subset | C23 features accepted by the frontend |
| ISO/IEC TS 6010 | ISO/IEC TS 6010:2025 (first used by the milestone-2 spike) | all | pointer provenance model (PNVI-ae-udi): `docs/design/MEMORY-SPIKE.md`, `VerifiedCCSpec/Spike/Mem.lean` |
| System V AMD64 psABI | version 1.0, and `gitlab.com/x86-psABIs/x86-64-ABI` at commit `e1ce098331da5dbd66e1ffc74162380bcc213236` (2025-03-12), pinned by the milestone-2 spike | calling convention (§3.2), data layout, code models, relocations; page size (§3.3.3) and the stack pointer at process entry (§3.4.1), for the loader assumption's stack alignment (`X64.Loaded.stackAlign`); the virtual address space's segments (§3.3.2) and the null page (§3.3.4), for the linked program's pieces apart from the stack and above 0 (`Link.LinkLoaded.pieces`) | ABI compliance and the target lifting: `docs/TARGET-SEMANTICS.md`, `VerifiedCCSpec/Target/X64/Machine.lean` |
| ELF Handling for Thread-Local Storage | Drepper, the version current when first used | x86-64 sections | TLS access models |
| System V gABI (ELF) | the current gABI | object files, symbols, relocations, dynamic linking | link model and linked-image check |
| Intel 64 and IA-32 Architectures SDM | the edition current when first used | instruction descriptions | instruction semantics questions not answered by Kraken |
| Intel 64 and IA-32 Architectures SDM, memory ordering | Vol. 3A, order number 253668-093US (September 2026) | Vol. 3A, chapter 11 *Multiple-Processor Management*: 11.1.1, 11.1.2 (11.1.2.1), 11.2.2, 11.2.3, 11.2.4 (11.2.4.1), and *Serializing Instructions* (chapter 8 in editions up to 2022); Vol. 2 (combined 2A–2D, order number 325383-093US, September 2026), `LOCK`, `XCHG`, `XADD`, `CMPXCHG`, `MFENCE` | the x86-TSO model and the atomics mapping: [design/CONCURRENCY.md](design/CONCURRENCY.md) |
| GCC manual | the GCC 11 manual | *Built-in Functions for Memory Model Aware Atomic Operations* | the `__atomic` orders, and `__ATOMIC_CONSUME` implemented as `__ATOMIC_ACQUIRE`: [design/CONCURRENCY.md](design/CONCURRENCY.md) |
| POSIX.1-2017 | IEEE Std 1003.1-2017 (The Open Group Base Specifications Issue 7, 2018 edition) | XBD 4.12 *Memory Synchronization*; the XSH pages of `pthread_create`, `pthread_join`, `pthread_detach`, `pthread_exit`, `pthread_mutex_*`, `pthread_cond_*`, `pthread_once`, `pthread_key_create` and the TSD calls, `pthread_attr_init`, `pthread_attr_setdetachstate`, `pthread_attr_destroy`; the XSH page of `flockfile` (with `ftrylockfile` and `funlockfile`) | the synchronisation rules and results of the `pthread_*` contracts (CONCURRENCY.md 2.2, decision D10), and the explicit stream-lock contracts of `flockfile`, `ftrylockfile` and `funlockfile` (CONCURRENCY.md 2.6); added to the source set by D10 (a), to be read when C4c writes those contracts |
| GNU `libatomic` binary | package `libatomic-14.2.1-7.amzn2023.0.3.x86_64`, `libatomic.so.1.2.0`, SHA-256 `02fef229ee9bee4d3373d21857c92da7b90b054af70dcd3a87620031975f4ae8` (observed behaviour, by disassembly) | entry points `__atomic_load`, `__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange`, `__atomic_is_lock_free`, `__atomic_store_4`, `__atomic_load_16`, `__atomic_store_16`, `__atomic_compare_exchange_16`, `__atomic_exchange_16` (its CPU-selected bodies at `0x42f0` and `0x4a10`: drain, two-half sample, `lock cmpxchg16b` retry loop, drain), `atomic_flag_test_and_set`, `atomic_flag_test_and_set_explicit`, `atomic_flag_clear`, `atomic_flag_clear_explicit` (`0x31a0`–`0x31d0`, each a byte `xchg` for every order), `atomic_thread_fence` (`0x3180`, a drain for every order) and `atomic_signal_fence` (`0x3190`, a `ret`), the lock-path routine at `0x2fc0` (up to 64 hashed mutexes in circular order from `(addr >> 6) & 63`), and the resolver of the 16-byte paths | the helper paths (exact width, partial word with its retry loop, lock), their buffer accesses and barriers, the lock-free query's answers, and the resolved AVX path: [design/CONCURRENCY.md](design/CONCURRENCY.md) |
| GNU C library binary | package `glibc-2.34-231.amzn2023.0.8.x86_64`, `libc.so.6`, SHA-256 `046787bde8bd4c8af5a719d0f0925349bdd47d054e2efc6b1fb22a529b26af10` (observed behaviour, by disassembly) | `pthread_mutex_unlock` (`__pthread_mutex_unlock_usercnt`), as called by `libatomic`'s lock path; `pthread_create` (the order of the handle write and the clone); `__pthread_once_slow` (the reset when an initialiser exits its thread); `pthread_once`/`call_once` (the plain load on a completed flag); `_IO_flush_all` for `fflush(NULL)` (`list_all_lock` held over the whole traversal, from `0x85b9d` to `0x85d6e`, and also taken by `_IO_link_in` and `_IO_un_link`; every default-mode stream's lock at `0x85caa`, before its state check; the sync call at `0x85c2f`, input streams included); `_IO_file_underflow` (`stdout`'s lock taken at `0x84166`, before the mode test at `0x84192`, and released at `0x841da`, with the flush of a line-buffered `stdout` between, when an unbuffered or line-buffered stream is refilled; the stream lock's owner test at `0x84157`); `_IO_flockfile` (the lock taken at `0x54f5f` whatever the locking mode); `freopen` (a successful reopen returns the same `FILE` object and resets caller-managed locking to internal, releasing a lock its caller held once); `exit`'s stream cleanup (`_IO_cleanup`: `_IO_flush_all` at `0x85e57`, then a second pass under `list_all_lock` from `0x85e95` to `0x860a6` that takes each default-mode stream's lock at `0x85f7a` and unbuffers it through `setbuf` at `0x8604e`; both wait on locks other threads hold); `_IO_cleanup`'s second pass skips `setbuf` for an unoriented stream (`_mode` tested at `0x85efe`); `_IO_flush_all` syncs an input stream only when unread input remains and its descriptor is not negative; `_IO_cleanup`'s second pass marks every visited stream byte-oriented (`0x85f06`); `freopen` on an unheld caller-managed stream leaves the lock count at −1 (observed); `_IO_ftrylockfile` (sets the count to 1 on a free lock, `0x55142`); `start_thread` (decrements `__nptl_nthreads` at `0x8b192` before the zero test); `list_all_lock` is recursive (owner test and count, `0x85b8d` to `0x85bc5`); `__exit_funcs_lock` released by a registration (`0x41739`) and taken before each handler (`0x41cf6`); `__new_exitfn`'s `calloc` failure path (`0x4167d`, `0x41688`); `__run_exit_handlers` sets `__exit_funcs_done` (`0x41db0`) and `__new_exitfn` then refuses registrations (`0x415c4`); `freopen`'s relink (`_IO_link_in` takes the stream lock in default mode, so a caller-managed reopen waits for a peer's `funlockfile`); the last thread's exit processing (a join of that thread from a handler-created worker does not return before the process exits); `mtx_timedlock` (a malformed deadline returns `thrd_error` at once on the waiting path, and a recursive owner relocks regardless); the thread count at a thread's end (a thread created by an `atexit` handler after the last thread's `thrd_exit` calls `exit(0)` at its end and blocks); `fwrite` (its lock paths, and the `_IO_USER_LOCK` branch around the lock at `0x781a5`); `thrd_join` (the `res` write before the status check); `tss_create`/`pthread_key_create` (no write on key exhaustion), `tss_set`/`pthread_setspecific` (allocation failure), `thrd_exit` (a call of `pthread_exit` at `0x9404d`), `aligned_alloc` (a non-power-of-two alignment rounded up, not refused), `pthread_exit` and the start-routine return (`__nptl_deallocate_tsd`, the destructor passes, after the unwind); `tmpnam` (the static buffer of `tmpnam(NULL)`); lock elision (`__lll_lock_elision`, the tunable) | the `libatomic` lock path's unlock barrier, the thread-creation and once-flag contracts, the stream contract's paths, and the elision premise; synchronisation objects are otherwise opaque (D14): [design/CONCURRENCY.md](design/CONCURRENCY.md) |
| IEEE 754-2019 | 2019 | all | floating point, via `lean-x86-float` |
| DWARF 5 | DWARF Debugging Information Format, Version 5 | line tables, CFI, location lists | debug information |
| Companion libraries and Kraken | the commits pinned in `lake-manifest.json` (listed in `docs/TOOLCHAIN.md`): `lean-c-frontend` `82abe900`, `lean-verified-asm` `076f3f98`, Kraken `775e797c`, `lean-hardware-float` `1863eea3` (through Kraken) | documentation and public interfaces (`lean-c-frontend`: `docs/AST.md`, `docs/INTERFACE.md`, `CFrontend.Ast`, `CFrontend.elaborateFile`, `CFrontend.Check.checkWellTyped`) | the interfaces this compiler consumes |

## Methods

| Work | Sections used | Purpose |
|---|---|---|
| G. D. Plotkin, *A Structural Approach to Operational Semantics* (1981; J. Log. Algebr. Program. 2004) | all | style of the relational semantics |
| R. Cytron, J. Ferrante, B. K. Rosen, M. N. Wegman, F. K. Zadeck, *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph*, TOPLAS 13(4), 1991 | all | SSA construction |
| L. George and A. W. Appel, *Iterated Register Coalescing*, TOPLAS 18(3), 1996 | all | coalescing in the register allocator |

## Textbooks

| Work | Purpose |
|---|---|
| A. W. Appel, *Modern Compiler Implementation* | general compiler design |
| S. S. Muchnick, *Advanced Compiler Design and Implementation* | optimisations |
| K. D. Cooper and L. Torczon, *Engineering a Compiler* | general compiler design, instruction selection |
| F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design* | SSA middle end and SSA-based register allocation |

Chapters are recorded here as they are used.

## Additions

### Tools run as black-box binaries

A tool listed here is run as a binary only. Its source code, semantic
definitions, documentation (beyond its command-line usage) and papers about
it are not read; the files read are listed.

| Tool | Version | Licence | Files read | Purpose |
|---|---|---|---|---|
| Cerberus (`github.com/rems-project/cerberus`) | commit `956cec5c9318f38c2b077f7552e6ccec99838fa6` (2026-12-11; `cerberus --version`: `cn-pin-164-g956cec5`), built with opam into the switch `cerberus` (OCaml 4.14.2) | BSD 2-Clause, with third-party exceptions (MIT, BSD 3/4-Clause, ISC, GPL 2.0+ files, none of them used here); `LICENSE` sha256 `34bd71b8bf0195d11c52441ce31ba288e42772ad8ccbd5aa629d69239bab3cbb`, `THIRD_PARTY_FILES.md` sha256 `4a0627e2790a72c0f749453b426253125ee09230131860fd1c3b61a3dfe67c09`; registered in `tests/MANIFEST`, record `[cerberus]`, and verified by the nightly job before building | `LICENSE`, `THIRD_PARTY_FILES.md` (licence exceptions), `cerberus --help` output | differential witness for the memory model, PLAN.md *Validation*: [design/CERBERUS-WITNESS.md](design/CERBERUS-WITNESS.md), `scripts/cerberus-witness.sh` |
| nanoda (`nanoda_bin`, `github.com/ammkrn/nanoda_lib`), lean4lean (`github.com/Kha/lean4lean`), `leanexport` and `leanchecker` | as bundled in the `v4.37.0` toolchain; commits in `docs/TOOLCHAIN.md`, *Proof checkers* | nanoda: Apache-2.0; lean4lean: Apache-2.0; Lean core: Apache-2.0 (the toolchain's `LICENSES`) | `nanoda_bin --help` output (its configuration keys), `lake check --help` output, the toolchain's `src/lake/Lake/CLI/Check.lean` (how Lake invokes the bundled checkers), the `lean4export` README (command line) | independent re-checking of the main theorems, PLAN.md *Proofs*: [design/HYGIENE.md](design/HYGIENE.md), `scripts/kernel-check.sh`. These are Lean type checkers, not C compilers or C semantics. |
