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
| POSIX.1-2017 | IEEE Std 1003.1-2017 (The Open Group Base Specifications Issue 7, 2018 edition) | the XSH page of `flockfile` (with `ftrylockfile` and `funlockfile`) | the `flockfile` family's intake refusal (CONCURRENCY.md 2.6; stream locking itself is a TRUST.md premise) and the `pthread_*` intake refusal (CONCURRENCY.md 2.2); decision D10 (a) names it, with XBD 4.12 *Memory Synchronization*, as the source of the POSIX contracts that lifting that refusal writes (#371) |
| GNU `libatomic` binary | package `libatomic-14.2.1-7.amzn2023.0.3.x86_64`, `libatomic.so.1.2.0`, SHA-256 `02fef229ee9bee4d3373d21857c92da7b90b054af70dcd3a87620031975f4ae8` (observed behaviour, by disassembly) | entry points `__atomic_load`, `__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange`, `__atomic_is_lock_free`, the 1-, 2-, 4- and 8-byte sized entry points (stores, exchanges, RMWs and compare-exchanges committed by a locked instruction for every order (the RMWs without one, `nand` among them, by a load and a `lock cmpxchg` retry loop), `__atomic_store_4` an `xchg`; loads a plain `mov`), `atomic_flag_test_and_set` and `atomic_flag_clear` with their `_explicit` forms (a byte exchange for every order), `atomic_thread_fence` (a drain for every order) and `atomic_signal_fence`. Two kinds of observation are taken from it: memory-access and barrier behaviour (the store orders above, a plain load's lack of a drain, the fence's drain for every order), and the lock-free query's answers (an alignment-sensitive observation); the grouping of each helper call's effects is a one-step premise (`docs/TRUST.md`), not an observation | the word path and its barriers, and the lock-free query's answers: [design/CONCURRENCY.md](design/CONCURRENCY.md) |
| GNU C library binary | package `glibc-2.34-231.amzn2023.0.8.x86_64`, `libc.so.6`, SHA-256 `046787bde8bd4c8af5a719d0f0925349bdd47d054e2efc6b1fb22a529b26af10` (observed behaviour, by disassembly and by runtime probes; entries marked "observed" are probes) | `pthread_create` (the order of the handle write and the clone); `__pthread_once_slow` (the reset when an initialiser exits its thread); `pthread_once`/`call_once` (the plain load on a completed flag); `start_thread` (decrements `__nptl_nthreads` at `0x8b192` before the zero test); `__exit_funcs_lock` released by a registration (`0x41739`) and taken before each handler (`0x41cf6`); `__new_exitfn`'s `calloc` failure path (`0x4167d`, `0x41688`); `__run_exit_handlers` takes `__exit_funcs_lock` before the empty check; `aligned_alloc(64, 65)` (non-null, aligned, observed); `malloc`/`realloc` failure (`errno` set to `ENOMEM`, observed); `aligned_alloc` (`EINVAL` for an alignment above `SIZE_MAX / 2 + 1`, observed); `__libc_free` saves and restores `errno` (`0x9b882`, `0x9b8d3`, `0x9b91a`); `__run_exit_handlers` sets `__exit_funcs_done` (`0x41db0`) and `__new_exitfn` then refuses registrations (`0x415c4`); the last thread's exit processing (a join of that thread from a handler-created worker does not return before the process exits); the thread count at a thread's end (a thread created by an `atexit` handler after the last thread's `thrd_exit` whose end takes the thread count to zero calls `exit(0)` and blocks, while one whose end leaves another counted thread ends and can be joined); `thrd_join` (the `res` write before the status check); `tss_create`/`pthread_key_create` (no write on key exhaustion), `tss_set`/`pthread_setspecific` (allocation failure), `thrd_exit` (a call of `pthread_exit` at `0x9404d`), `aligned_alloc` (a zero or non-power-of-two alignment up to `SIZE_MAX / 2 + 1` not refused: up to 16 it calls `malloc`, above it rounds up to a power of two), `pthread_exit` and the start-routine return (`__nptl_deallocate_tsd`, the destructor passes, after the unwind); `tmpnam` (the static buffer of `tmpnam(NULL)`); lock elision (`__lll_lock_elision`, the tunable) | the thread-creation and once-flag contracts, and the elision premise; synchronisation objects are otherwise opaque (D14): [design/CONCURRENCY.md](design/CONCURRENCY.md) |
| IEEE 754-2019 | 2019 | all | floating point, via `lean-x86-float` |
| Using the GNU Compiler Collection (the GCC manual) | for GCC 14 (gcc.gnu.org/onlinedocs, the GCC 14 release series), checked against GCC 11.5 and 14 as installed | *Using Assembly Language with C*: *Basic Asm*, *Extended Asm* (*Volatile*, *Output Operands*, *Input Operands*, *Clobbers and Scratch Registers*, *Goto Labels*), *Constraints*; *Common Variable Attributes* (`used`) | the meaning of GNU inline assembly, which C17 leaves to the implementation (J.5.10): `docs/C-SEMANTICS.md`, *Inline assembly* |
| Using the GNU Compiler Collection (the GCC manual), linkage attributes | for GCC 14 (gcc.gnu.org/onlinedocs, the GCC 14 release series), checked against GCC 11.5 as installed | *Common Function Attributes* (`alias`, `gnu_inline`, `noreturn`, `section`, `used`, `visibility`, `weak`), *Common Variable Attributes* (the same for objects, `common`), *Inline* (*An Inline Function is As Fast As a Macro*), *Other Builtins* (`__builtin_va_arg_pack`, `__builtin_va_arg_pack_len`), *Code Gen Options* (`-fno-common`), *Asm Labels* | GNU linkage attributes and inline-only definitions: `docs/C-SEMANTICS.md`, *Linkage attributes and inline definitions*; `VerifiedCCSpec/C/LinkAttrs.lean` |
| GNU binutils: *The GNU linker* (`ld`) manual, and the x86-64 default linker script | binutils 2.41 as installed (`ld --version`: 2.41-50.amzn2023), the script printed by `ld --verbose` (`elf_x86_64.x`, with `--eh-frame-hdr` as GCC 11 passes it for a non-PIE dynamic executable) | *Options* (`--eh-frame-hdr`, `-static`, `-pie`), *Scripts* (*PROVIDE*, *Input Section Basics*, *Output Section Discarding*), the `__start_`/`__stop_` section symbols (*Orphan Sections*), weak symbol resolution as observed with GCC 11.5 | the weak-binding and linker-symbol rules of resolution (`ldAssigned`, `ldProvided`, `ldRefOK`, `boundSyms`, the section-name rules): `docs/C-SEMANTICS.md`, *Linkage attributes and inline definitions* |
| DWARF 5 | DWARF Debugging Information Format, Version 5 | line tables, CFI, location lists | debug information |
| Companion libraries and Kraken | the commits pinned in `lake-manifest.json` (listed in `docs/TOOLCHAIN.md`): `lean-c-frontend` `82abe900`, `lean-verified-asm` `888f0308`, Kraken `35c1bf14`, `lean-hardware-float` `030807f8` | documentation and public interfaces (`lean-c-frontend`: `docs/AST.md`, `docs/INTERFACE.md`, `CFrontend.Ast`, `CFrontend.elaborateFile`, `CFrontend.Check.checkWellTyped`) | the interfaces this compiler consumes |

## Methods

| Work | Sections used | Purpose |
|---|---|---|
| G. D. Plotkin, *A Structural Approach to Operational Semantics* (1981; J. Log. Algebr. Program. 2004) | all | style of the relational semantics |
| R. Cytron, J. Ferrante, B. K. Rosen, M. N. Wegman, F. K. Zadeck, *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph*, TOPLAS 13(4), 1991 | all | SSA construction |
| L. George and A. W. Appel, *Iterated Register Coalescing*, TOPLAS 18(3), 1996 | all | coalescing in the register allocator |
| M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon, A. Zwinkau, *Simple and Efficient Construction of Static Single Assignment Form*, Compiler Construction (CC 2013), LNCS 7791 | section 3.1 (trivial φ-functions and their removal) | SSA construction: the removal of trivial block parameters after a maximal placement (docs/design/SSA.md, section 3.1); recorded for milestone 7, whose brief allows it as the construction algorithm. Its subject is SSA construction in an unverified compiler; later papers that verify it are excluded and not used |

## Textbooks

| Work | Purpose |
|---|---|
| A. W. Appel, *Modern Compiler Implementation* | general compiler design |
| S. S. Muchnick, *Advanced Compiler Design and Implementation* | optimisations |
| K. D. Cooper and L. Torczon, *Engineering a Compiler* | general compiler design, instruction selection |
| F. Rastello and F. Bouchez Tichadou (eds.), *SSA-based Compiler Design* | SSA middle end and SSA-based register allocation |

Chapters are recorded here as they are used.

| Work (edition) | Chapters used | Purpose |
|---|---|---|
| Rastello and Bouchez Tichadou (eds.), *SSA-based Compiler Design* (Springer, 2022, first edition) | *Standard construction and destruction algorithms* (placement, renaming, parallel-copy sequentialisation); *Liveness*; *Register allocation* (chordal interference of strict SSA, colouring in a perfect elimination order, spilling and coalescing in SSA-based allocation) | milestone 7: docs/design/SSA.md, sections 3 to 5 and 7 |
| Appel, *Modern Compiler Implementation in ML* (Cambridge University Press, 1998) | *Liveness analysis*, *Register allocation* (interference, the copy rule, colouring), *Static single-assignment form* (dominators) | milestone 7: docs/design/SSA.md, sections 2, 5 and 7 |
| Cooper and Torczon, *Engineering a Compiler* (Morgan Kaufmann, 2012, second edition) | *Data-flow analysis* (iterative dominators and liveness), *Instruction selection* (tiling, maximal munch) | milestone 7: docs/design/SSA.md, sections 2, 6 and 7 |

## Additions

### Tools run as black-box binaries

A tool listed here is run as a binary only. Its source code, semantic
definitions, documentation (beyond its command-line usage) and papers about
it are not read; the files read are listed.

| Tool | Version | Licence | Files read | Purpose |
|---|---|---|---|---|
| Cerberus (`github.com/rems-project/cerberus`) | commit `956cec5c9318f38c2b077f7552e6ccec99838fa6` (2026-12-11; `cerberus --version`: `cn-pin-164-g956cec5`), built with opam into the switch `cerberus` (OCaml 4.14.2) | BSD 2-Clause, with third-party exceptions (MIT, BSD 3/4-Clause, ISC, GPL 2.0+ files, none of them used here); `LICENSE` sha256 `34bd71b8bf0195d11c52441ce31ba288e42772ad8ccbd5aa629d69239bab3cbb`, `THIRD_PARTY_FILES.md` sha256 `4a0627e2790a72c0f749453b426253125ee09230131860fd1c3b61a3dfe67c09`; registered in `tests/MANIFEST`, record `[cerberus]`, and verified by the nightly job before building | `LICENSE`, `THIRD_PARTY_FILES.md` (licence exceptions), `cerberus --help` output | differential witness for the memory model, PLAN.md *Validation*: [design/CERBERUS-WITNESS.md](design/CERBERUS-WITNESS.md), `scripts/cerberus-witness.sh` |
| con-leche (`github.com/leanprover/con-leche`), con-ron (`github.com/leanprover/con-ron`), `leanexport` and `leanchecker` (through `v4.37.0` also nanoda and lean4lean, which `v4.38.0-rc1` no longer bundles) | as bundled in the `v4.38.0-rc1` toolchain; commits in `docs/TOOLCHAIN.md`, *Proof checkers*. Historical, as bundled in `v4.37.0` (the last that bundled them): `nanoda_bin` from `github.com/ammkrn/nanoda_lib` commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56` (crate version 0.4.31, Apache-2.0), and `lean4lean` from `github.com/Kha/lean4lean` tag `lean4-bundle-4.35`, commit `456abe5015fc8f54ea595561fc39523d7733c93f` | con-leche: Apache-2.0; con-ron: Apache-2.0; Lean core: Apache-2.0 (the toolchain's `LICENSES`) | `con-leche --help` and `con-ron --help` output (command line and exit codes), the toolchain's `src/LeanExport/Basic.lean` (the export's NDJSON records), `nanoda_bin --help` output (its configuration keys, through `v4.37.0`), `lake check --help` output, the toolchain's `src/lake/Lake/CLI/Check.lean` (how Lake invokes the bundled checkers), the `lean4export` README (command line) | independent re-checking of the main theorems, PLAN.md *Proofs*: [design/HYGIENE.md](design/HYGIENE.md), `scripts/kernel-check.sh`. These are Lean type checkers, not C compilers or C semantics. |
