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
| The C99 draft with Technical Corrigenda 1 to 3 (not ISO/IEC 9899:1999 itself) | WG14 N1256 (committee draft, September 2007) | 5.1.2.3, 6.2.6.1, 6.3.2.1, 6.3.2.3, 6.5.5, 6.7.8, 6.8.5, 7.20.3 and 7.20.3.4 in `docs/design/CHOICE-ORACLE.md`; the clauses the C99 citation table maps, a deliverable of the edition PR | the per-unit C99 edition (decision 70(b)): `docs/design/CHOICE-ORACLE.md` and the C99 citation table |
| ISO/IEC 9899:2011 (C11) | WG14 N1570 (committee draft, April 2011) | all, as needed | the C semantics; cited clause by clause in `docs/C-SEMANTICS.md` |
| ISO/IEC 9899:2018 (C17) | final draft (WG14 N2176) | all, as needed | C17 differences from C11 |
| ISO/IEC 9899:2024 (C23) | final draft; WG14 document number recorded when first used | the frontend's C23 subset | C23 features accepted by the frontend |
| WG14 defect reports DR 260 and DR 451 | DR 260 (UK C Panel, 2001-09-07, version 1.1 of 2004-09-28; no WG14 N-number on the report), https://www.open-std.org/jtc1/sc22/wg14/www/docs/dr_260.htm; DR 451 (WG14 reference document N1747, version 1.1 of April 2014), https://www.open-std.org/jtc1/sc22/wg14/www/docs/dr_451.htm. Only the reports and their responses are used: DR 260's Committee Response, and DR 451's Proposed Committee Response (April 2014). The accompanying papers N1793 and N1818 are not, because their authors' subject includes a formal C semantics (screening rule above) | the responses on indeterminate values (DR 260's committee response; DR 451's proposed committee response) | in `docs/design/CHOICE-ORACLE.md`: whether repeated reads of an indeterminate `unsigned char` may differ (C17's relation for `indet.charRead`); DR 260's response for a dead pointer object's representation, whose bit pattern may change; and DR 451's proposed response for indeterminacy propagating through assignment and arithmetic (`a[0] = a[0]`, `a[0] += 0`); docs/C-SEMANTICS.md also cites DR 451 (*Bytes and the uninitialised-read rule*) for unconditional undefined behaviour on arithmetic, a misattribution that issue #338 records |
| ISO/IEC TS 6010 | ISO/IEC TS 6010:2025 (first used by the milestone-2 spike) | all | pointer provenance model (PNVI-ae-udi): `docs/design/MEMORY-SPIKE.md`, `VerifiedCCSpec/Spike/Mem.lean` |
| System V AMD64 psABI | version 1.0, and `gitlab.com/x86-psABIs/x86-64-ABI` at commit `e1ce098331da5dbd66e1ffc74162380bcc213236` (2025-03-12), pinned by the milestone-2 spike | calling convention (§3.2), data layout, code models, relocations; page size (§3.3.3) and the stack pointer at process entry (§3.4.1), for the loader assumption's stack alignment (`X64.Loaded.stackAlign`); the virtual address space's segments (§3.3.2) and the null page (§3.3.4), for the linked program's pieces apart from the stack and above 0 (`Link.LinkLoaded.pieces`) | ABI compliance and the target lifting: `docs/TARGET-SEMANTICS.md`, `VerifiedCCSpec/Target/X64/Machine.lean` |
| ELF Handling for Thread-Local Storage | Drepper, the version current when first used | x86-64 sections | TLS access models |
| System V gABI (ELF) | the current gABI | object files, symbols, relocations, dynamic linking | link model and linked-image check |
| Intel 64 and IA-32 Architectures SDM | the edition current when first used | instruction descriptions | instruction semantics questions not answered by Kraken |
| IEEE 754-2019 | 2019 | all | floating point, via `lean-x86-float` |
| Using the GNU Compiler Collection (the GCC manual) | for GCC 14 (gcc.gnu.org/onlinedocs, the GCC 14 release series), checked against GCC 11.5 and 14 as installed | *Using Assembly Language with C*: *Basic Asm*, *Extended Asm* (*Volatile*, *Output Operands*, *Input Operands*, *Clobbers and Scratch Registers*, *Goto Labels*), *Constraints*; *Common Variable Attributes* (`used`); *Statement Exprs* | the meaning of GNU inline assembly, which C17 leaves to the implementation (J.5.10): `docs/C-SEMANTICS.md`, *Inline assembly*; the evaluation of a statement expression relative to its enclosing expression, for `<stdatomic.h>`'s expansions: `docs/C-SEMANTICS.md`, *Known imprecisions* (spurious undefined behaviour through `<stdatomic.h>`'s statement expressions) |
| Using the GNU Compiler Collection (the GCC manual), linkage attributes | for GCC 14 (gcc.gnu.org/onlinedocs, the GCC 14 release series), checked against GCC 11.5 as installed | *Common Function Attributes* (`alias`, `gnu_inline`, `noreturn`, `section`, `used`, `visibility`, `weak`), *Common Variable Attributes* (the same for objects, `common`), *Inline* (*An Inline Function is As Fast As a Macro*), *Other Builtins* (`__builtin_va_arg_pack`, `__builtin_va_arg_pack_len`), *Code Gen Options* (`-fno-common`), *Asm Labels* | GNU linkage attributes and inline-only definitions: `docs/C-SEMANTICS.md`, *Linkage attributes and inline definitions*; `VerifiedCCSpec/C/LinkAttrs.lean` |
| Using the GNU Compiler Collection (the GCC manual), integers | for GCC 11.5 (gcc.gnu.org/onlinedocs/gcc-11.5.0), checked against GCC 11.5 as installed | *C Implementation-Defined Behavior*, *Integers implementation* ("GCC does not use the latitude given in C99 and C11 only to treat certain aspects of signed '<<' as undefined": for a count in range, the sign of the left operand and the range of the product; with `-pedantic`, GCC warns about such a shift where constant expressions are required); counts out of range stay undefined by C17 6.5.7p3 | the signed left shift of a negative value or past the sign bit, GCC's two's complement: `docs/C-SEMANTICS.md`, *Integers*, c17-137; `VerifiedCCSpec/C/Value.lean`, `intArith` |
| GNU binutils: *The GNU linker* (`ld`) manual, and the x86-64 default linker script | binutils 2.41 as installed (`ld --version`: 2.41-50.amzn2023), the script printed by `ld --verbose` (`elf_x86_64.x`, with `--eh-frame-hdr` as GCC 11 passes it for a non-PIE dynamic executable) | *Options* (`--eh-frame-hdr`, `-static`, `-pie`), *Scripts* (*PROVIDE*, *Input Section Basics*, *Output Section Discarding*), the `__start_`/`__stop_` section symbols (*Orphan Sections*), weak symbol resolution as observed with GCC 11.5 | the weak-binding and linker-symbol rules of resolution (`ldAssigned`, `ldProvided`, `ldRefOK`, `boundSyms`, the section-name rules): `docs/C-SEMANTICS.md`, *Linkage attributes and inline definitions* |
| DWARF 5 | DWARF Debugging Information Format, Version 5 | line tables, CFI, location lists | debug information |
| Companion libraries and Kraken | the commits pinned in `lake-manifest.json` (listed in `docs/TOOLCHAIN.md`): `lean-c-frontend` `521a0a90`, `lean-verified-asm` `d905d0e3`, Kraken `35c1bf14`, `lean-hardware-float` `030807f8` | documentation and public interfaces (`lean-c-frontend`: `docs/AST.md`, `docs/INTERFACE.md`, `LeanCFrontend.Ast`, `LeanCFrontend.elaborateFile`, `LeanCFrontend.Check.checkWellTyped`) | the interfaces this compiler consumes |

## Methods

| Work | Sections used | Purpose |
|---|---|---|
| G. D. Plotkin, *A Structural Approach to Operational Semantics* (1981; J. Log. Algebr. Program. 2004) | all | style of the relational semantics |
| R. Cytron, J. Ferrante, B. K. Rosen, M. N. Wegman, F. K. Zadeck, *Efficiently Computing Static Single Assignment Form and the Control Dependence Graph*, TOPLAS 13(4), 1991 | all | SSA construction |
| L. George and A. W. Appel, *Iterated Register Coalescing*, TOPLAS 18(3), 1996 | all | coalescing in the register allocator |
| M. Braun, S. Buchwald, S. Hack, R. Leißa, C. Mallon, A. Zwinkau, *Simple and Efficient Construction of Static Single Assignment Form*, Compiler Construction (CC 2013), LNCS 7791 | section 3.1 (trivial φ-functions and their removal) | SSA construction: the removal of trivial block parameters after a maximal placement (docs/design/SSA.md, section 3.1); recorded for milestone 7, whose brief allows it as the construction algorithm. Its subject is SSA construction in an unverified compiler; later papers that verify it are excluded and not used |
| M. N. Wegman and F. K. Zadeck, *Constant Propagation with Conditional Branches*, TOPLAS 13(2), 1991 | all | sparse conditional constant propagation (docs/design/OPT.md, M5); its subject is an unverified optimiser |
| T. Granlund and P. L. Montgomery, *Division by Invariant Integers using Multiplication*, PLDI 1994 | all | strength reduction of division and remainder by constants as selection rules (docs/design/OPT.md, B4b and B4c) |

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
| Muchnick, *Advanced Compiler Design and Implementation* (Morgan Kaufmann, 1997) | the chapters on early optimisations (constant folding, value numbering, copy propagation, sparse conditional constant propagation), redundancy elimination, loop optimisations (loop-invariant code motion, induction variables, strength reduction), dead-code elimination, and procedure optimisations (tail calls, inlining) | milestone 8: docs/design/OPT.md, section 3 |
| Cooper and Torczon, *Engineering a Compiler* (Morgan Kaufmann, 2012, second edition) | the chapters on optimisation scope and value numbering, and on scalar optimisations (dead code, constant propagation, strength reduction, code motion) | milestone 8: docs/design/OPT.md, section 3 |
| Rastello and Bouchez Tichadou (eds.), *SSA-based Compiler Design* (Springer, 2022, first edition) | the chapters on propagation over SSA (constant and copy propagation) and on redundancy elimination (value numbering) | milestone 8: docs/design/OPT.md, sections 2.3 and 3 |

## Additions

### Tools run as black-box binaries

A tool listed here is run as a binary only. Its source code, semantic
definitions, documentation (beyond its command-line usage) and papers about
it are not read; the files read are listed.

| Tool | Version | Licence | Files read | Purpose |
|---|---|---|---|---|
| Cerberus (`github.com/rems-project/cerberus`) | commit `956cec5c9318f38c2b077f7552e6ccec99838fa6` (2026-12-11; `cerberus --version`: `cn-pin-164-g956cec5`), built with opam into the switch `cerberus` (OCaml 4.14.2) | BSD 2-Clause, with third-party exceptions (MIT, BSD 3/4-Clause, ISC, GPL 2.0+ files, none of them used here); `LICENSE` sha256 `34bd71b8bf0195d11c52441ce31ba288e42772ad8ccbd5aa629d69239bab3cbb`, `THIRD_PARTY_FILES.md` sha256 `4a0627e2790a72c0f749453b426253125ee09230131860fd1c3b61a3dfe67c09`; registered in `tests/MANIFEST`, record `[cerberus]`, and verified by the nightly job before building | `LICENSE`, `THIRD_PARTY_FILES.md` (licence exceptions), `cerberus --help` output | differential witness for the memory model, PLAN.md *Validation*: [design/CERBERUS-WITNESS.md](design/CERBERUS-WITNESS.md), `scripts/cerberus-witness.sh` |
| con-leche (`github.com/leanprover/con-leche`), con-ron (`github.com/leanprover/con-ron`), `leanexport` and `leanchecker` (through `v4.37.0` also nanoda and lean4lean, which `v4.38.0-rc1` no longer bundles) | as bundled in the `v4.38.0-rc1` toolchain; commits in `docs/TOOLCHAIN.md`, *Proof checkers*. Historical, as bundled in `v4.37.0` (the last that bundled them): `nanoda_bin` from `github.com/ammkrn/nanoda_lib` commit `8de7e0c4ed3052745a7f8725164efd9e76d84c56` (crate version 0.4.31, Apache-2.0), and `lean4lean` from `github.com/Kha/lean4lean` tag `lean4-bundle-4.35`, commit `456abe5015fc8f54ea595561fc39523d7733c93f` | con-leche: Apache-2.0; con-ron: Apache-2.0; Lean core: Apache-2.0 (the toolchain's `LICENSES`) | `con-leche --help` and `con-ron --help` output (command line and exit codes), the toolchain's `src/lean/LeanExport/Basic.lean` (the export's NDJSON records), `nanoda_bin --help` output (its configuration keys, through `v4.37.0`), `lake check --help` output, the toolchain's `src/lean/lake/Lake/CLI/Check.lean` (how Lake invokes the bundled checkers), the `lean4export` README (command line) | independent re-checking of the main theorems, PLAN.md *Proofs*: [design/HYGIENE.md](design/HYGIENE.md), `scripts/kernel-check.sh`. These are Lean type checkers, not C compilers or C semantics. |

### Lean toolchain sources and host headers read

Lake is the Lean toolchain's build tool, not a C compiler or a C semantics. Its source files listed here are read, for how it invokes a C compiler and what it traces; `leanc` is run as a binary only.

| Tool | Version | Licence | Files read | Purpose |
|---|---|---|---|---|
| Lake and `leanc` (the Lean toolchain's build tool and its C compiler wrapper; `leanc` is run as a binary, its output observed) | as bundled in the `v4.37.0` toolchain (the files below are the same in `v4.38.0-rc1` where this repository's use depends on them) | Lean core, Lake and `leanc`: Apache-2.0 (the toolchain's `LICENSE`; its `LICENSES` holds the release's third-party notices, with no entry for some bundled native libraries, such as libz, libgcc_s, libuv, libssl and libcrypto, whose licences are their upstream projects'; tests/MANIFEST) | the toolchain's `src/lean/lake/Lake/Build/Common.lean` (`buildO`, `buildStaticLib`, `buildArtifactUnlessUpToDate`, `checkHashUpToDate'`, `inputTextFile`), `src/lean/lake/Lake/Build/Actions.lean` (`compileO`), `src/lean/lake/Lake/Build/Trace.lean` (`computeTrace` of a file, `TextFilePath`, `computeTextFileHash`), `src/lean/lake/Lake/Config/Monad.lean` (the package's `enableArtifactCache` before `LAKE_ARTIFACT_CACHE`), `src/lean/lake/Lake/Config/InstallPath.lean` (`LEAN_CC`, `cFlags`, `ccFlags`) and `src/lean/lake/Lake/Config/LeanConfig.lean` (the build types' C flags, `-O3 -DNDEBUG`), `src/lean/lake/Lake/Config/LeanLib.lean` (`leancArgs`, which applies them to Lean-emitted C), `src/lean/lake/Lake/Build/Module.lean` (the native objects and link information, which add the `extern_lib` archive to the link) and `buildLeanExeSync` in `Build/Common.lean`; `leanc --print-cflags` and `--print-ldflags` output; the toolchain's `include/lean/lean.h`, read for which of its constructs `lean-cc` refuses (its `_Atomic` declarations, from `lean_thunk_object`'s fields, and `LEAN_NORETURN`) | `lean-cc` as Lake's C compiler (milestone 14, #243): docs/DRIVER.md, *Lean's Lake*, and `tests/run.sh`, area `lake`. Lake is a build tool, not a C compiler or C semantics. |
| GCC's `<stdatomic.h>` (the host compiler's freestanding header, as `lean.h` includes it) | GCC 11.5 on x86-64 Linux (its `lib/gcc/<target>/11/include/stdatomic.h`) | GPL-3.0-or-later with the GCC Runtime Library Exception | its first declarations (`typedef _Atomic _Bool atomic_bool`), read to place the first error of `lean-cc` on `lean.h` | docs/DRIVER.md, *Lean's Lake* (the `lean.h` limitation). A header of a C library, not a compiler's internals or a C semantics. |
