# Status of lean-verified-c-compiler

As of 2026-12-23 about 23:45 AEDT, main at `71fbc565b` (#1476, merged
23:40), after merge train 7 (10 PRs, 23:22–23:40). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `90bacbb9` (Lake package `LeanCFrontend`, pin bump
#1477), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`. lean-c-frontend's main is at `489b7527`.

## Milestones

Milestones as in PLAN.md, *Milestones*. Every date is an estimate: each
assumes the current pace on main and rests on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 6–12 Jan |
| 5 | Driver for real builds | in progress | 8–14 Jan |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; #645, its last listed item, closed by #1334) | no open work; exit not yet recorded |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 17–31 Jan, low confidence |
| 9 | Further language slices | in progress | 10–20 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 20 Jan – 3 Feb |
| 11 | Hardening and debug information | in progress | 7–17 Jan |
| 12 | Real code at scale | in progress | static musl profile 14–24 Jan; shared `libc.so` 24 Jan – 7 Feb, low confidence |
| 13 | AArch64 | not staffed | 3–17 Feb, if staffed by about 27 Dec |
| 14 | C function specifications and Lean-toolchain interop | in progress | 10–20 Jan, low confidence |

Basis for each estimate:

- **4.** On main: the first volatile flip (c-2c, #1387) and pointers to
  volatile (#1190(a)-1 and (a)-2, #1462, #1463, #1483); fn-ptr F3c–F3e;
  varargs 1b-ii; arrays of structures PRs 1 and 2 (#1465, #1466). Queued
  for train 8: `va_arg` (varargs PR 2-ii, #1490) and Enums E1a, E1b and
  E2b (#1280, #1332, #1351). Local: varargs PR 3 (`va_copy`), volatile
  iii-2d, #1404 PR 1. E2a, E2c, E3a and E4 have no PR. #1370 tracks the
  volatile flip's completeness limits.
- **5.** Trails milestone 4 by a few days. `-fcommon`, `-fno-common`
  (#1467) and `__DATE__`/`__TIME__` replay (#1468) are on main.
- **6.** No milestone-6 PR is open.
- **8.** Only constant folding is on main (#863). No optimisation PR is
  open.
- **9.** VLA/alloca semantics, the VLA's typed `Block.ty` (#1407), S2a P1
  (#1411) and atomics A1 are on main. No VLA lowering, atomics A2–A8,
  TLS, inline-asm or complex PR is open.
- **10.** Waits on milestone 9's atomics.
- **11.** The `-g` series is on main. No M11 PR is open.
- **12.** MUSL-SH-3 is on main (#1450, #1453, #1457); follow-ups in
  #1454. The shared-`libc.so` statement (Theorem 2D, statement B, #1447)
  is on main, unproved.
- **13.** Not staffed.
- **14.** #240 is proved on main, and #240 and #290 are closed. The
  external-proof mechanism (E1, #1472) is on main. The libc contracts the
  nauty statements need are in progress (`malloc`/`free`, #1489;
  `getchar`, local). #1181, #243, #245 and #238 have no open PR; group
  D's other library-call PRs have no owner.

Targets that are not PLAN.md milestones (estimates, from about 23:45 on
23 Dec). Changed since the 19:45 snapshot: the external-proof mechanism
and the 64-bit dense dreadnaut row are on main; Quake Q5's remaining work
is now R0, R1 and the admission PR. Milestone estimates are unchanged.

| Target | Milestone work it rests on | Estimated |
|---|---|---|
| nauty: an externally proved theorem, at n > 64 | 14 | N1 (definitions, #1481) on ledger 216; N2 (the statements) 30 Dec – 6 Jan; proof early Feb; all low confidence |
| Quake Q5 (structure results in memory) | 4 | 28–30 Dec, low confidence |
| Quake: the `quake` row compiles | 4, 5 | after Q5, Enums and structure assignment; 29 Dec – 3 Jan, low confidence |
| Subobject pointers S2a P4 (design #1037) | none named | no PR open; 24–26 Dec, low confidence |
| #243: lean-cc as Lake's C compiler | 9 (atomics, for `lean.h`) | 20–31 Jan, low confidence |
| #245: symbol visibility, shared objects | 12 (the `-shared` slice) | 24 Jan – 7 Feb, low confidence |

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) was
last deployed at 22:07 on 23 Dec. It is stamped "Generated from results
of 2026-12-23T08:14:03Z · revision afd4ce888", that is 19:14 on 23 Dec,
on main as of #1420. That is older than main: it predates `-fcommon`
(#1467) and train 7. CI on `71fbc565b` is pending; a tracker run on
`cbea5dd95` has been running since 20:34, and another, on `c78397ba9`,
is pending.

On that page, 69 of 126 programs compile and 57 are refused. The three
nauty rows compile; the 64-bit row (#1470) is not on the page yet. The
kinds with the most only-blocker programs:

- atomics: 4 (lean-binarytrees, lean-deriv, lean-rbmap, refcount)
- vla: 3 (bg-fannkuchredux, bg-spectralnorm, pascal)
- fn-ptr: 2 (inih, sentinel)
- aggregates: 2 (embench-depthconv, tagsort)
- enums-abi: 2 (coremark, lights)
- common: 2 (quake, tentative), lifted on main by #1467

The page shows only the first refusing stage of each unit, so lifting one
kind can expose others.

## nauty

Status issue: #1424. The three rows (geng, dreadnaut sparse, dreadnaut
dense) compile on the page, and their output matches gcc's.

- **Theorem.** Kim chose statements here and proofs in another
  repository (ledger 209 a). The statements must cover n > 64: 64-bit set
  words, dynamic `MAXN`, `m = ceil(n/64)` words per row. The proofs
  depend only on lvcc and HexGraphIso. The external-proof mechanism (E1,
  #1472) is on main.
  - N1, the graph definitions and fixtures (`TrackerTheorems/Graphs.lean`),
    is #1481; it waits on ledger 216.
  - N2, the two statements, rests on: P1, the `malloc`/`free` contracts
    (#1489); P2, the `getchar` contract (local, stacked on #1489); P3,
    multi-unit tracker rows (local, review done); and ledger 217
    (committing lean-cc's parse of nauty's fetched sources).
- **The 64-bit tracker row** (`nauty-dreadnaut-dense-w64`, `WORDSIZE` 64,
  dynamic `MAXN`) is on main (#1470), with follow-ups in #1471. It
  compiles, links and matches gcc at every level, on graphs with 121
  vertices so that `m = 2`.

## Quake

- **Q7, `-fcommon` (#1077):** on main (#1119 … #1468). #1446 holds the
  remaining test obligations. The page predates it, so it still shows
  `quake` as refused by `-fcommon`.
- **Q5, structure results in memory.** The C chain, C1b-ii and the 2c
  chain (#1473–#1476) are on main; #1445 is closed, superseded by #1475.
  Next: R0, a temporary entry parameter (local, review done); R1, removing
  the hidden structure-return slot (ledger 214 B, local); then the PR that
  admits structure results. Estimate 28–30 Dec, low confidence.
- **The remaining blockers** of the `quake` row after Q5 are Enums
  (`qboolean` parameters) and structure assignment. It needs no varargs
  work. Arrays of structures PRs 1 and 2 are on main (#1465, #1466).
- **Enums:** #1280 → #1332 → #1351 (ledger 213 a), queued for train 8;
  being re-merged after a conflict with #1483.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

## Work in flight

- **Queued for train 8:**
  - #1489: `malloc` and `free` contracts (nauty P1);
  - #1490: `va_arg` (varargs PR 2-ii);
  - #1481: nauty N1, the graph vocabulary; waits on ledger 216;
  - Enums #1280 → #1332 → #1351: being re-merged after a conflict with
    #1483.
- **Local, not yet PRs:**
  - nauty: P2 (`getchar` contract, stacked on #1489); P3 (multi-unit
    tracker rows, review done); N2 (waits on ledger 217);
  - #1404 PR 1 (refusing calls through foreign prototypes fixed at the
    first call): review done, final gate;
  - Quake: R0 (review done), then R1, then the structure-result admission
    PR (see *Quake*);
  - varargs PR 3 (`va_copy`; closes #975);
  - volatile iii-2d;
  - the next lean-c-frontend re-pin, to `9cd0dd83` (lean-c-frontend#572).
- **Also open:** #1238 → #1315 (#1207); #1142 (DOC); #1086 (until union
  PR B); #1196, #1316 and #1325 (drafts); #1055 (draft); #709 and #712
  (plan drafts).

**Hosted CI.** Main runs only the essentials (#1265). The run on
`71fbc565b` is pending. The full suite runs in the local gate before
each merge.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the gap where lean-cc is less defined
than C17 for unsequenced accesses through union pointers that the
environment hands over).

## Issues of interest

- **#290** (from verified_extern): closed. `CImplements.toImage` (#240,
  closed) is proved on main: `compile_toImage` (#1419) and
  `compile_toImageFrom` (#1421).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `90bacbb9` (#1477, the `__LINE__` fix of
  lean-c-frontend#569); its main is at `489b7527`. The next re-pin, to
  `9cd0dd83` (lean-c-frontend#572, `__LINE__` after a skipped
  `#include`), is local.
- **#1181** (from lean-c-ffi-proofs): open, no PR. It asks for
  `CImplementsFrom.topLevel_entry`.
- **#243** (lean-cc as Lake's C compiler): open. Its exit is a pinned
  third-party Lake package, which needs `lean.h`, so it comes after
  milestone 9's atomics.
- **#245** (symbol visibility): open. Hidden definitions in executables
  are on main; the shared-object variant comes with the `-shared` slice.
- **#36** (environment activity between top-level calls): open.
- **#238** (contract libraries): open, no PR.
- **#859** (function addresses in non-PIE builds): open.
- **#987** (an environment object declared only with an enumerated type
  has an unconstrained block size): open. Enums E1b (#1332) fixes it.
- **#975** (`va_copy` of a list whose `gp_offset` is indeterminate):
  open; varargs PR 3 closes it.
- **#1077** (Q7 PR 4): open; #1446 holds its remaining tests.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1242** (varargs 1b): open. `va_arg` is #1490.
- **#1370** (completeness limits of the first volatile flip): open.
- **#1404** (an untyped external binding fixes nested prototypes at the
  first call; less defined): open; PR 1 is local, in its final gate.
- **#1454** (MUSL-SH-3 follow-ups): open.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.
- **Filed on 23 Dec:**
  - #1478: classify an environment placement failure as an environment
    fault, dropping `NoEnvPlaceUB` (ledger 214 A);
  - #1479: Quake Q5 2c-ii-b's return-window fixtures;
  - #1480: zero-size environment blocks, so `malloc(0)` can return a
    unique non-null pointer;
  - #1482: record `__has_include` lookups in the AST record;
  - #1485: a returned pointer can take a neighbouring object's
    provenance, and `free` does not commit an ambiguous pointer's choice;
  - #1486: the tracker worlds' `LibFits` checks only some library calls;
  - #1487: three drv-flex mutation IDs registered twice;
  - #1488: `bench/fetch.sh` ignores `find`'s exit status;
  - #1491: `va_arg`'s undefined reading of a list another function wrote
    should need every reading to fail;
  - #1492: pre-existing items found while reviewing #1490.

## Open decisions for Kim

- **216:** approve the nauty theorem's graph vocabulary,
  `TrackerTheorems/Graphs.lean`, in #1481.
- **217:** whether the repository may commit lean-cc's parse of nauty's
  fetched source files, which the nauty statement needs.
- Merging this STATUS.md PR.
