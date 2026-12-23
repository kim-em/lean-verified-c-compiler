# Status of lean-verified-c-compiler

As of 24 Dec about 08:40 AEDT, main at `0f5a22691` (#1496, merged 08:17
on 24 Dec), after merge train 8 (nine PRs, 07:58–08:17). All times are
AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `9cd0dd83` (Lake package `LeanCFrontend`, #1497),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `3e8cb26e`; a re-pin to it is next, with no PR
yet.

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

- **4.** On main: the first volatile flip (c-2c) and pointers to
  volatile; fn-ptr F3c–F3e; varargs 1b-ii; arrays of structures PRs 1
  and 2 (#1465, #1466); Enums E1a, E1b and E2b (#1280, #1332, #1351);
  the #1404 interim refusal (#1496); Quake R0 (#1500). Open: `va_arg`
  (#1490) and `va_copy` (#1502), being ported onto the Enums spec;
  volatile iii-2d-1 (#1508); #1404 PR 2 (#1510); Quake R1 (#1504).
  Enums E2a and E2c are local, with no PR yet; Enums E3-i (enum types in
  the frontend intake) is in progress, with a design estimate of 4–5
  days; volatile iii-2d-1b is in progress. E4 has no PR. #1370 tracks
  the volatile flip's completeness limits.
- **5.** Trails milestone 4 by a few days. `-fcommon`, `-fno-common`
  and `__DATE__`/`__TIME__` replay are on main.
- **6.** No milestone-6 PR is open.
- **8.** Only constant folding is on main (#863). No optimisation PR is
  open.
- **9.** VLA/alloca semantics, the VLA's typed `Block.ty`, S2a P1 and
  atomics A1 are on main. No VLA lowering, atomics A2–A8, TLS,
  inline-asm or complex PR is open.
- **10.** Waits on milestone 9's atomics.
- **11.** The `-g` series is on main. No M11 PR is open.
- **12.** MUSL-SH-3 is on main; follow-ups in #1454. The shared-`libc.so`
  statement (Theorem 2D, statement B) is on main, unproved.
- **13.** Not staffed.
- **14.** #240 is proved on main, and #240 and #290 are closed. The
  external-proof mechanism (E1), the `malloc`/`free` contracts (#1489),
  the `getchar` contract (#1494) and multi-unit tracker rows (#1495) are
  on main. Open: general tracker rows (#1509). #1181, #243, #245 and
  #238 have no open PR.

Targets that are not PLAN.md milestones. Changed since the 04:05
snapshot: the S2a P4 estimate is withdrawn, as its window has begun with
no PR open and no work on it in flight. The others are unchanged.

| Target | Milestone work it rests on | Estimated |
|---|---|---|
| nauty: an externally proved theorem, at n > 64 | 14 | N1 (#1481) on ledger 216; N2 (the statements) on ledger 217, 30 Dec – 6 Jan; proof early Feb; all low confidence |
| Quake Q5 (structure results in memory) | 4 | 28–30 Dec, low confidence |
| Quake: the `quake` row compiles | 4, 5, and the provenance and d72-unions kinds | not estimated |
| Subobject pointers S2a P4 (design #1037) | none named | not estimated; no PR open |
| #243: lean-cc as Lake's C compiler | 9 (atomics, for `lean.h`) | 20–31 Jan, low confidence |
| #245: symbol visibility, shared objects | 12 (the `-shared` slice) | 24 Jan – 7 Feb, low confidence |

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) was
last deployed at 06:08 on 24 Dec. It is stamped "Generated from results
of 2026-12-23T15:56:53Z · revision 71fbc565b", that is 02:56 on 24 Dec,
on main as of #1476, before train 8, so it is nine PRs behind main and
shows none of train 8.

On that page, 70 of 128 programs compile, 57 are refused and one is
"link failed" (letter tally, `-fcommon`). The four nauty rows compile,
the 64-bit row among them. The kinds with the most only-blocker programs:

- atomics: 4 (lean-binarytrees, lean-deriv, lean-rbmap, refcount)
- vla: 3 (bg-fannkuchredux, bg-spectralnorm, pascal)
- fn-ptr: 2 (inih, sentinel)
- aggregates: 2 (embench-depthconv, tagsort)
- enums-abi: 2 (coremark, lights)

The page shows only the first refusing stage of each unit, so lifting one
kind can expose others.

## nauty

Status issue: #1424. The four rows (geng, dreadnaut sparse, dreadnaut
dense, and dense with `WORDSIZE` 64) compile on the page.

- **Theorem.** Statements here, proofs in another repository (ledger
  209 a), covering n > 64. The external-proof mechanism is on main.
  - N1, the graph definitions (#1481), waits on ledger 216; it
    conflicts with main.
  - N1.5, the general theorem row kind: #1509.
  - N2, the canonical-form statements: drafted; waits on ledger 217.
    The re-pin of lean-c-frontend to `3e8cb26e` is next.
  - `malloc`/`free` (#1489), `getchar` (#1494) and multi-unit tracker
    rows (#1495) are on main; `__has_include` lookups (#1482) are #1505.
- **The 64-bit row** has follow-ups in #1471.

## Quake

- **Q7, `-fcommon`:** on main; #1446 holds #1077's remaining test
  obligations. The page now shows `quake` past the driver.
- **Q5, structure results in memory.** R0, a temporary entry
  parameter in Lc and Cfg, is on main (#1500). Next: R1 (#1504), whose
  owner is resolving its conflicts with main; then the PR that admits
  structure results. Estimate 28–30 Dec, low confidence.
- **The `quake` row** is refused on the page by six kinds: abi-domain,
  fn-ptr, aggregates, enums-abi, provenance (`slice.pun`) and d72-unions
  (`slice.union-addr`). Q5, Enums and structure assignment address the
  first four. For the last two, a `slice.pun` PR and a
  `slice.union-addr` PR (UA1′) are local, past review and in their
  gates, with no PR yet; #435 and #455 remain open.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

## Work in flight

- **Train 9 candidates:**
  - #1508 (volatile iii-2d-1);
  - #1509 (nauty N1.5, general tracker rows);
  - #1505 (#1482, `__has_include` lookups);
  - #1510 (#1404 PR 2, foreign prototypes);
  - #1504 (Quake R1), its owner resolving conflicts with main;
  - #1490 (`va_arg`) → #1502 (`va_copy`, closes #975), their owner
    porting them onto the Enums spec.
- **Past review, PR not yet open:** Quake `slice.union-addr` UA1′ and
  `slice.pun` (both in their gates); Enums E2a (enum object accesses,
  gated) and E2c (enum parameters, in its gate, stacked on E2a).
- **In progress:** Enums E3-i (enum types in the frontend intake), proof
  repair; volatile iii-2d-1b (parameters); the nauty re-pin of
  lean-c-frontend to `3e8cb26e`.
- **Waiting on Kim:** #1481 (ledger 216); nauty N2 (ledger 217).
- **Also open:** #1238 → #1315 (#1207); #1142 (DOC); #1086 (until union
  PR B); #1196, #1316 and #1325 (drafts); #1055 (draft); #709 and #712
  (plan drafts).

**Hosted CI.** Main runs only the essentials (#1265). CI on `71fbc565b`
passed; CI on `0f5a22691` is running. The full suite runs in the local
gate before each merge.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the gap where lean-cc is less defined
than C17 for unsequenced accesses through union pointers that the
environment hands over).

## Issues of interest

- **#290** (from verified_extern): closed. `CImplements.toImage` (#240,
  closed) is proved on main.
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `9cd0dd83` (#1497; lean-c-frontend#572,
  `__LINE__` after a skipped `#include`). The next re-pin, to
  `3e8cb26e`, has no PR yet.
- **#1181** (from lean-c-ffi-proofs): open, no PR. It asks for
  `CImplementsFrom.topLevel_entry`.
- **#243** (lean-cc as Lake's C compiler): open; comes after milestone
  9's atomics, for `lean.h`.
- **#245** (symbol visibility): open; the shared-object variant comes
  with the `-shared` slice.
- **#36** (environment activity between top-level calls): open.
- **#238** (contract libraries): open, no PR.
- **#859** (function addresses in non-PIE builds): open.
- **#987** (an environment object declared only with an enumerated type
  has an unconstrained block size): open; Enums E1b (#1332), now on
  main, addresses it, and the issue has not been closed.
- **#975** (`va_copy` of a list whose `gp_offset` is indeterminate):
  open; varargs PR 3 (#1502) closes it.
- **#1077** (Q7 PR 4): open; #1446 holds its remaining tests.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1242** (varargs 1b): open; `va_arg` is #1490.
- **#1370** (completeness limits of the first volatile flip): open.
- **#1404** (an untyped external binding fixes nested prototypes at the
  first call; less defined): closed by the interim refusal (#1496);
  PR 2 is #1510, with follow-ups in #1511.
- **#1454** (MUSL-SH-3 follow-ups): open.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.
- **Filed on 23 Dec**, all open:
  - #1478: classify an environment placement failure as an environment
    fault, dropping `NoEnvPlaceUB`;
  - #1479: Quake Q5 2c-ii-b's return-window fixtures;
  - #1480: zero-size environment blocks, so `malloc(0)` can return a
    unique non-null pointer;
  - #1482: record `__has_include` and `__has_include_next` lookups in
    the AST record; #1505;
  - #1485: a returned pointer can take a neighbouring object's
    provenance, and `free` does not commit an ambiguous pointer's choice;
  - #1486: the tracker worlds' `LibFits` checks only some library calls;
  - #1487: three drv-flex mutation IDs registered twice;
  - #1488: `bench/fetch.sh` ignores `find`'s exit status;
  - #1491: `va_arg`'s undefined reading of a list another function wrote
    should need every reading to fail;
  - #1492: pre-existing items found while reviewing #1490;
  - #1498: `Step.initZero` zeroes an omitted member with a volatile
    field with no event (blocks composite volatility);
  - #1499: the check-axioms cross-check of `scripts/main-unproved.txt`
    matches on names only;
  - #1503: varargs PR 3 (`va_copy`) follow-ups;
  - #1506: one-past pointers of distinct subobjects compare equal
    (C17 6.5.9p6);
  - #1507: foreign private unions: distinct union members conflict
    through pointers (see #1097);
  - #1511: #1404 PR 2 follow-ups;
  - #1512: a volatile mutation recipe names a test that cannot detect
    it;
  - #1513: an aggregate load's footprint conflicts spuriously with a
    union-member writer (a refusal, pre-existing);
  - #1514: eight `Slice.lean` mutants not killed on main.

## Open decisions for Kim

- 216
- 217
- 218 (this PR)
