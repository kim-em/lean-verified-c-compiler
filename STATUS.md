# Status of lean-verified-c-compiler

As of 2026-12-23 about 19:45 AEDT, main at `674145360` (#1468, merged
18:35), after merge train 6 (25 PRs, 17:01–18:35). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`. lean-c-frontend's main is at `020ab8f0`.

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

- **4.** On main: the first volatile flip (c-2c, #1387) and its
  unconditional non-vacuity instance (#1464); pointers to volatile
  (#1190(a)-1, #1462 and #1463); fn-ptr F3c–F3e; varargs 1b-ii; arrays of
  structures PRs 1 and 2 (#1465, #1466). In train 7: #1190(a)-2, `va_arg`
  (varargs PR 2) and Enums E1a, E1b and E2b (#1280, #1332, #1351). E2a,
  E2c, E3a and E4 have no PR. #1370 tracks the volatile flip's
  completeness limits.
- **5.** Trails milestone 4 by a few days. `-fcommon` and `-fno-common`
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
  #1454. The shared-`libc.so` statement (Theorem 2D, #1447), restated
  over Q7's `srcAt` and approved by Kim (ledger 212 a), is in train 7,
  unproved.
- **13.** Not staffed.
- **14.** #240 is proved on main, and #240 and #290 are closed. #1181,
  #243, #245 and #238 have no open PR. The external-proof mechanism is
  #1472. The libc contracts the nauty statements need (`malloc`,
  `fprintf` to `stderr`, `exit`) are now staffed; group D's library-call
  PRs have no owner.

Targets that are not PLAN.md milestones (estimates, from about 19:45 on
23 Dec). Changed since the 18:45 snapshot: the nauty statements, from 26–28
Dec, because N2 now waits on libc contracts and multi-unit tracker
tooling; the nauty proof follows them. Milestone estimates are unchanged.

| Target | Milestone work it rests on | Estimated |
|---|---|---|
| nauty: an externally proved theorem, at n > 64 | 14 | mechanism (#1472) 24–25 Dec; N1 (definitions) 24 Dec; N2 (the statements) 30 Dec – 6 Jan; proof early Feb; all low confidence |
| nauty: the 64-bit dense dreadnaut tracker row | none | 24 Dec (#1470) |
| Quake Q5 (structure results in memory) | 4 | 28–30 Dec, low confidence |
| Quake: the `quake` row compiles | 4, 5 | after Q5 and Enums; 29 Dec – 3 Jan, low confidence |
| Subobject pointers S2a P4 (design #1037) | none named | 24–26 Dec |
| #243: lean-cc as Lake's C compiler | 9 (atomics, for `lean.h`) | 20–31 Jan, low confidence |
| #245: symbol visibility, shared objects | 12 (the `-shared` slice) | 24 Jan – 7 Feb, low confidence |

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-23T05:36:56Z · revision
77e645acc", that is 16:36 on 23 Dec, on main as of #1452. That is older
than main: it predates train 6. CI on `674145360` passed (19:31); a
tracker run on it has been running since 18:47, and another is pending.

On that page, 69 of 126 programs compile and 57 are refused. The three
nauty rows compile. The kinds with the most only-blocker programs:

- atomics: 4 (lean-binarytrees, lean-deriv, lean-rbmap, refcount)
- vla: 3 (bg-fannkuchredux, bg-spectralnorm, pascal)
- fn-ptr: 2 (inih, sentinel)
- aggregates: 2 (embench-depthconv, tagsort)
- enums-abi: 2 (coremark, lights)
- common: 2 (quake, tentative), lifted on main by train 6

The page shows only the first refusing stage of each unit, so lifting one
kind can expose others.

## nauty

Status issue: #1424. The three rows (geng, dreadnaut sparse, dreadnaut
dense) compile on the page, and their output matches gcc's.

- **Theorem.** Kim chose statements here and proofs in another
  repository (ledger 209 a). The statements must cover n > 64: 64-bit set
  words, dynamic `MAXN`, `m = ceil(n/64)` words per row. The proofs
  depend only on lvcc and HexGraphIso. The external-proof mechanism (E1)
  is #1472. The statements come in two parts: N1, the graph definitions
  and fixtures (`TrackerTheorems/Graphs.lean`), is local and gating; N2,
  the two statements, waits on libc contracts (`malloc`, `fprintf` to
  `stderr`, `exit`, possibly the call-in caller) and multi-unit tracker
  tooling, owned by the same agent.
- **A 64-bit tracker row** (`nauty-dreadnaut-dense-w64`, `WORDSIZE` 64,
  dynamic `MAXN`) is #1470, with follow-ups in #1471. It compiles, links
  and matches gcc at every level, on graphs with 121 vertices so that
  `m = 2`.

## Quake

- **Q7, `-fcommon` (#1077):** on main (train 6, #1119 … #1468). #1446
  holds the remaining test obligations. The page still shows `quake` as
  refused by `-fcommon`.
- **Q5, structure results in memory.** The C chain and C1b-ii are on
  main. The 2c chain is local: 2c-i and 2c-ii-a have train 6 merged in,
  2c-ii-0's Codex round 2 is its stop round, and 2c-ii-b is next. #1445
  (draft) is being redesigned. Then 3, the call-site temporaries (C2-int)
  and PR 4. Estimate 28–30 Dec, low confidence.
- **Arrays of structures:** PRs 1 and 2 are on main (#1465, #1466); PR 2
  covers `r_aclip.c` and `r_draw.c`.
- **Enums:** #1280 → #1332 → #1351, ported onto main; their gate waits on
  ledger 213.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

## Work in flight

- **Train 7, being gathered:**
  - #1447 (Theorem 2D statement, approved), with the digest follow-ups,
    including the c17-173 widening: ready;
  - #1190(a)-2 (pointers to volatile, part 2): local; gated except for
    the area tests, which are running;
  - the fix for main's stale `tests/area-lines.json` digest: local,
    gated;
  - Enums #1280 → #1332 → #1351: ported; the gate waits on ledger 213.
- **Varargs PR 2 (`va_arg`, ledger 211 a):** local; mutants, then a main
  merge, then Codex round 3.
- **lean-c-frontend re-pin to `90bacbb9`** (lean-c-frontend#569, the
  `__LINE__` fix; its CI passes): local; tracker comparison, then the
  gate.
- **Quake Q5 2c chain:** local (see *Quake*).
- **External-proof mechanism E1:** #1472.
- **nauty statements:** N1 local, gating; N2 waits on its prerequisites.
- **64-bit nauty tracker row:** #1470.
- **Also open:** #1445 (draft); #1238 → #1315 (#1207); #1142 (DOC);
  #1086 (until union PR B); #1196, #1316 and #1325 (drafts); #1055
  (draft; Q7 PR 5 landed as #1467); #709 and #712 (plan drafts).

**Hosted CI.** Main runs only the essentials (#1265). The run on
`674145360` passed. The full suite runs in the local gate before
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
  main pins lean-c-frontend `d4fe3bf7`; its main is at `020ab8f0`. The
  re-pin to `90bacbb9` is local, before its gate.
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
- **#1077** (Q7 PR 4): open; #1446 holds its remaining tests.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1242** (varargs 1b): open. `va_arg` is varargs PR 2.
- **#1370** (completeness limits of the first volatile flip): open.
- **#1454** (MUSL-SH-3 follow-ups): open.
- **#1404** (an untyped external binding fixes nested prototypes at the
  first call; less defined): open; in ledger 214.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.

## Open decisions for Kim

- **213:** approve two token insertions in `Correctness.lean` that pass
  the enum table to `C.objSize` in Q7's commons statement, so a common
  of enumerated type gets its compatible integer type's size. The Enums
  PRs wait on it.
- **214:** the daily guarantee digest, four blocks: the `ImageGuarantee`
  premise, the hidden slot of a structure returned in memory, a
  less-defined corner of `va_arg`, and foreign prototypes fixed at the
  first call (#1404).
- **215:** merging this STATUS.md PR.
