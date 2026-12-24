# Status of lean-verified-c-compiler

As of 24 Dec about 13:05 AEDT, main at `93747f1bc` (#1519, merged 12:57
on 24 Dec), after merge train 10 (five PRs, 12:50–12:57). All times are
AEDT.

## Landed since the last snapshot

- **Train 8** (nine PRs, 24 Dec 07:58–08:17): the lean-c-frontend pin
  to `9cd0dd83` (#1497); the `malloc`/`free` contracts (#1489); the
  `getchar` contract (#1494); Enums E1a (#1280), E1b (#1332, closing
  #987) and E2b (#1351); multi-unit tracker rows (#1495); Quake Q5 R0
  (#1500); the #1404 interim refusal (#1496, closing #1404).
- **Train 9** (four PRs, 24 Dec 10:28–10:34): `__has_include`,
  `__has_include_next` and `__has_embed` lookups in the AST record
  (#1505, closing #1482); general tracker rows, nauty N1.5 (#1509);
  #1404 PR 2, each call re-choosing the external definition (#1510);
  volatile iii-2d-1, volatile automatic objects' initialisation (#1508).
- **Train 10** (five PRs, 24 Dec 12:50–12:57): the lean-c-frontend pin
  to `3e8cb26e` (#1521, fixing lean-c-frontend#594 and #595); Quake Q5
  R1, the result pointer as call metadata (#1504); Enums E2a, accesses
  of the enumerated types (#1515); the `slice.pun` read lift (#1517);
  UA1′, opaque accesses for `slice.union-addr` (#1519).

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main has since moved to `f6fd06b9`; no re-pin PR is
open.

## Milestones

Milestones as in PLAN.md, *Milestones*. Every date is an estimate: each
assumes the current pace on main (about one merge train every few hours,
with Kim's reviews of trusted PRs keeping up) and rests on the work in
flight below. Trains 9 and 10 kept that pace, so no date moved since the
08:40 snapshot.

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

- **4.** On main: the first volatile flip (c-2c), pointers to volatile
  and volatile iii-2d-1 (#1508); fn-ptr F3c–F3e; varargs 1b-ii; arrays
  of structures PRs 1 and 2 (#1465, #1466); Enums E1a, E1b, E2a and E2b
  (#1280, #1332, #1515, #1351); #1404 PRs 1 and 2 (#1496, #1510); Quake
  R0 and R1 (#1500, #1504). Open: Enums E2c (#1522), train 11; `va_arg`
  (#1490) and `va_copy` (#1502), being brought up to date with main for
  train 12. Being prepared, with no PR yet: Quake PR 4a and volatile
  iii-2d-1b (both for train 12); Enums E3-i (enum types in the frontend
  intake, design estimate 4–5 days) and E4 (structure copies with enum
  members); the varargs any-reading rule (#1491). #1370 tracks
  the volatile flip's completeness limits. The 6–12 Jan window assumes
  E3-i lands by about 30 Dec and E4 soon after.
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
  the `getchar` contract (#1494), multi-unit tracker rows (#1495) and
  general tracker rows (#1509) are on main. #1181, #243, #245 and #238
  have no open PR. The date assumes the nauty statements (N1, N2) are
  approved by about 30 Dec.

Targets that are not PLAN.md milestones. Unchanged since the 08:40
snapshot.

| Target | Milestone work it rests on | Estimated |
|---|---|---|
| nauty: an externally proved theorem, at n > 64 | 14 | N1 (#1481) on ledger 216; N2 (the statements) on ledger 217, 30 Dec – 6 Jan; proof early Feb; all low confidence |
| Quake Q5 (structure results in memory) | 4 | 28–30 Dec, low confidence; assumes PR 4a is open by about 26 Dec |
| Quake: the `quake` row compiles | 4, 5, and the provenance and d72-unions kinds | not estimated |
| Subobject pointers S2a P4 (design #1037) | none named | not estimated; no PR open |
| #243: lean-cc as Lake's C compiler | 9 (atomics, for `lean.h`) | 20–31 Jan, low confidence |
| #245: symbol visibility, shared objects | 12 (the `-shared` slice) | 24 Jan – 7 Feb, low confidence |

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) was
last deployed at 11:02 on 24 Dec. It is stamped "Generated from results
of 2026-12-23T21:33:29Z · revision fc1fa8a04", that is 08:33 on 24 Dec,
on main as of #1497, the first PR of train 8. It is 17 PRs behind main:
it shows none of train 8 after the pin, and none of trains 9 and 10. A
tracker run for `6a3dc32ba` is pending; those for train 10's merges were
skipped.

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
  - N1.5, the general theorem row kind, is on main (#1509).
  - N2, the canonical-form statements: drafted; waits on ledger 217.
    The lean-c-frontend re-pin it needed (#1521) is on main.
  - `malloc`/`free` (#1489), `getchar` (#1494), multi-unit tracker rows
    (#1495) and `__has_include` lookups (#1505) are on main.
- **The 64-bit row** has follow-ups in #1471.

## Quake

- **Q7, `-fcommon`:** on main; #1446 holds #1077's remaining test
  obligations. The page now shows `quake` past the driver.
- **Q5, structure results in memory.** R0, a temporary entry
  parameter in Lc and Cfg, is on main (#1500), and so is R1, which
  removes the hidden result slot (#1504). Next: PR 4a, which admits
  structure results in memory, being prepared. Estimate 28–30 Dec, low
  confidence.
- **The `quake` row** is refused on the page by six kinds: abi-domain,
  fn-ptr, aggregates, enums-abi, provenance (`slice.pun`) and d72-unions
  (`slice.union-addr`). Q5, Enums and structure assignment address the
  first four. For the last two: the `slice.pun` read lift (#1517,
  follow-up #1518) and UA1′ for `slice.union-addr` (#1519, follow-up
  #1520) are on main. UA1′ changes the semantics only; the refusal stays
  until UA2′, which is being prepared, followed by #1086. #435 and #455
  remain open. The page predates both PRs.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

## Work in flight

- **Train 11:** #1522 alone (Enums E2c, enum parameters; follow-up
  #1523). Its base is still E2a's merged branch, and GitHub reports it
  as conflicting with main.
- **Train 12 candidates:**
  - #1490 (`va_arg`) → #1502 (`va_copy`, closes #975), which conflict
    with trains 9 and 10; their owner is bringing them up to date with
    main;
  - volatile iii-2d-1b (parameters), no PR yet;
  - Quake PR 4a (structure results in memory), no PR yet.
- **Being prepared, no PR yet:**
  - Enums E3-i (enum types in the frontend intake) and E4 (structure
    copies with enum members);
  - varargs #1491 (the any-reading rule for `va_arg`);
  - union UA2′, then #1086.
- **nauty:** N1 (#1481) waits on ledger 216; N2 (the statements) waits
  on ledger 217.
- **Also open:** #1238 → #1315 (#1207); #1142 (DOC); #1086 (after
  UA2′); #1196, #1316 and #1325 (drafts); #1055 (draft); #709 and #712
  (plan drafts).

**Hosted CI.** Main runs only the essentials (#1265). CI on `6a3dc32ba`
passed; on train 10, CI on `ddfda73e3` is running and on `93747f1bc` is
pending; the runs on the three between were cancelled. The full suite
runs in the local gate before each merge.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the gap where lean-cc is less defined
than C17 for unsequenced accesses through union pointers that the
environment hands over).

## Issues of interest

- **#290** (from verified_extern): closed. `CImplements.toImage` (#240,
  closed) is proved on main.
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `3e8cb26e` (#1521, with lean-c-frontend#594
  and #595 fixed). lean-c-frontend's main is at `f6fd06b9`; no re-pin
  PR is open.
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
  has an unconstrained block size): closed by Enums E1b (#1332).
- **#975** (`va_copy` of a list whose `gp_offset` is indeterminate):
  open; varargs PR 3 (#1502) closes it.
- **#1077** (Q7 PR 4): open; #1446 holds its remaining tests.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1242** (varargs 1b): open; `va_arg` is #1490.
- **#1370** (completeness limits of the first volatile flip): open.
- **#1404** (an untyped external binding fixes nested prototypes at the
  first call; less defined): closed by the interim refusal (#1496); PR 2
  (#1510) is on main, with follow-ups in #1511.
- **#1454** (MUSL-SH-3 follow-ups): open.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.
- **#1482** (`__has_include` lookups in the AST record): closed by
  #1505.
- **Filed on 23 and 24 Dec**, all open:
  - #1478: classify an environment placement failure as an environment
    fault, dropping `NoEnvPlaceUB`;
  - #1479: Quake Q5 2c-ii-b's return-window fixtures;
  - #1480: zero-size environment blocks, so `malloc(0)` can return a
    unique non-null pointer;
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
  - #1514: eight `Slice.lean` mutants not killed on main;
  - #1516: Enums E2a (#1515) follow-ups, test depth;
  - #1518: `slice.pun` read lift (#1517) follow-ups, completeness;
  - #1520: UA1′ (#1519) follow-ups, opacity test gaps;
  - #1523: Enums E2c (#1522) follow-ups, parameter test depth.

## Open decisions for Kim

- 216
- 217
- 218 (this PR)
