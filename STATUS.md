# Status of lean-verified-c-compiler

As of 25 Dec about 11:55 AEDT, main at `12ca6fb36` (#1598, merged 11:54
on 25 Dec), after merge train 19. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `3716db5e`; no re-pin PR is open.

## Where the project stands

- **nauty.** The canonical-labelling statements are on main
  (`TrackerTheorems/NautyCanonIO/Canon.lean`). They are built with
  `WORDSIZE=64` and no `MAXN`, so nauty sizes its arrays at run time and
  graphs with more than 64 vertices are in scope (ledger 209). `theorem_of` now attaches rows of several
  units (#1575), so the nauty rows can carry their theorem cell. The live
  page has no cell for them yet. nauty's worlds use the plain hosted
  start-up, and its units an aborting RNG stub in place of `naurng.c`
  (#1598). The theorem is not yet proved; its proofs
  go in a separate repository (ledger 209 a).
- **Quake.** Calls that return a structure in memory, both internal
  (C2-int) and external (C2-ext), are in the C semantics. The `Lc` IR and
  the lowering have the allocating call (C2-low-1a, #1592), still refused
  by the pipeline. C2 F1 (#1606), the exposeFrags removal, C2-low-1b,
  C2-low-2 and C2-slice are left.
- **Atomics (M9).** A2, A3, A5-1, A5-2 and A5-1b are on main. A5-1c is in
  three parts, and A5-3, A5-4 and A6 (admission) come after them.
- **VLA (M9).** 2a, 4a-iii, 2b-p-0, 2b-i, `boundObjOk` and 2b-p-1 are on
  main; 2b-p-2a and 2b-p-2b are in progress.
- **Optimisation (M8).** B3 is complete. For M3, slot promotion, SSA
  construction (M3-a) and the checker (M3-b) are on main, proved and not
  enabled. M3-c (selection, the pass, then enablement) is next.
- **Volatile (M4).** iii-2d-2a to 2c are on main. iii-2d-2d, the entry
  simulation, is next, and the third flip comes after it.
- **Enums (M4).** E3-i, E4 and E3-ii (#1597) are on main. E3b, wide
  enums (#845), is next.
- Milestones 6 (its exit record), 11 and 13 have no one on them.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Item | State | Estimated completion (AEDT) |
|---|---|---|
| M4 language slices, and the `quake` row compiling | C2-int, C2-ext and C2-low-1a on main (#1544, #1568, #1592); C2 F1 (#1606) a train 20 candidate; then the exposeFrags removal, C2-low-1b, C2-low-2 and C2-slice | about 4 Jan, low confidence |
| nauty tracker theorem cell (statements on main) | `theorem_of` for several units on main (#1575); the page has not picked it up | about 26 Dec |
| M9 atomics | A5-1, A5-2 and A5-1b on main (#1545, #1553, #1588); A5-1c-i (#1604) a train 20 candidate; A5-1c-ii in progress | about 8 Jan |
| M9 VLA | `boundObjOk` and 2b-p-1 on main (#1587, #1595); 2b-p-2a (#1601) a train 20 candidate; 2b-p-2b in progress; 2b-p-3 (#1584) after | about 5 Jan |
| M8 optimisation | M3-a and M3-b on main (#1574, #1590); M3-c-1 (#1608) a train 20 candidate; M3-c-2 in progress; M3-c-3 enables | about 10 Jan |
| M4 volatile iii-2d | 2b-2 and 2c on main (#1581, #1583); 2d waits for the goto-seek trusted PR, not yet opened | about 28 Dec |
| M4 enums E3b | E3-ii on main (#1597, closing #1541); E3b, wide enums (#845), a train 20 candidate, not yet opened | about 27 Dec, low confidence |
| M6 PIC, the exit record | #645, its last listed item, closed by #1334; exit not recorded | not staffed |
| M11 hardening and debug information | `-g` series on main; no PR | not staffed |
| M13 AArch64 | no PR | not staffed |

Changes since the last snapshot:

- **Quake.** 3 Jan becomes 4 Jan. C2-ext and C2-low-1a landed, but the
  chain grew by three PRs: F1, the exposeFrags removal (which waits for
  #1606) and C2-low-2, which lifts `Lc.Ok`'s interim refusal.
- **Enums.** E3-ii landed on 25 Dec (estimated 27 Dec), so the row now
  tracks E3b. Its date keeps E3-ii's old one, with low confidence,
  because E3b has no PR yet.
- **nauty, atomics, VLA, optimisation and volatile.** Unchanged. Trains
  17 to 19 landed what each row expected (#1575; A5-1, A5-2 and A5-1b;
  `boundObjOk` and 2b-p-1; M3-a and M3-b; iii-2d-2b-2 and 2c). Atomics gained
  A5-1c's three parts, and volatile's 2d now waits for a trusted PR that
  is not open yet, so neither row moved earlier.

Notes on the estimates:

- **Quake.** On the live page the `quake` row is still refused by three
  kinds: fn-ptr, aggregates and enums-abi. The page predates trains 18
  and 19 and most of train 17. It shows only each unit's first refusing stage, so
  lifting one kind can expose others; hence the low confidence.
- **nauty.** The date is for the page cell. The proofs are dated
  separately.
- **Milestones not in the table.** M1, M2, M3 and M7 are done. M5
  trails M4 by a few days. M10 waits on M9's atomics. M12 (musl; shared
  `libc.so` statement on main, unproved) and M14 (the tracker theorems
  and C function specifications) are unchanged since the last snapshot.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-24T21:22:21Z · revision
11c5c86c4", that is 08:22 on 25 Dec, on main as of #1568, the first PR
of train 17. It shows none of the rest of train 17 or of trains 18 and
19, including #1575, so the nauty rows have no theorem cell yet. A
tracker run on `4438b808f` (train 18) has been running since 09:56; the
runs for train 19 were skipped.

On that page, 76 of 134 programs compile, 57 are refused and one is
counted as other. The kinds that are the only blocker of the most
programs are enums-abi (4: bcon-des, coremark, jsmn, lights), atomics (4)
and vla (3).

## Work in flight

Open PRs and local work, with heads at about 11:50:

- **Train 19,** merged 11:45 to 11:54 on 25 Dec: the union-member
  pointer equality gap documented (#1594); the separate-link delivery
  test removes its FIFO (#1593); VLA 2b-p-1 (#1595); enums E3-ii (#1597);
  and nauty's plain hosted start-up profile and aborting RNG stub
  (#1598).
- **Train 20 candidates:**
  - VLA 2b-p-2a (#1601, `3a9759f9e`), `GE` from `Typed`
    at `vla := true`;
  - #1602 (`6a2cf17ed`, TRUSTED), the q5-placemem and q5-extret-reset
    mutants reach their named tests;
  - atomics A5-1c-i (#1604, `a0ab33fb4`, TRUSTED), atomic accesses that
    hit volatile bits are volatile atomic accesses;
  - Quake C2 F1 (#1606, `f483094c7`, TRUSTED), a result in memory is
    exposed only by the return to the environment;
  - optimisation M3-c-1 (#1608, `d2dd09b2d`), slot promotion's selection;
  - not yet opened: the nauty fetch-listing PR (#1577, #1580), the
    area-lines classification for #1575, and the volatile goto-seek
    trusted PR;
  - E3b, wide enums (#845), not yet opened.
- **Other work, local:**
  - atomics A5-1c-ii, stacked on #1604;
  - optimisation M3-c-2, the slot-promotion pass and its proof;
  - VLA 2b-p-2b;
  - volatile iii-2d-2d, which waits for goto-seek;
  - the Quake exposeFrags removal, which waits for #1606;
  - test infrastructure for #1599 (the tracker area runs before the
    theorems area provisions nauty).
- **Priorities,** in order: nauty (theorem scope n > 64), Quake, then
  #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`4438b808f` and is queued on `12ca6fb36`. The full suite runs in the
local gate before each merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main
  (`Main/ToImage.lean`, `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `3e8cb26e` (#1521); its main is at
  `3716db5e`, and no re-pin PR is open.
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open, no PR; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open, no PR; the shared-object variant
  comes with the `-shared` slice.
- **#1242** (varargs 1b): open; `va_arg` (#1490), `va_copy` (#1502) and
  the any-reading rule (#1550) are on main, and automatic `va_list`
  initialisers are refused (#1569).
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1370** (completeness limits of the first volatile flip), **#1004**
  (volatile `float` and `double`) and **#1498** (`Step.initZero` zeroes
  a volatile member with no event; fixed before the third volatile
  flip): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before atomics are admitted (A5-4).
- **#999** (DOC findings): open.
- **Closed since the last snapshot:** #1534 (by #1575), #1562 (by
  #1570), #1565 (by #1571), #1488 (by #1589) and #1541 (by #1597).
- **Filed since the last snapshot,** all open: #1585 (test FIFOs: the
  delivery probe has no timeout), #1591 (slot promotion D2), #1596
  (`d72_union_cmp` has no accepted cases for #1506's routes), #1599 (above),
  #1600 (pre-existing `fetch.sh` gaps), #1603 (`BoolInit` refuses GNU-wide
  enumeration constants, for E3b), #1605 (A5-1c-i test coverage) and #1607
  (C2 F1 test fixtures).
- **Still open from earlier snapshots:** #1543,
  #1547, #1551, #1552, #1558, #1567, #1573, #1577 and #1580 (`fetch.sh`,
  the fetch-listing PR), #1578, #1579 and #1584 (VLA 2b-p-3).

## Open decisions for Kim

None open. 219 (the guarantee digest of 24 Dec), 220 (the nauty theorem
cell) and 221 (the N2 statement) are resolved.
