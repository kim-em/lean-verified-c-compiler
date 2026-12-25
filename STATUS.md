# Status of lean-verified-c-compiler

As of 25 Dec about 15:40 AEDT, main at `d00d0c479` (#1614, merged 15:35
on 25 Dec), after merge train 21. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `503bcd4b`; no re-pin PR is open.

## Where the project stands

- **nauty.** The canonical-labelling statements are on main
  (`TrackerTheorems/NautyCanonIO/Canon.lean`). They are built with
  `WORDSIZE=64` and no `MAXN`, so nauty sizes its arrays at run time and
  graphs with more than 64 vertices are in scope (ledger 209). The
  general theorem's cell needs an `externals.toml` row, which names a
  proofs repository, and that repository waits for Kim (ledger 223). The proofs are in progress
  locally.
- **Quake.** Calls that return a structure in memory, internal (C2-int)
  and external (C2-ext), are in the C semantics. The `Lc` IR and the
  lowering have the allocating call (C2-low-1a), which the pipeline still
  refuses. C2 F1 is on main. Left: the exposeFrags removal (#1615),
  F2 (the environment's write mark after a call returns), C2-low-1b,
  C2-low-2 and C2-slice.
- **Atomics (M9).** A2, A3, A5-1, A5-2, A5-1b and A5-1c-i are on main.
  A5-1c-ii (#1618) is open, A5-1c-iii-a is in progress, and A5-3, A5-4
  and A6 (admission) come after A5-1c.
- **VLA (M9).** 2a, 4a-iii, 2b-p-0, 2b-i, `boundObjOk`, 2b-p-1 and
  2b-p-2a are on main. 2b-p-2b is in progress, then 2b-p-3 (#1584).
- **Optimisation (M8).** B3 is complete. For M3, slot promotion, SSA
  construction (M3-a), the checker (M3-b) and the selection (M3-c-1) are
  on main, proved and not enabled. The pass (M3-c-2a, #1616) is open,
  its proof (M3-c-2b) is in progress, and M3-c-3 enables it.
- **Volatile (M4).** iii-2d-2a to 2c and the goto-seek trusted PR
  (#1612) are on main. iii-2d-2d, the entry simulation, is in progress,
  and the third flip comes after it.
- **Enums (M4).** E3-i, E4, E3-ii and E3b (GNU enumerators outside
  `int`, #1614) are on main. E5 (one-byte enums, `va_arg` of an enum,
  `_Atomic enum`, enum bit-fields) is next, with no one on it.
- Milestones 6 (its exit record), 11 and 13 have no one on them.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Item | State | Estimated completion (AEDT) |
|---|---|---|
| M4 language slices, and the `quake` row compiling | C2-int, C2-ext, C2-low-1a and C2 F1 on main (#1544, #1568, #1592, #1606); exposeFrags removal (#1615) queued for train 22; F2 in progress; then C2-low-1b, C2-low-2 and C2-slice | about 4 Jan, low confidence |
| nauty tracker theorem cells (statements on main) | the general theorem's cell waits for the proofs repository (ledger 223), then the proof and one trusted `externals.toml` PR | not dated until ledger 223 |
| M9 atomics | A5-1c-i on main (#1604); A5-1c-ii (#1618) queued for train 22; A5-1c-iii-a in progress | about 8 Jan |
| M9 VLA | 2b-p-2a on main (#1601); 2b-p-2b in progress; 2b-p-3 (#1584) after | about 5 Jan |
| M8 optimisation | M3-c-1 on main (#1608); M3-c-2a (#1616) queued for train 22; M3-c-2b in progress; M3-c-3 enables | about 10 Jan |
| M4 volatile iii-2d | goto-seek on main (#1612); 2d in progress; then the third flip | about 28 Dec |
| M4 enums | E3b on main (#1614, closing #845); E5 next | E5 not staffed |
| M6 PIC, the exit record | #645, its last listed item, closed by #1334; exit not recorded | not staffed |
| M11 hardening and debug information | `-g` series on main; no PR | not staffed |
| M13 AArch64 | no PR | not staffed |

Notes on the estimates:

- **Quake.** The date holds: F1 landed and the exposeFrags removal is
  queued, but F2 joins the chain. The tracker shows only each unit's
  first refusing stage, so lifting one kind can expose others; hence
  the low confidence.
- **nauty.** The cell's date depends on ledger 223 and on the
  proof, whose main risk is the agreement between the nauty model and
  HexGraphIso's canonical form.
- **Enums.** E3b landed on 25 Dec (estimated 27 Dec). The row now
  tracks E5, which has no owner.
- **Atomics, VLA, optimisation and volatile.** Unchanged: trains 20 and
  21 landed what each row expected.
- **Milestones not in the table.** M1, M2, M3 and M7 are done. M5
  trails M4 by a few days. M10 waits on M9's atomics. M12 (musl; shared
  `libc.so` statement on main, unproved) and M14 (the tracker theorems
  and C function specifications) are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-24T23:43:11Z · revision
17f2fe0a5", that is 10:43 on 25 Dec; `17f2fe0a5` is #1583. A tracker
run on `f668e51eb` (train 20) has been in progress since 13:56, and the
runs for train 21 were skipped.

## Work in flight

Open PRs and local work, with heads at about 15:40:

- **Landed since the last snapshot:**
  - train 20, 13:37 to 13:42 on 25 Dec: #1602 (the q5-placemem and
    q5-extret-reset mutants reach their named tests), #1604 (A5-1c-i),
    #1606 (C2 F1) and #1608 (M3-c-1);
  - train 21, 15:29 to 15:35 on 25 Dec: #1609 (area-lines classifies
    #1575's trigger lines), #1613 (`fetch.sh` listing status and prune
    path, #1577 and #1580), #1601 (VLA 2b-p-2a), #1612 (goto-seek) and
    #1614 (E3b).
- **Queued for train 22,** each past its Codex stop round (#1615 and
  #1616 gated with main `f668e51eb` merged in); each waits for its
  re-gate on current main and the train:
  - Quake Q5 exposeFrags removal (#1615, `51abca7c8`, untrusted);
  - optimisation M3-c-2a (#1616, `a3d812f06`), slot
    promotion's rewrite and pass, not scheduled;
  - atomics A5-1c-ii (#1618, `5d6b14874`, untrusted), an atomic access
    that hits a volatile bit makes its event.
- **In progress, not yet PRs:**
  - #1599, the tracker record cache handoff (the tracker area runs
    before the theorems area provisions nauty);
  - volatile iii-2d-2d;
  - Quake F2, the environment's write mark after a call returns;
  - atomics A5-1c-iii-a;
  - optimisation M3-c-2b, the pass's proof;
  - VLA 2b-p-2b;
  - the nauty proofs, local until ledger 223 is decided.
- **Priorities,** in order: nauty (theorem scope n > 64), Quake, then
  #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI is pending on
`d00d0c479`; the runs on the other train 21 merges were cancelled or
are superseded. The full suite runs in the local gate before each merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main
  (`Main/ToImage.lean`, `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `3e8cb26e` (#1521); its main is at
  `503bcd4b`, and no re-pin PR is open.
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
- **#1580** (`fetch.sh` prune path): fixed by #1613, but still open,
  because GitHub closed only the first issue of its "Closes" line.
- **Closed since the last snapshot:** #1577 (by #1613) and #845 (by
  #1614).
- **Filed since the last snapshot,** all open: #1610 (theorem-ast
  `--check` rejections not checked to come before any compile), #1617
  (M3-c-2a test and implementation gaps) and #1619 (A5-1c-ii follow-ups).
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584 (VLA 2b-p-3), #1585, #1591,
  #1596, #1599 (above), #1600, #1603, #1605 and #1607.

## Open decisions for Kim

- **223:** create `kim-em/lvcc-nauty-proofs` (public, Apache-2.0) to
  hold the nauty theorem's proofs? Open.
