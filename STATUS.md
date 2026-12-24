# Status of lean-verified-c-compiler

As of 25 Dec about 05:50 AEDT, main at `eddd0f8cf` (#1566, merged 03:38
on 25 Dec), after merge train 16. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `355f1c2f`; no re-pin PR is open.

## Where the project stands

Four trains have landed since the last snapshot (#1533), 24 PRs in
all:

- **Train 13**, 22:24 to 22:27 on 24 Dec: nauty N1, the graph vocabulary
  (#1481); an anchor rename (#1532); VLA 2a, the lowering of the
  storage-free variably modified forms (#1535); and start-up function
  pointers, so external objects' initialisers may hold pointers to
  functions, as nauty's `dispatch_graph` needs (#1536).
- **Train 14**, 23:18 to 23:30 on 24 Dec: atomics A2, their flat
  semantics (#1537); VLA 4a-iii, the dynamic stack (#1538); `va_copy`
  (#1502); d72-unions U1 and UA4′ (#1086); volatile iii-2d-2a (#1539);
  Quake C2-int, internal calls whose structure result is returned in
  memory (#1544); and enums E3-i and E4, enumerated objects and
  structures with enumerated members (#1540, #1542).
- **Train 15**, 01:26 to 01:32 on 25 Dec: nauty N2 (#1555); the
  any-reading rule for `va_arg` (#1550); optimisation B3 2b-i, the
  selection case of compare-and-branch (#1546); and the C2 anchor rename
  (#1556).
- **Train 16**, 03:24 to 03:38 on 25 Dec: VLA 2b-p-0, the progress
  invariants indexed by a flags record (#1564), and VLA 2b-i (#1557);
  `EVAL_EXEMPT` keyed by exact line text (#1561); E4's SLICES.md copy
  list (#1563); atomics A3-i and A3-ii, the `Mx` atomic forms through
  emission (#1548, #1549); optimisation B3 2b-ii, the compare-and-branch
  pass (#1560); and volatile iii-2d-2b-1, automatic volatile objects in
  the lowering invariant (#1566).

nauty's canonical-labelling theorem is now stated on main
(`TrackerTheorems/NautyCanonIO/Canon.lean`). It is not yet proved, and
the tracker page has no theorem cell for it until #1575 (for #1534)
lands. B3, the second optimisation, is complete: at `-O1` it cuts
micro-suite instructions by 8.6 % and corpus `.text` by 2.1 % (tests)
and 2.3 % (generated programs). Milestone 4's language work left is
enums E3-ii, volatile iii-2d-2b-2 to 2d and Quake's remaining
structure-return steps (C2-ext, C2-low, C2-slice). Milestone 9 has
atomics A5 and VLA 2b-p-1 in progress. Milestones 6 (its exit record),
11 and 13 have no one on them.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last four trains, one merge train
every one to three hours, and rests on the work in flight below.

| Item | State | Estimated completion (AEDT) |
|---|---|---|
| M4 language slices, and the `quake` row compiling | C2-int on main (#1544); C2-ext in train 17 (#1568); C2-low-1a and 1b in progress, then C2-slice | about 3 Jan, low confidence |
| nauty tracker theorem cell (statements on main, #1555) | #1575, the multi-unit `theorem_of`, in train 17 | about 26 Dec |
| M9 atomics | A2, A3-i and A3-ii on main (#1537, #1548, #1549); A5-1 and A5-2 open; A5-1b gating | about 8 Jan |
| M9 VLA | 2a, 4a-iii, 2b-p-0 and 2b-i on main (#1535, #1538, #1564, #1557); `boundObjOk`, 2b-p-1 and 2b-p-3 in progress | about 5 Jan |
| M8 optimisation | B3 on main (#1546, #1560); M3-a in train 17 (#1574); M3-b in review | about 10 Jan |
| M4 volatile iii-2d | 2a and 2b-1 on main (#1539, #1566); 2b-2 in train 17 (#1581); 2c open (#1583) | about 28 Dec |
| M4 enums E3-ii | E3-i and E4 on main (#1540, #1542); E3-ii (#1541) in its fifth review round | about 27 Dec |
| M6 PIC, the exit record | #645, its last listed item, closed by #1334; exit not recorded | not staffed |
| M11 hardening and debug information | `-g` series on main; no PR | not staffed |
| M13 AArch64 | no PR | not staffed |

Changes since the last snapshot:

- **nauty.** The statements landed on 25 Dec, two days early, so the
  row now tracks the theorem cell, which needs only #1575.
- **Enums.** E3-i and E4 landed on 24 Dec as estimated. The row now
  tracks E3-ii, at about 27 Dec, because its first three review rounds
  each found new P1 defects.
- **Volatile iii-2d.** 29 Dec becomes 28 Dec, because 2a and 2b-1
  landed two trains apart.
- **Quake, atomics, VLA and optimisation.** Unchanged. Train 16 landed
  what each row expected (A3, VLA 2b-p-0 and 2b-i, B3 2b-ii), and the
  PRs left in each row did not shrink.

Notes on the estimates:

- **Quake.** On the tracker page the `quake` row is refused by three
  kinds: fn-ptr, aggregates and enums-abi. abi-domain, provenance and
  d72-unions no longer appear. The page predates #1086, #1540, #1542 and
  #1544, which work on these kinds. The page shows only each unit's first
  refusing stage, so lifting one kind can expose others; hence the low
  confidence.
- **nauty.** The date is for the page cell. The proofs live in another
  repository (ledger 209 a) and are dated separately.
- **Milestones not in the table.** M1, M2, M3 and M7 are done. M5
  trails M4 by a few days. M10 waits on M9's atomics. M12 (musl; shared
  `libc.so` statement on main, unproved) and M14 (the tracker theorems
  and C function specifications) are unchanged since the last snapshot.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-24T11:49:38Z · revision
d64574359", that is 22:49 on 24 Dec, on main as of #1481, the first PR
of train 13. It shows none of the rest of train 13 or of trains 14 to
16. The tracker run on `05b7c65f3` (train 14) failed. A run on
`fd7b4a515` (train 15) has been running since 02:23 on 25 Dec, and the
runs for train 16 were skipped.

On that page, 73 of 131 programs compile, 57 are refused and one is
counted as other.

## Work in flight

Open PRs and local work, with heads at about 05:50:

- **Train 17, gating:**
  - Quake C2-ext (#1568, `6a5d7eb69`, TRUSTED): the result buffer of a
    call to an external function lives to the end of the full
    expression;
  - the `va_list` initialiser fix (#1569, `55ac954b7`, TRUSTED), which
    refuses initialisers of automatic `va_list` objects. Such an
    initialiser could make `va_arg` defined, a gap that predates #1490;
  - the nauty theorem cell (#1575, `ce96d56a2`, TRUSTED), for #1534;
  - optimisation M3-a (#1574, `5007f25fa`), SSA construction of selected
    functions, proved, not yet enabled;
  - volatile iii-2d-2b-2 (#1581, `ca3a303fe`), volatile local roots in
    the designation invariant;
  - the test-infrastructure stack, each PR stacked on the one before:
    #1570 (`87e2943c7`, for #1562), #1571 (`4fc2575c8`, for #1565),
    #1572 (`046a3754e`, twin-site refusals exit 1) and #1576
    (`7bb82c248`, the memcpy-volatile site check exits 1).
- **Train 18 and later:**
  - #1582 (`1b5d3691c`, TRUSTED, stacked on #1576), which classifies
    every unlisted trigger line in area-lines;
  - volatile iii-2d-2c (#1583, `a5414479a`), volatile initialisation of
    automatic objects, simulated;
  - atomics A5: A5-1 (#1545, `69cbc9985`), A5-2 (#1553, `3da82e5cc`,
    TRUSTED `Typed.lean`, stacked on A5-1) and A5-1b (local, gating),
    which makes atomic reads pick their object's representation. They
    merge train 16 before they join a train.
- **Other work, local:**
  - enums E3-ii (#1541), enumerated parameters, results and calls; in
    its fifth review round;
  - Quake C2-low-1a (`Lc` semantics of calls returning in memory) and
    C2-low-1b (their simulation, stacked), then C2-slice;
  - VLA `boundObjOk` (TRUSTED), which refuses array-bound objects not of
    `size_t`'s size and alignment (the frontend never makes them), past
    its last review round; VLA 2b-p-1, progress at the flag `va`; and
    VLA 2b-p-3 (issue #1584), the expression forms that use VLA types,
    deferred from 2b-p;
  - optimisation M3-b, the checker of which slots can be promoted, in
    review.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265); CI on `eddd0f8cf`
is running. The full suite runs in the local gate before each merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main
  (`Main/ToImage.lean`, `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `3e8cb26e` (#1521); its main is at
  `355f1c2f`, and no re-pin PR is open.
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open; the shared-object variant comes
  with the `-shared` slice.
- **#1242** (varargs 1b): open; `va_arg` (#1490), `va_copy` (#1502) and
  the any-reading rule (#1550) are on main. #975 and #1491 are closed.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1370** (completeness limits of the first volatile flip), **#1004**
  (volatile `float` and `double`) and **#1498** (`Step.initZero` zeroes
  a volatile member with no event; fixed before the third volatile
  flip): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before atomics are admitted (A5-4).
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** all open unless stated: #1534
  (nauty theorem cell, #1575), #1541 (E3-ii), #1543 (E4 deferred test
  depth), #1547 (`codegen-baseline.sh` misses include paths for 21 corpus
  files), #1551 (any-reading rule test gaps), #1552 (tie `VaEnvArea` to a
  list the environment passed in), #1554 (above), #1558 (`theorem_of`'s
  one-unit path does not compare the recorded run), #1562 and #1565
  (intake test checks, #1570 and #1571), #1567 (pre-existing enum
  completeness gates and a lost 6.2.7p2 check), #1573 (type tables for
  the environment's function definitions), #1577 and #1580 (`fetch.sh`
  listing and path checks), #1578 (optimisation framework premises),
  #1579 (theorem-ast messages and a regate self-test count), #1584 (VLA
  2b-p-3, above); #1559 closed as a duplicate of #1488.

## Open decisions for Kim

- 219: the daily guarantee digest of 24 Dec, six blocks (A to F).
- 220: the nauty theorem cell; option a is in effect.
- 221: the N2 statement; merged under the default a.
