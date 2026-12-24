# Status of lean-verified-c-compiler

As of 25 Dec about 03:00 AEDT, main at `fd7b4a515` (#1556, merged 01:32
on 25 Dec), after merge train 15. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `355f1c2f`; no re-pin PR is open.

## Where the project stands

Three trains have landed since the last snapshot (#1533), 16 PRs in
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

nauty's canonical-labelling theorem is now stated on main
(`TrackerTheorems/NautyCanonIO/Canon.lean`). It is not yet proved, and
the tracker page has no theorem cell for it until #1534 lands. Milestone
4's language work left is enums E3-ii, volatile iii-2d-2b to 2d and
Quake's remaining structure-return steps (C2-ext, C2-low, C2-slice).
Milestone 9 has atomics A3 and A5 and VLA 2b in train 16, and milestone
8's second optimisation pass (B3 2b-ii) is ready. Milestones 6 (its exit
record), 11 and 13 have no one on them.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last three trains, one merge train
every one to three hours, and rests on the work in flight below.

| Item | State | Estimated completion (AEDT) |
|---|---|---|
| M4 language slices, and the `quake` row compiling | C2-int on main (#1544); C2-ext in review, then C2-low and C2-slice | about 3 Jan, low confidence |
| nauty tracker theorem cell (statements on main, #1555) | #1534, the multi-unit `theorem_of`, past its last review round | about 26 Dec |
| M9 atomics | A2 on main (#1537); A3-i and A3-ii, A5-1 and A5-2 open; A5-1b gating | about 8 Jan |
| M9 VLA | 2a and 4a-iii on main (#1535, #1538); 2b-p-0 and 2b-i in train 16 | about 5 Jan |
| M8 optimisation | B3 2b-i on main (#1546); 2b-ii open (#1560); slot promotion (M3) next | about 10 Jan |
| M4 volatile iii-2d | 2a on main (#1539); 2b-1 in train 16; 2b-2 and 2c in progress | about 28 Dec |
| M4 enums E3-ii | E3-i and E4 on main (#1540, #1542); E3-ii (#1541) in review | about 26 Dec |
| M6 PIC, the exit record | #645, its last listed item, closed by #1334; exit not recorded | not staffed |
| M11 hardening and debug information | `-g` series on main; no PR | not staffed |
| M13 AArch64 | no PR | not staffed |

Changes since the last snapshot:

- **nauty.** The statements landed on 25 Dec, two days early, so the
  row now tracks the theorem cell, which needs only #1534.
- **Enums.** E3-i and E4 landed on 24 Dec as estimated, so the row now
  tracks E3-ii, whose trusted change is approved for review.
- **Volatile iii-2d.** 29 Dec becomes 28 Dec, because 2a landed and
  2b-1 passed its gate within two trains of each other.
- **Quake, atomics, VLA and optimisation.** Unchanged: each landed what
  it was expected to, and the remaining PRs per row did not shrink.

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
of train 13. It shows none of the rest of train 13 or of trains 14 and
15. The tracker run on `05b7c65f3` (train 14) failed; a run on
`fd7b4a515` (train 15) started at 02:23 on 25 Dec.

On that page, 73 of 131 programs compile, 57 are refused and one is
counted as other.

## Work in flight

Open PRs and local work, with heads at about 03:00:

- **Train 16 candidates:**
  - VLA 2b-p-0 (#1564, `ef3e57f9c`), the mechanical re-index of the
    progress invariants to a flags record, heads the train, with VLA
    2b-i (#1557, `169b49c6f`);
  - #1561 (`9baee4432`), `EVAL_EXEMPT` keyed by exact line text, and
    #1563 (`c7211e024`), E4's SLICES.md copy-list docs;
  - atomics A3-i (#1548, `e81e859ce`) and A3-ii (#1549, `130211c5f`,
    stacked on A3-i), A5-1 (#1545, `69cbc9985`), A5-2 (#1553,
    `3da82e5cc`, TRUSTED `Typed.lean`) and A5-1b (local, gating), which
    makes atomic reads pick their object's representation;
  - optimisation B3 2b-ii (#1560, `6d6f03243`), the compare-and-branch
    pass. At `-O1`, micro-suite instructions fall 8.6 %, and the corpus
    `.text` falls 2.1 % (tests) and 2.3 % (generated programs). Its base
    is still `m8-b3`, the branch of #1546, and is retargeted to main
    before it lands;
  - volatile 2b-1 (#1566, `6b7ecd5f4`), automatic volatile objects in
    the lowering invariant.
- **Other work, local:**
  - nauty #1534, the multi-unit `theorem_of` that gives the tracker its
    nauty theorem cell;
  - Quake C2-ext, calls to external functions whose structure result is
    returned in memory, then C2-low and C2-slice;
  - enums E3-ii (#1541), enumerated parameters, results and calls;
  - volatile 2b-2 and 2c;
  - optimisation M3 slot promotion, starting with M3-a;
  - the `va_list` initialiser fix: a fabricated `va_list` initialiser
    made `va_arg` defined, a gap that predates #1490;
  - test infrastructure #1562 (area-lines entries and the
    memcpy-volatile check), stacked on #1561.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265); CI on `fd7b4a515`
passed. The full suite runs in the local gate before each merge.

## Issues of interest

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
  (nauty theorem cell, above), #1541 (E3-ii), #1543 (E4 deferred test
  depth), #1547 (`codegen-baseline.sh` misses include paths for 21 corpus
  files), #1551 (any-reading rule test gaps), #1552 (tie `VaEnvArea` to a
  list the environment passed in), #1554 (above), #1558 (`theorem_of`'s
  one-unit path does not compare the recorded run), #1562 (area-lines,
  above), #1565 (refusal-count checks miss an extra unlocated
  rejection); #1559 closed as a duplicate of #1488.

## Open decisions for Kim

- 219: the daily guarantee digest of 24 Dec, six blocks (A to F).
- 220: the nauty theorem cell; option a is in effect.
- 221: the N2 statement; merged under the default a.
