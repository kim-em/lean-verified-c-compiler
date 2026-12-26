# Status of lean-verified-c-compiler

As of 26 Dec about 23:30 AEDT, main at `214f48a11` (#1748, merged 23:22
on 26 Dec), after merge train 32. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`) for graphs with more
  than 64 vertices: multi-word, dense. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `f515a3f9` (spec v16) and
  pins lvcc at `f3e560e7b` (#1611). Every nauty proof module builds on
  a scratch pin of lvcc with #1742 (`Slice.copyTyOk` made structural, so
  `SimEntry` goes through). The real pin bump waits for train 33, which
  lands #1749 (and with it #1721's content), and for train 34 (asgcmp,
  pr3d-asg, pr3d-asgS). In flight:
  - spec v17, a diff of 24 items;
  - WP3, whose function preludes wait on the heap-store rules (the
    heap-store wrappers are in review);
  - WP4c;
  - WP5, the top level;
  - DYNALLOC PR B (generic `DYNALLOC1`/`DYNALLOC2`, `DYNFREE`).
- **VCG infrastructure** (for nauty). Train 32 brought PR3d-1b (#1734),
  `MemOK`'s fresh and adjacent ambiguity identifiers (#1743, trusted:
  `AmbFresh`, `AmbAdj`) and PR3c, the whole-statement simulation over
  ambiguous (`.amb`) pointers, sim v1 (#1744). Open PRs: #1749 (layer
  4b, the call statement rules over the heap-aware frame, trusted),
  which contains #1721 (PR2b, the frame layer) and heads train 33 once
  main is merged into it; #1721 will then be closed as subsumed. Then
  #1751 (PR2b-4, `permset` at any row offsets), #1752 (the tracked
  frame `FrT`: blocks a callee allocates, kept across the caller's
  later work), #1753 (`++`/`--` through an lvalue) and #1755
  (DYNALLOC PR A: `malloc`, `free` and the statics over the heap frame).
  Also open: #1738 (PR1, the VC generator for call-free functions),
  #1737 (ZeroPtr-ii), #1732 (PR2b-3, `permset`) and #1728 (ZeroPtr
  tests). Not yet PRs: the nestG, v17, indread, asgcmp and whileop
  rules.
- **Quake.** Calls that return a structure in memory are in the C
  semantics; the `Lc` IR and the lowering have the allocating call,
  which the pipeline still refuses. The C2-low-1b chain is #1664
  (1b-i, trusted) → #1736 (1b-ii) → #1711 (1b-iii-A) → #1745 (1b-iii-B-1,
  external calls returned in memory). The chain conflicts with main
  (the atomics generalisation over `am`) and is being merged with main.
  B-2 (`x = f(args);` with a structure returned in memory) has passed
  its last review round and is not yet a PR. F2 (#1631) is held for
  ledger 224 C.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled as
  the schedule's first pass. Parameter promotion: M3-d-1 (selection)
  and M3-d-2a (#1708, the prologue for parameter slots, shipped off) are
  on main. Nothing is open.
- **VLA (M9).** The typing invariant at `vla := true`, 2c-i and 2c-ii
  are on main. 2c-iii and 2c-iv remain; no PR is open. #1624 must be
  fixed before the pipeline switches to `vla := true`; #1634 is open.
- **Atomics (M9).** A5-4a, A5-4b-i, A5-4b-ii-a, A4d-1, A4d-2 and A7's
  back end are on main. A5-4b-ii-b (#1727) and A7's selection (#1725)
  are open PRs. A6 (admission) follows; #1554 must be fixed before it.
  A7's volatile case (`cmpxchg`) waits on ledger 233.
- **Volatile (M4).** The third flip (F4), K&R-style volatile
  parameters, the read-modify-write lemmas iii-3-a and c-2a-iii-3-b-1
  (the instruction-level simulation of integer read-modify-writes) are
  on main. iii-3-b-2 and the flip c follow; no PR is open.
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 to BF-3, BF-4a (the lowering), BF-4b-i and,
  from train 32, BF-4b-ii (#1733, the decomposition) and BF-4b-ii-b-1
  (#1748, the progress invariant at `bf`) are on main. A BF-4b-ii-b-2
  PR is about to open. BF-5 (admission) and BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859): G2a is on main; the slice's
  only-blocker program on the tracker is `fnaddr`. Whether M6 is
  recorded complete with #859 open waits on ledger 225.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back,
  relocated root-entry offsets and D2b1a are on main. D2a2 waits on
  ledger 230.
- **AArch64 (M13).** R0, R3, R6, R7-i, R7-ii and, from train 32, R5-i
  (#1735, liveness over a machine language) and R5-ii (#1741, the
  allocator over a machine language) are on main. R5's other three PRs
  remain.
- **Test infrastructure.** #1746 (trusted, the probe memo's follow-ups
  from #1673) is on main; it closed #559. Its own follow-ups are #1747.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes one merge train every two to seven hours (train
31 at 16:05, train 32 at 23:10) and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; spec v16, v17 pending; PR3c (#1744) and the `MemOK` narrowing (#1743) on main, ahead of their 28 Dec estimate; #1749 (containing #1721) heads train 33; asgcmp, pr3d-asg and pr3d-asgS for train 34; #243 and #245 open | the lvcc pin bump after trains 33 and 34, about 27 Dec; the nauty proof not dated |
| M4 language slices, the `quake` row compiling | C2-low-1b chain #1664, #1736, #1711, #1745 being merged with main; B-2 not yet a PR; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-4b-ii and BF-4b-ii-b-1 on main; BF-4b-ii-b-2 about to open | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice: G2a on main; exit scope waits on ledger 225 | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 and M3-d-2a on main | about 10 Jan |
| M9 atomics | A5-4b-ii-a and A4d-2 on main; A5-4b-ii-b (#1727) and A7 selection (#1725) open; A6 later; A7's volatile case waits on ledger 233 | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2c-i and 2c-ii on main; 2c-iii, 2c-iv remain; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0, the reproducibility design, the read-back and D2b1a on main; D2a2 waits on ledger 230 | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0, R3, R6, R7-i, R7-ii, R5-i and R5-ii on main; three R5 PRs remain | not before February, low confidence |

Notes on the estimates:

- **nauty.** The pin bump is dated now that #1749 heads the next train;
  it also needs train 34 (asgcmp, pr3d-asg, pr3d-asgS). WP3 waits on
  the heap-store rules. The other main risk is the agreement between
  the nauty model and HexGraphIso's canonical form.
- **Quake.** The tracker shows only each program's first refusing
  stage, so lifting one kind can expose others; hence the range and the
  low confidence.
- **Bit-fields.** BF-4b, the lowering's proof, is the largest remaining
  step.
- Volatile, atomics, VLA, optimisation, PIC and debug information had
  no PR in train 32; their estimates are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-26T08:12:56Z · revision
e445bdacd", that is 19:12 on 26 Dec; `e445bdacd` is #1740, 9 commits
behind main. The tracker runs after hosted CI on main, which is still
running on train 32. The page shows 137 programs: 82 compile, 54
refused, 1 other. It lists 34 unblockers, each with at least one
only-blocker program (40 in all; atomics has 4, VLA 3, `fn-ptr` 2).

## Work in flight

At about 23:30 on 26 Dec:

- **Landed since the last snapshot:** train 32, 23:10 to 23:22, 10
  PRs: #1742 (`Slice.copyTyOk` structural, trusted), #1734 (PR3d-1b),
  #1743 (`MemOK`'s `AmbFresh` and `AmbAdj`, trusted), #1744 (PR3c, the
  `.amb` simulation), #1735 and #1741 (M13 R5-i, R5-ii), #1746 (the
  probe memo's follow-ups, trusted), #1733 (BF-4b-ii) and #1748
  (BF-4b-ii-b-1).
- **Train 33,** being built: #1749, with main merged in, which lands
  #1721's content (#1721 will be closed as subsumed); then the
  candidates #1751, #1752, #1753 and #1755, and the BF-4b-ii-b-2 PR.
- **Open PRs,** all untrusted unless marked:
  - nauty and VCG: #1749 (`7faea391e`), layer 4b, the call rules,
    trusted, containing #1721 (`d3d4a42a8`), PR2b, the frame layer;
    #1751 (`deb6c3060`), PR2b-4, `permset`; #1752 (`747795131`), the
    tracked frame `FrT`; #1753 (`639589b02`), `++`/`--` through an
    lvalue; #1755 (`bdd87e89e`), DYNALLOC PR A; #1738 (`f6087d386`),
    VCG PR1 core; #1737 (`1160c4966`), ZeroPtr-ii; #1732 (`0f1fbdea4`),
    PR2b-3, `permset`; #1728 (`89e7aa194`), ZeroPtr tests;
  - Quake: #1664 (`e4d857347`), C2-low-1b-i, trusted; #1736
    (`10761f79f`), 1b-ii; #1711 (`d8af14ba3`), 1b-iii-A; #1745
    (`7b28ea4ff`), 1b-iii-B-1; the chain is being merged with main;
    #1631 (`887e81405`), C2 F2, trusted, held for ledger 224 C;
  - atomics: #1727 (`3fb3c6a27`), A5-4b-ii-b; #1725 (`d09d855ae`), A7
    selection.
- **Not yet PRs:** nauty spec v17, WP3's function preludes and the
  heap-store wrappers, WP4c, WP5's top level, DYNALLOC PR B; the nestG,
  v17, indread, asgcmp and whileop VCG rules; Quake B-2; BF-4b-ii-b-2.
- **Priorities,** in order: nauty, Quake, then the rest.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`e445bdacd` (#1740). On train 32 it is running on `c47a74750` (#1742,
the first) and queued on main's head `214f48a11`; the commits between
were cancelled. The full suite runs in the local gate before each
merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main (`Main/ToImage.lean`,
  `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `d52be3b9`.
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open, no PR; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open, no PR.
- **#1424** (nauty: tracker status and blockers): open.
- **#859** (the GOT slice): open; G2a is on main.
- **#1242** (varargs 1b): open.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1498** (`Step.initZero` and volatile members): open; the scalar
  and array cases are fixed.
- **#1370** (completeness limits of the first volatile flip) and
  **#1004** (volatile `float` and `double`): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before A6.
- **#1624** (before the switch to `vla := true`) and **#1634**
  (`unseqKids` and `vmPtrIncDec`'s stride): open.
- **#1662** (debug read-back follow-ups): open; items 1 to 3 fixed.
- **#1673** (probe memo follow-ups): open; #1746 (on main) took up its
  follow-ups, and #1747 tracks #1746's own.
- **#1679** (K&R volatile parameters): open.
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** open: #1747 (the probe memo's
  follow-ups, from #1746), #1750 (VCG layer 4b follow-ups, from #1749)
  and #1754 (more `++`/`--` fixtures, from #1753). **Closed:** #559 (a
  `C_INCLUDE_PATH` symlink to the frontend's header cache), by #1746.
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697,
  #1702, #1704, #1706, #1718, #1726, #1729, #1730 and #1739.

## Open decisions for Kim

Twelve ledger decisions are open: 224, 225, 226, 227, 228, 229, 230,
231, 232, 233, 234 and 235.
