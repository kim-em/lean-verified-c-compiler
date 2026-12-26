# Status of lean-verified-c-compiler

As of 26 Dec about 18:05 AEDT, main at `befea0f17` (#1724, merged 16:27
on 26 Dec), after merge train 31. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`) for graphs with more
  than 64 vertices: multi-word, dense. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `f515a3f9` (spec v16) and
  pins lvcc at `f3e560e7b` (#1611). Train 31 brought VCG PR3b (#1717,
  calls of `malloc`, `free`, `putchar` and `getchar`), PR3d-1a (#1710,
  heap reads through ambiguous pointers), PR3d-member (#1719), `castPtr`
  at alignment 1 (#1723), assignment with conditionals (#1722) and
  volatile tests (#1715). The gap inventory has grown to about 540 rows
  (495 at the last snapshot); the `naugraph.c:206` row is closed, and
  `KeepsOn` is usable at every nauty site. In flight:
  - spec v17, a diff of 18 items, pending `reach_ofView`;
  - WP3, `maketargetcell` phase 2;
  - WP4, the search functions (`recover`, `firstterminal`);
  - WP5, the entry module and the port of the dense body;
  - a new VCG gap, `vcg-post-call-fresh-blocks` (the frame's base must
    absorb the blocks a callee allocates), assigned; WP3 waits on it.
- **VCG infrastructure** (for nauty). Open PRs: #1738 (PR1, the VC
  generator for call-free functions), #1737 (ZeroPtr-ii, object
  pointers read from zero bytes), #1721 (PR2b, the frame layer), #1732
  (PR2b-3, `permset` against a pure model), #1734 (PR3d-1b, `HeapPtr`)
  and #1728 (ZeroPtr tests). Not yet PRs: the `MemOK`/`AmbAt` narrowing
  (a trusted PR is coming), the layer-4b statement rules on the frame
  join, `expr-ambnull` and `expr-amb-truth`, DYNALLOC PR A (`malloc`'s
  null checks), PR3c (calls and `malloc`) and a follow-up of four rules.
- **Quake.** Calls that return a structure in memory are in the C
  semantics; the `Lc` IR and the lowering have the allocating call,
  which the pipeline still refuses. C2-low-1b is a stack: 1b-i (#1664,
  trusted), 1b-ii (#1736), then 1b-iii-A (#1711), which is queued for
  the next train. 1b-iii-B (external memory calls, then `x = f(args)`)
  is in progress. F2 (#1631) is held for ledger 224 C.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled as
  the schedule's first pass. Parameter promotion: M3-d-1 (selection)
  and M3-d-2a (#1708, the prologue for parameter slots, shipped off) are
  on main.
- **VLA (M9).** The typing invariant at `vla := true`, 2c-i and 2c-ii
  are on main. 2c-iii and 2c-iv remain. #1624 must be fixed before the
  pipeline switches to `vla := true`; #1634 is open.
- **Atomics (M9).** A5-4a, A5-4b-i, A4d-1, A7's back end, and from
  train 31 A5-4b-ii-a (#1714) and A4d-2 (#1705) are on main. A5-4b-ii-b
  (#1727) and A7's selection (#1725) are open PRs. A6 (admission)
  follows; #1554 must be fixed before it. A7's volatile case
  (`cmpxchg`) waits on ledger 233.
- **Volatile (M4).** The third flip (F4), K&R-style volatile
  parameters, the read-modify-write lemmas iii-3-a and, from train 31,
  c-2a-iii-3-b-1 (#1720, the instruction-level simulation of integer
  read-modify-writes) are on main. iii-3-b-2 and the flip c follow.
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 to BF-3, BF-4a (the lowering) and BF-4b-i
  (#1698, train 31) are on main. BF-4b-ii is an open PR (#1733) and
  BF-4b-ii-b-1 is in progress. BF-5 (admission) and BF-6 to BF-8
  remain.
- **PIC (M6).** The GOT slice (#859): G2a is on main; the slice's
  only-blocker program on the tracker is `fnaddr`. Whether M6 is
  recorded complete with #859 open waits on ledger 225.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back,
  relocated root-entry offsets and D2b1a are on main. D2a2 waits on
  ledger 230.
- **AArch64 (M13).** R0, R3, R6, R7-i and, from train 31, R7-ii (#1724)
  are on main. R5 is split into five PRs: R5-i (#1735) is an open PR and
  R5-ii is in progress.
- **Test infrastructure.** #1716 (the suite's deliberate crashes start
  no core-dump helper, trusted) is on main. A follow-up of the probe
  cache (#1673) and helper B of simulation v1 are in progress.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; spec v16, v17 pending; PR3c and the `MemOK`/`AmbAt` narrowing not yet PRs; #243 and #245 open | PR3c and the narrowing about 28 Dec; the nauty proof not dated |
| M4 language slices, the `quake` row compiling | C2-low-1b stack: #1664, #1736, #1711 (next train); 1b-iii-B in progress; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-4b-i on main; BF-4b-ii (#1733) open; BF-4b-ii-b-1 in progress | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice: G2a on main; exit scope waits on ledger 225 | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 and M3-d-2a on main | about 10 Jan |
| M9 atomics | A5-4b-ii-a and A4d-2 on main; A5-4b-ii-b (#1727) and A7 selection (#1725) open; A6 later; A7's volatile case waits on ledger 233 | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2c-i and 2c-ii on main; 2c-iii, 2c-iv remain; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0, the reproducibility design, the read-back and D2b1a on main; D2a2 waits on ledger 230 | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0, R3, R6, R7-i and R7-ii on main; R5 in five PRs, R5-i (#1735) open, R5-ii in progress | not before February, low confidence |

Notes on the estimates:

- **nauty.** The body proofs over `malloc`'d arrays wait on PR3c. WP3
  waits on the new frame gap for blocks a callee allocates. The other
  main risk is the agreement between the nauty model and
  HexGraphIso's canonical form.
- **Quake.** The tracker shows only each program's first refusing
  stage, so lifting one kind can expose others; hence the range and the
  low confidence.
- **Bit-fields.** BF-4b, the lowering's proof, is the largest remaining
  step.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-26T01:21:51Z · revision
08509669a", that is 12:21 on 26 Dec; `08509669a` is #1669, 33 commits
behind main. A tracker run on main's head is pending. The page shows
137 programs: 82 compile, 54 refused, 1 other. It lists 34 unblockers,
each with at least one only-blocker program (40 in all; atomics has 4,
VLA 3, `fn-ptr` 2).

## Work in flight

At about 18:05 on 26 Dec:

- **Landed since the last snapshot:** train 31, 16:05 to 16:27, 12
  PRs: #1716 (no core-dump helper, trusted), #1714 (atomics
  A5-4b-ii-a), #1717 (VCG PR3b), #1710 (PR3d-1a), #1715 (VCG volatile
  tests), #1722 (VCG assignment with conditionals), #1719
  (PR3d-member), #1698 (BF-4b-i), #1705 (atomics A4d-2), #1720
  (volatile c-2a-iii-3-b-1), #1723 (`castPtr`) and #1724 (M13 R7-ii).
- **Open PRs,** all untrusted unless marked:
  - nauty and VCG: #1738 (`f6087d386`), VCG PR1 core; #1737
    (`1160c4966`), ZeroPtr-ii; #1734 (`9ec945111`), PR3d-1b; #1732
    (`0f1fbdea4`), PR2b-3, `permset`; #1728 (`89e7aa194`), ZeroPtr
    tests; #1721 (`063305dc1`), PR2b, the frame layer;
  - Quake: #1664 (`e4d857347`), C2-low-1b-i, trusted; #1736
    (`10761f79f`), 1b-ii, on #1664; #1711 (`d8af14ba3`), 1b-iii-A, on
    1b-ii, queued for the next train; #1631 (`887e81405`), C2 F2,
    trusted, held for ledger 224 C;
  - bit-fields: #1733 (`16140bed3`), BF-4b-ii;
  - atomics: #1727 (`3fb3c6a27`), A5-4b-ii-b; #1725 (`d09d855ae`), A7
    selection;
  - M13: #1735 (`6c846aaaf`), R5-i.
- **Not yet PRs:** nauty spec v17, WP3 phase 2, WP4's search functions,
  WP5's entry module and dense body, the post-call fresh-blocks frame;
  the `MemOK`/`AmbAt` narrowing (trusted), the 4b statement rules,
  `expr-ambnull` and `expr-amb-truth`, DYNALLOC PR A, PR3c and the
  four-rule follow-up; Quake 1b-iii-B; BF-4b-ii-b-1; M13 R5-ii; the
  probe-cache follow-up (#1673); simulation v1 helper B.
- **Priorities,** in order: nauty, Quake, then the rest.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`e9fb33456` (#1716, the first of train 31), on `5ed245bfe` (#1698) and
on main's head `befea0f17`, with the commits between cancelled. The
full suite runs in the local gate before each merge.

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
- **#1673** (probe memo follow-ups): open; a follow-up is in progress.
- **#1679** (K&R volatile parameters): open.
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** open: #1726 (A7 selection
  follow-ups), #1729 and #1730 (VCG store/frame and layer-4b
  follow-ups) and #1739 (VCG core follow-ups, from #1738). No issue was
  closed.
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697,
  #1702, #1704, #1706 and #1718.

## Open decisions for Kim

Eleven ledger decisions are open: 224, 225, 226, 227, 228, 229, 230,
231, 232, 233 and 234.
