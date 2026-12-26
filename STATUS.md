# Status of lean-verified-c-compiler

As of 26 Dec about 14:20 AEDT, main at `7d0eb520b` (#1708, merged 14:12
on 26 Dec), after merge train 30. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`) for graphs with more
  than 64 vertices: multi-word, dense. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `f515a3f9` (spec v16) and
  pins lvcc at `f3e560e7b` (#1611). Heap alignment for `malloc`'d
  blocks (#1685, #1712) is on main, as are VCG PR2a, PR3a (#1696, call
  rules), PR3b-0 (#1713, pointers to a block's start) and function
  pointers in the pure layer (#1699). The gap inventory has 495 rows,
  all owned. In flight:
  - VCG PR1 (the VC generator), in review round 20, a meta-checkpoint;
  - PR3c, the simulation of ambiguous (`.amb`) pointers, about 28 Dec
    evening: pointers decoded from integer bytes mid-run need a growing
    bookkeeping map. The body proofs that take `malloc`'d arrays wait
    on it;
  - `MemOK.ambFresh`, the strengthening of the central memory
    invariant, about 28 Dec;
  - PR3b (#1717, library calls), PR3d-1a (#1710), PR3d-member (#1719),
    `castPtr` (#1723), assignment with conditionals (#1722) and
    volatile tests (#1715), all in train 31;
  - PR2b (#1721, writes outside the frame), held for stacking with
    ZeroPtr and `asgS`;
  - WP5 (top level) is drafting the `densenauty` body; WP1 and WP3
    (`nautil`, `naugraph`) are in progress.
- **Tracker top level (WP5).** The top level in any world (#1689),
  `malloc` and `free` responses with nauty canonio's C conjunct (#1701)
  and `StdoutSame` (#1707) are on main.
- **Quake.** Calls that return a structure in memory are in the C
  semantics; the `Lc` IR and the lowering have the allocating call,
  which the pipeline still refuses. C2-low-1b is a stack: 1b-i (#1664,
  trusted), then 1b-ii, then 1b-iii A (#1711). F2 (#1631) is held for
  ledger 224 C.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled as
  the schedule's first pass. Parameter promotion: M3-d-1 (selection)
  and M3-d-2a (#1708, the prologue for parameter slots, shipped off) are
  on main.
- **VLA (M9).** The typing invariant at `vla := true`, 2c-i and 2c-ii
  (#1691, #1692) are on main. 2c-iii and 2c-iv remain. #1624 must be
  fixed before the pipeline switches to `vla := true`; #1634 is open.
- **Atomics (M9).** A5-4a, A5-4b-i (#1695), A4d-1 (#1703) and A7's
  back end (the `cmpxchg` loop where no volatile byte is touched) are
  on main. A5-4b-ii-a (#1714) and A4d-2 (#1705) are in train 31. A6
  (admission) follows; #1554 must be fixed before it. A7's volatile
  case (`cmpxchg`) waits on ledger 233.
- **Volatile (M4).** The third flip (F4), K&R-style volatile parameters
  (#1700) and the read-modify-write lemmas iii-3-a (#1690) are on main.
  c-2a-iii-3-b-1 (#1720, the instruction-level simulation of integer
  read-modify-writes) is in train 31; iii-3-b-2 and the flip c follow.
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 to BF-3 and BF-4a (the lowering) are on
  main. BF-4b-i (#1698) is in train 31 and BF-4b-ii is gating. BF-5
  (admission) and BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859): G2a (#1693) is on main; the
  slice's only-blocker program on the tracker is `fnaddr`. Whether M6
  is recorded complete with #859 open waits on ledger 225.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back,
  relocated root-entry offsets and D2b1a (#1687, the variable table and
  scope tree on `Lc`) are on main. D2a2 waits on ledger 230.
- **AArch64 (M13).** R0, R3, R6-i, R6-ii (#1688) and R7-i (#1709, the
  flat semantics' floating operations) are on main. R7-ii (#1724) is in
  train 31. R5 is split into five PRs; R5-i has finished review and is
  gating.
- **Test infrastructure.** `bench/fetch.sh`'s checks (#1694) are on
  main. #1716 (the suite's deliberate crashes start no core-dump
  helper, trusted) is in train 31.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 language slices, the `quake` row compiling | C2-low-1b stack: #1664, 1b-ii, #1711; B, C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M4 volatile | third flip and K&R parameters done; iii-3-a on main; c-2a-iii-3-b-1 (#1720) in train 31 | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-1 to BF-3 and BF-4a on main; BF-4b-i (#1698) in train 31; BF-4b-ii gating | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice: G2a on main; exit scope waits on ledger 225 | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 and M3-d-2a on main | about 10 Jan |
| M9 atomics | A5-4a, A5-4b-i, A4d-1 and A7's back end on main; A5-4b-ii-a (#1714) and A4d-2 (#1705) in train 31; A6 later; A7's volatile case waits on ledger 233 | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2c-i and 2c-ii on main; 2c-iii, 2c-iv remain; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0, the reproducibility design, the read-back and D2b1a on main; D2a2 waits on ledger 230 | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0, R3, R6 and R7-i on main; R7-ii (#1724) in train 31; R5 split into five PRs, R5-i gating | not before February, low confidence |
| M14 specifications and Lean interop | nauty statements on main; spec v16; PR3c about 28 Dec evening; `MemOK.ambFresh` about 28 Dec; #243 and #245 open | the nauty proof not dated |

Notes on the estimates:

- **Quake.** The tracker shows only each program's first refusing
  stage, so lifting one kind can expose others; hence the range and the
  low confidence.
- **nauty.** The body proofs over `malloc`'d arrays wait on PR3c, which
  slipped from about 26 Dec 20:00 to about 28 Dec evening. The other
  main risk is the agreement between the nauty model and
  HexGraphIso's canonical form.
- **Bit-fields.** BF-4b, the lowering's proof, is the largest remaining
  step.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-25T22:22:24Z · revision
b7a5f03a2", that is 09:22 on 26 Dec; `b7a5f03a2` is #1652, 35 commits
behind main. The page shows 137 programs: 82 compile, 54 refused, 1
other. It lists 34 unblockers, each with at least one only-blocker
program (40 in all; atomics has 4, VLA 3, `fn-ptr` 2).

## Work in flight

Open PRs, at about 14:20 on 26 Dec:

- **Landed since the last snapshot:** train 30, 13:37 to 14:12, 20 PRs:
  #1685 and #1712 (heap alignment), #1687 (D2b1a), #1688 (M13 R6-ii),
  #1709 (M13 R7-i), #1689, #1701 and #1707 (tracker top level), #1690
  (volatile iii-3-a, trusted), #1691 and #1692 (VLA 2c-ii), #1693 (G2a,
  trusted), #1694 (`bench/fetch.sh`, trusted), #1695 (atomics A5-4b-i),
  #1699 (function pointers in the pure layer), #1696 (VCG PR3a), #1713
  (VCG PR3b-0), #1700 (K&R volatile parameters, trusted), #1703
  (atomics A4d-1) and #1708 (M3-d-2a, trusted).
- **Train 31,** being built from:
  - #1717 (`46c2b00ed`), VCG PR3b, library calls, untrusted;
  - #1719 (`bc2e417ca`), PR3d-member, untrusted;
  - #1710 (`88cf71d3f`), PR3d-1a, untrusted;
  - #1698 (`532bd9f93`), bit-fields BF-4b-i, untrusted;
  - #1705 (`9ebad2809`), atomics A4d-2, untrusted;
  - #1720 (`13041d2cc`), volatile c-2a-iii-3-b-1, untrusted;
  - #1722 (`d154df213`), VCG assignment with conditionals, untrusted;
  - #1723 (`70a35ed24`), `castPtr` at alignment 1, untrusted;
  - #1724 (`2c9fb23f9`), M13 R7-ii, untrusted;
  - #1714 (`3083456c0`), atomics A5-4b-ii-a, untrusted;
  - #1716 (`c8f05888b`), no core-dump helper for deliberate crashes,
    trusted;
  - #1715 (`8a5c91e84`), VCG volatile tests, untrusted.
- **Open, stacked:** #1664 (`3abe09b7a`), Quake C2-low-1b-i, trusted;
  #1711 (`f08ea8224`), Quake 1b-iii A, untrusted, on #1664 and 1b-ii.
- **Held:** #1721 (`063305dc1`), VCG PR2b, untrusted, for ZeroPtr/`asgS`
  stacking; #1631 (`887e81405`), Quake C2 F2, trusted, for ledger 224 C.
- **Not yet PRs:** nauty PR3c, `MemOK.ambFresh`, the `densenauty` body
  (WP5), WP1 and WP3; Quake 1b-ii; bit-fields BF-4b-ii and M13 R5-i
  (gating).
- **Priorities,** in order: nauty, Quake, then #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`cc381e321` (#1685, the first of train 30); it is in progress on
`fdf428576` (#1713) and pending on `7d0eb520b`, with the commits
between cancelled. The full suite runs in the local gate before each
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
- **#859** (the GOT slice): open; G2a (#1693) is on main.
- **#1242** (varargs 1b): open.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1424** (nauty: tracker status and blockers): open.
- **#1498** (`Step.initZero` and volatile members): open; the scalar
  and array cases are fixed.
- **#1370** (completeness limits of the first volatile flip) and
  **#1004** (volatile `float` and `double`): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before A6.
- **#1624** (before the switch to `vla := true`) and **#1634**
  (`unseqKids` and `vmPtrIncDec`'s stride): open.
- **#1662** (debug read-back follow-ups): open; items 1 to 3 fixed.
- **#1679** (K&R volatile parameters): open; #1700 is on main.
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** open: #1704 (A4d-1 test-coverage
  follow-ups), #1706 (A4d-2 follow-ups) and #1718 (VCG PR3b-0 and PR3b
  follow-ups).
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628, #1632, #1666, #1673, #1684, #1686,
  #1697 and #1702.

## Open decisions for Kim

Eleven ledger questions are open:

- 224: the daily guarantee digest of 25 Dec (blocks A, B, C, E, F, G);
- 225: M6's exit scope with the GOT slice (#859) open;
- 226: M11's hardening principles;
- 227: M11's companion-repository requests;
- 228: M13's upstream requests (lean-verified-asm and Kraken);
- 229: the GOT slice's rulings;
- 230: D2's debugger position;
- 231: lean-c-frontend follow-ups from the `d52be3b9` bump;
- 232: a lean-c-frontend probe runner;
- 233: A7's `cmpxchg` loop on volatile storage;
- 234: a lean-verified-asm request for direct and conditional jumps.
