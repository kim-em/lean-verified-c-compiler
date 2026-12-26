# Status of lean-verified-c-compiler

As of 26 Dec about 11:05 AEDT, main at `b9a754eda` (#1683, merged 11:02
on 26 Dec), after merge train 29. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`), for graphs of any
  size, including more than 64 vertices. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `1fa7e6e9` (spec v13).
  Non-vacuity of the spec is proved on a working branch. No discharge
  is claimed until #1685 (heap alignment, so that `malloc`'d blocks
  read and write) is in main's pin. VCG PR2a (#1682) is on main. In
  flight:
  - VCG PR1, in review (round 6);
  - VCG PR3: #1696 (PR3a, call rules), #1699 (function pointers as
    values in the pure layer) and PR3b (library calls);
  - PR3d (heap arrays behind ambiguous `malloc` results) and the
    `CellOK`/`castPtr` rules;
  - the heap rules for members and assignment, and the expression
    rules for volatile reads, conditional assignment and NULL
    compares;
  - the design of heap stores and frames for shared blocks.
- **Tracker top level (WP5).** #1689 (any world: `getchar`, `malloc`,
  `free`, `stdout`) and #1701 (stacked on it: `malloc` and `free`
  responses and nauty canonio's C conjunct) are in review.
- **Quake.** Calls that return a structure in memory are in the C
  semantics; the `Lc` IR and the lowering have the allocating call,
  which the pipeline still refuses. C2-low-1b-i (#1664, `Typed`'s `mem`
  flag, trusted) is open; 1b-iii A is in progress. Then 1b-iii B and C
  (C flips `Typed.check`'s `mem`), the memory-result widenings and
  C2-slice. F2 (#1631) is held for a decision by Kim.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled as
  the schedule's first pass. Parameter promotion: M3-d-1 (selection,
  behind a flag) is on main; M3-d-2a is in progress.
- **VLA (M9).** The typing invariant at `vla := true` and 2c-i
  (`sizeof` of a VLA, pointer arithmetic on pointers to VLAs) are on
  main. 2c-ii-a (#1691) and 2c-ii-b (#1692) are in review; 2c-iii and
  2c-iv are in progress. #1624 must be fixed before the pipeline
  switches to `vla := true`; #1634 (trusted) is open.
- **Atomics (M9).** A5-4a and A7's back end (the `cmpxchg` loop where
  no volatile byte is touched) are on main. A5-4b-i (#1695) is in
  review; A5-4b-ii-a is in progress, and A4d-1 and A4d-2 are being
  opened. A6 (admission) follows; #1554 must be fixed before it. A7's
  volatile case waits on a decision by Kim, and a request for direct
  and conditional jumps in lean-verified-asm is a second decision.
- **Volatile (M4).** The third flip is complete: F4 (volatile
  parameters and automatic objects admitted) is on main. K&R-style
  volatile parameters (#1700, trusted, #1679) are in review. Volatile
  read-modify-writes: iii-3-a (#1690) is in review and iii-3-b-1 is in
  progress; iii-3-b-2 and then the flip c follow.
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 to BF-3 and BF-4a (the lowering) are on
  main. BF-4b-i (#1698) is in review and BF-4b-ii is in progress. BF-5
  (admission) and BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859): G2a (#1693, trusted) is in
  review; the slice's only-blocker program on the tracker is `fnaddr`.
  Whether M6 is recorded complete with #859 open waits on a decision by
  Kim.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back and
  relocated root-entry offsets are on main. D2b1a (#1687, the variable
  table and scope tree on `Lc`) is in review. D2a2 waits on a decision
  by Kim.
- **AArch64 (M13).** R0, R3 and R6-i (the memory bridge over a
  flat-layout profile) are on main. R6-ii (#1688, its tests) is in
  review; R7-i is in progress.
- **Test infrastructure.** A coredump and test-infrastructure PR is in
  review; #1694 (`bench/fetch.sh` checks before fetching, trusted,
  #1610) is open.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 language slices, the `quake` row compiling | C2-low-1b-i (#1664) open; 1b-iii A in progress; B, C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M4 volatile | third flip done; K&R parameters (#1700) and read-modify-writes (#1690, iii-3-b) in flight | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-1 to BF-3 and BF-4a on main; BF-4b-i (#1698) in review; BF-4b-ii in progress | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice: G2a (#1693) in review; exit scope waits on Kim | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 on main; M3-d-2a in progress | about 10 Jan |
| M9 atomics | A5-4a and A7's back end on main; A5-4b-i (#1695) in review; A5-4b-ii-a, A4d in progress; A6 later; A7's volatile case waits on Kim | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2c-i on main; 2c-ii (#1691, #1692) in review; 2c-iii, 2c-iv in progress; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0, the reproducibility design and the read-back on main; D2b1a (#1687) in review; D2a2 waits on Kim | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0, R3 and R6-i on main; R6-ii (#1688) in review; R7-i in progress | not before February, low confidence |
| M14 specifications and Lean interop | nauty statements on main; spec v13; proof rules in progress; #243 and #245 open | the nauty proof not dated: the heap store and frame rules are still being designed |

Notes on the estimates:

- **Quake.** The tracker shows only each program's first refusing
  stage, so lifting one kind can expose others; hence the range and the
  low confidence.
- **nauty.** The heap store and frame rules for shared blocks are not
  yet designed, so no date is honest yet. The other main risk is the
  agreement between the nauty model and HexGraphIso's canonical form.
- **Bit-fields.** BF-4b, the lowering's proof, is the largest remaining
  step.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-25T18:44:20Z · revision
ff2a58f21", that is 05:44 on 26 Dec; `ff2a58f21` is #1665 (train 27),
two trains behind main. The newest Pages deployment (08:03 on 26 Dec)
is of `ff2a58f21` too. The page shows 137 programs: 82 compile, 54
refused, 1 other. It lists 34 unblockers, each with at least one
only-blocker program (40 in all; atomics has 4, VLA 3, `fn-ptr` 2).
A tracker run on `bde304bb9` (train 28) has been in progress since
09:20, with another queued; the runs on train 29's commits were
skipped.

## Work in flight

Open PRs and local work, at about 11:05 on 26 Dec:

- **Landed since the last snapshot:** train 29, 10:49 to 11:02: #1668
  (bit-fields BF-2), #1681 (BF-4a), #1676 (atomics A5-4a), #1677 (VLA
  2c-i), #1678 (volatile F4, trusted), #1680 (M13 R6-i), #1682 (nauty
  VCG PR2a) and #1683 (atomics A7's back end).
- **Open, in review:**
  - #1664 (`3abe09b7a`), Quake C2-low-1b-i, trusted;
  - #1685 (`4bca7c978`), heap alignment for `malloc`'d blocks, untrusted;
  - #1687 (`5c2e311cf`), M11 D2b1a, untrusted;
  - #1688 (`45ff1c793`), M13 R6-ii, untrusted;
  - #1689 (`ac979ea99`), tracker top level in any world, untrusted;
  - #1690 (`a2cabf460`), volatile iii-3-a, trusted (doc only);
  - #1691 (`697329d75`), VLA 2c-ii-a, untrusted;
  - #1692 (`5d4bb7490`), VLA 2c-ii-b, untrusted;
  - #1693 (`e813a404c`), GOT slice G2a, trusted;
  - #1694 (`9725614f0`), `bench/fetch.sh` checks, trusted;
  - #1695 (`ad4e40426`), atomics A5-4b-i, untrusted;
  - #1696 (`82a6d07d9`), nauty VCG PR3a, untrusted;
  - #1698 (`462dd8928`), bit-fields BF-4b-i, untrusted;
  - #1699 (`c44c9af77`), function pointers in the pure layer, untrusted;
  - #1700 (`29ba91f8d`), K&R volatile parameters, trusted;
  - #1701 (`72b569db7`), tracker top level for `malloc` and `free`,
    stacked on #1689, untrusted.
- **Held:** #1631 (`887e81405`), Quake C2 F2, trusted, waits on Kim.
- **In progress, not yet PRs:** nauty VCG PR3b, PR3d, `CellOK`/
  `castPtr`, the heap member and assignment rules, the expression rules
  and the heap store and frame design; Quake 1b-iii A; optimisation
  M3-d-2a; VLA 2c-iii and 2c-iv; atomics A5-4b-ii-a, A4d-1 and A4d-2;
  volatile iii-3-b-1; bit-fields BF-4b-ii; M13 R7-i.
- **Train 30** is assembling.
- **Priorities,** in order: nauty, Quake, then #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`bde304bb9` (the last of train 28); it is in progress on `1fffc475b`
(the first of train 29) and pending on `b9a754eda`, with the commits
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
- **#859** (the GOT slice): open; G2a (#1693) in review.
- **#1242** (varargs 1b): open.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1424** (nauty: tracker status and blockers): open.
- **#1498** (`Step.initZero` and volatile members): open; the scalar
  and array cases are fixed.
- **#1370** (completeness limits of the first volatile flip; item 1 is
  #1690's read-modify-writes) and **#1004** (volatile `float` and
  `double`): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before A6.
- **#1624** (before the switch to `vla := true`) and **#1634**
  (`unseqKids` and `vmPtrIncDec`'s stride): open.
- **#1662** (debug read-back follow-ups): open; items 1 to 3 fixed.
- **#1679** (K&R volatile parameters): open; #1700.
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** open: #1686 (D2b1a's debug tables
  are quadratic in a function's blocks), #1697 (VCG PR3a follow-ups)
  and #1702 (#1701 follow-ups).
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628, #1632, #1666, #1673 and #1684.

## Open decisions for Kim

Eleven decisions are open: the daily guarantee digest; M6's exit
scope; M11's hardening principles; M11's companion-repository requests; M13's upstream requests; the GOT slice's
rulings; D2's debugger position; lean-c-frontend follow-ups; a
lean-c-frontend probe runner; A7's `cmpxchg` loop on volatile storage;
and a lean-verified-asm request for direct and conditional jumps.
