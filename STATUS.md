# Status of lean-verified-c-compiler

As of 26 Dec about 04:45 AEDT, main at `ff2a58f21` (#1665, merged 04:35
on 26 Dec), after merge train 27. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `ec2bbf49` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
The bump to lean-c-frontend `d52be3b9` is open (#1667).

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`), for graphs of any
  size, including more than 64 vertices. The proofs are in progress
  locally. The general theorem's cell needs an `externals.toml` row
  naming a proofs repository, which waits on a decision by Kim.
- **Quake.** Calls that return a structure in memory are in the C
  semantics; the `Lc` IR and the lowering have the allocating call,
  which the pipeline still refuses. C2-low-1b-i (#1664, `Typed`'s `mem`
  flag) is in train 28. Remaining, in order: 1b-iii A, B and C (C flips
  `Typed.check`'s `mem`), the memory-result widenings, then C2-slice.
  F2 (#1631) is held for a decision by Kim.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled: it
  is the schedule's first pass (M3-c-3a #1656, M3-c-3b #1657). M3-d
  (parameter promotion) and M4b (dead code elimination) are in progress.
- **VLA (M9).** The typing invariant at `vla := true` is on main (2b-ii,
  #1659). 2c-i and 2c-ii are in progress. #1624 must be fixed before the
  pipeline switches to `vla := true`; #1634 (trusted) is open.
- **Atomics (M9).** On main through A5-1c-iii-b (#1650) and A4,
  selection of the atomic operations (#1665). A5-3 (#1652) is in train
  28. A5-4a is in review; A5-4b and A6 (admission) follow, and #1554
  must be fixed before A6. A7 (the `cmpxchg` loop) waits on a decision
  by Kim for its volatile case.
- **Volatile (M4).** The third flip's F1, F2 and F3 (#1647) are on main.
  F4 is gating.
- **Enums (M4).** E5a (#1651) and E5b (#1648) are on main; nothing is in
  flight.
- **Bit-fields (M4).** BF-1 (#1654) and BF-3 (#1646) are on main. BF-2
  (#1668, selection) is in train 28; BF-4a (lowering) is in progress.
  BF-5 (admission) and BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859) is in progress; it is on the
  tracker with its only-blocker program `fnaddr`. Whether M6 is recorded
  complete with #859 open waits on a decision by Kim.
- **Hardening and debug information (M11).** The reproducibility-tests
  design (#1649), the DWARF location interpreter (D2a1, #1661) and the
  line rows' read-back (D2e0, #1663) are on main. D2a2 waits on a
  decision by Kim.
- **AArch64 (M13).** R0 and R3 (#1660, the pipeline lowers at the back
  end's C-level target) are on main. R6 is next.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 language slices, the `quake` row compiling | C2-low-1b-i (#1664) in train 28; 1b-iii A, B, C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M4 volatile, the third flip | F1 to F3 on main; F4 gating | about 27 Dec |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-1 and BF-3 on main; BF-2 (#1668) in train 28; BF-4a in progress | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice (#859) in progress; exit scope waits on Kim | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d and M4b in progress | about 10 Jan |
| M9 atomics | A4 on main; A5-3 in train 28; A5-4a in review; A5-4b, A6 later; A7 waits on Kim | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2b-ii on main; 2c-i and 2c-ii in progress; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0 and the reproducibility design on main; D2a2 waits on Kim | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0 and R3 on main; R6 next | not before February, low confidence |
| M14 specifications and Lean interop | nauty statements on main; the cell waits on Kim; #243 and #245 open | the nauty cell not dated until Kim decides |

Notes on the estimates:

- **Quake.** The tracker shows only each program's first refusing
  stage, so lifting one kind can expose others; hence the range and the
  low confidence.
- **nauty.** The main risk in the proof is the agreement between the
  nauty model and HexGraphIso's canonical form.
- **Bit-fields.** BF-4, the lowering, is the largest remaining step
  and is only starting.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-25T12:02:00Z · revision
f3f7616e9", that is 23:02 on 25 Dec; `f3f7616e9` is #1627 (train 24).
It shows 135 programs: 80 compile, 54 refused, 1 other. A tracker run
on `59baf2254` (#1658, after train 25) has been in progress since
02:20, and one on `de6d105cc` (train 26) has been pending since 03:31.

## Work in flight

Open PRs and local work, at about 04:45 on 26 Dec:

- **Landed since the last snapshot:**
  - train 26, 02:37 to 02:46: #1646 (BF-3), #1647 (volatile F3), #1648
    (E5b), #1649 (reproducibility design), #1650 (A5-1c-iii-b), #1651
    (E5a) and #1654 (BF-1);
  - train 27, 04:27 to 04:35: #1656 and #1657 (M3-c-3a, M3-c-3b), #1659
    (VLA 2b-ii), #1660 (M13 R3), #1661 (D2a1), #1663 (D2e0) and #1665
    (A4).
- **Train 28 candidates:**
  - #1652 (`e5678340b`), atomics A5-3, trusted; conflicts with main;
  - #1664 (`d551eed35`), Quake C2-low-1b-i, trusted;
  - #1667 (`28c4793f3`), the lean-c-frontend pin bump to `d52be3b9`,
    trusted;
  - #1668 (`08ef1d609`), bit-fields BF-2, untrusted;
  - the #1610 test-infrastructure fixes;
  - the host-gcc probe cache, not yet a PR;
  - volatile F4, optimisation M3-d-1 and VLA 2c-i, not yet PRs.
- **Held:** #1631 (`887e81405`), Quake C2 F2, trusted, waits on Kim.
- **In progress, not yet PRs:** atomics A5-4a (in review); optimisation
  M4b; VLA 2c-ii; bit-fields BF-4a; the GOT slice (#859); M13 R6; the
  nauty proofs.
- **Priorities,** in order: nauty, Quake, then #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`de6d105cc` (the last of train 26); it is in progress on `5d31f80ad`
(the first of train 27) and pending on `ff2a58f21`. The full suite runs
in the local gate before each merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main (`Main/ToImage.lean`,
  `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `ec2bbf49`; #1667 bumps it to `d52be3b9`.
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open, no PR; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open, no PR.
- **#859** (the GOT slice): open, in progress.
- **#1242** (varargs 1b): open.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1498** (`Step.initZero` and volatile members): open; the scalar
  and array cases are fixed.
- **#1370** (completeness limits of the first volatile flip) and
  **#1004** (volatile `float` and `double`): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before A6.
- **#1610** (theorem-ast `--check` rejections): open; the fixes are a
  train 28 candidate.
- **#1624** (before the switch to `vla := true`) and **#1634**
  (`unseqKids` and `vmPtrIncDec`'s stride): open.
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** open: #1662 (debug read-back
  follow-ups) and #1666 (A4 test pins). None closed.
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628 and #1632.

## Open decisions for Kim

Eleven decisions are open: the nauty proofs repository; the daily
guarantee digest; M6's exit scope; M11's hardening principles; M11's
companion-repository requests; M13's upstream requests; the GOT slice's
rulings; D2's debugger position; lean-c-frontend follow-ups; a
lean-c-frontend probe runner; and A7's `cmpxchg` loop on volatile
storage.
