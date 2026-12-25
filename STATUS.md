# Status of lean-verified-c-compiler

As of 26 Dec about 08:55 AEDT, main at `bde304bb9` (#1675, merged 08:49
on 26 Dec), after merge train 28. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`, bumped by
#1667 in train 28), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`), for graphs of any
  size, including more than 64 vertices. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `e1aab2e1`; a newer
  version of the spec (v10) is local. Proved so far: the body of
  `cheapautom`, the search tree's congruence (`NodeCongr`,
  `ReadsCovered`), and the spec through v9. The main blockers now are
  the proof rules the C reasoning needs:
  - the heap-array access rules for pointers that `malloc` may return
    ambiguous (PR3d, in progress);
  - store rules for shared heap blocks (being designed);
  - the library-call rules (PR3b, in progress).
  VCG PR2a (#1682, writes through pointers into blocks outside the
  current frame) is in review. The general theorem's cell still needs
  an `externals.toml` row naming the proofs repository.
- **Quake.** Calls that return a structure in memory are in the C
  semantics; the `Lc` IR and the lowering have the allocating call,
  which the pipeline still refuses. C2-low-1b-i (#1664, `Typed`'s `mem`
  flag) did not make train 28 and is a train 29 candidate. Remaining,
  in order: 1b-iii A, B and C (C flips `Typed.check`'s `mem`), the
  memory-result widenings, then C2-slice. F2 (#1631) is held for a
  decision by Kim.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled as
  the schedule's first pass. Parameter promotion has begun: M3-d-1
  (#1675, selection of parameter slots, behind a flag the pass leaves
  off) is on main. M4b (dead code elimination) is in progress.
- **VLA (M9).** The typing invariant at `vla := true` is on main. 2c-i
  (#1677, `sizeof` of a VLA and pointer arithmetic on pointers to VLAs)
  is in review; 2c-ii is in progress. #1624 must be fixed before the
  pipeline switches to `vla := true`; #1634 (trusted) is open.
- **Atomics (M9).** A5-3 (#1652, atomic nodes in the progress
  invariant) landed in train 28, with A4's test pins (#1671). A5-4a
  (#1676) is in review; A5-4b and A6 (admission) follow, and #1554 must
  be fixed before A6. A7's back end (#1683, the `cmpxchg` loop and its
  proof where no volatile byte is touched) is in review; its volatile
  case waits on a decision by Kim, and a related request for direct and
  conditional jumps in lean-verified-asm is a second decision.
- **Volatile (M4).** The third flip's F1 to F3 are on main. F4 (#1678,
  volatile parameters and automatic objects admitted, trusted) is in
  review. K&R-style volatile parameters stay refused (#1679).
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 and BF-3 are on main. BF-2 (#1668,
  selection) did not make train 28 and is a train 29 candidate; BF-4a
  (#1681, the lowering) is in review. BF-5 (admission) and BF-6 to BF-8
  remain.
- **PIC (M6).** The GOT slice (#859) is in progress; it is on the
  tracker with its only-blocker program `fnaddr`. Whether M6 is recorded
  complete with #859 open waits on a decision by Kim.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter and the line rows' read-back
  are on main. #1674 (train 28) requires relocatable objects' root-entry
  offsets to be relocated (#1662 items 1 to 3). D2a2 waits on a
  decision by Kim.
- **AArch64 (M13).** R0 and R3 are on main. R6-i (#1680, the memory
  bridge over a flat-layout profile) is in review.
- **Driver.** #1672 (train 28) probes the host compiler once per
  checked link and shares the replay script, which cuts the load from
  repeated host-compiler runs.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 language slices, the `quake` row compiling | C2-low-1b-i (#1664) a train 29 candidate; 1b-iii A, B, C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M4 volatile, the third flip | F1 to F3 on main; F4 (#1678) in review | about 27 Dec |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-1 and BF-3 on main; BF-2 (#1668) and BF-4a (#1681) open | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice (#859) in progress; exit scope waits on Kim | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 on main; M4b in progress | about 10 Jan |
| M9 atomics | A5-3 on main; A5-4a and A7's back end in review; A5-4b, A6 later; A7's volatile case waits on Kim | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2c-i (#1677) in review; 2c-ii in progress; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0, the reproducibility design and #1674 on main; D2a2 waits on Kim | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0 and R3 on main; R6-i (#1680) in review | not before February, low confidence |
| M14 specifications and Lean interop | nauty statements on main; proofs in progress; #243 and #245 open | the nauty proof not dated: three proof-rule blockers remain, one still being designed |

Notes on the estimates:

- **Quake.** The tracker shows only each program's first refusing
  stage, so lifting one kind can expose others; hence the range and the
  low confidence.
- **nauty.** The store rules for shared heap blocks are not yet
  designed, so no date is honest yet. The other main risk is the
  agreement between the nauty model and HexGraphIso's canonical form.
- **Bit-fields.** BF-4, the lowering, is the largest remaining step;
  its first part is in review.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-25T18:44:20Z · revision
ff2a58f21", that is 05:44 on 26 Dec; `ff2a58f21` is #1665 (train 27).
It shows 137 programs: 82 compile, 54 refused, 1 other. No tracker run
on train 28 has started yet.

## Work in flight

Open PRs and local work, at about 08:55 on 26 Dec:

- **Landed since the last snapshot:** train 28, 08:41 to 08:49: #1652
  (atomics A5-3), #1667 (the lean-c-frontend pin `d52be3b9`), #1670
  (`bench/fetch.sh` fixes, #1610), #1671 (A4 test pins), #1672 (the
  host-compiler probe, once per checked link), #1674 (relocated
  root-entry offsets) and #1675 (M3-d-1).
- **Open, candidates for train 29 or in review:**
  - #1664 (`3abe09b7a`), Quake C2-low-1b-i, trusted;
  - #1668 (`3e54fc92c`), bit-fields BF-2, untrusted;
  - #1676 (`25379e469`), atomics A5-4a, untrusted;
  - #1677 (`4fb80ed43`), VLA 2c-i, untrusted;
  - #1678 (`5274e7dc1`), volatile F4, trusted;
  - #1680 (`f4c25b7b8`), M13 R6-i, untrusted;
  - #1681 (`562f11f11`), bit-fields BF-4a, untrusted;
  - #1682 (`e7e9a8c63`), nauty VCG PR2a, untrusted;
  - #1683 (`83f46bbf4`), atomics A7's back end, untrusted.
- **Held:** #1631 (`887e81405`), Quake C2 F2, trusted, waits on Kim.
- **In progress, not yet PRs:** the nauty proof rules (PR3b, PR3d, and
  the shared-block store rules); optimisation M4b; VLA 2c-ii; the GOT
  slice (#859).
- **Priorities,** in order: nauty, Quake, then #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`ff2a58f21` (the last of train 27); it is in progress on `b7a5f03a2`
(the first of train 28) and pending on `bde304bb9`, with the commits
between cancelled. The full suite runs in the local gate before each
merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main (`Main/ToImage.lean`,
  `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main now pins lean-c-frontend `d52be3b9` (#1667).
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open, no PR; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open, no PR.
- **#859** (the GOT slice): open, in progress.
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
- **#1662** (debug read-back follow-ups): open; items 1 to 3 fixed by
  #1674.
- **#999** (DOC findings): open.
- **Closed since the last snapshot:** #1610 (theorem-ast `--check`
  rejections), by #1670.
- **Filed since the last snapshot,** open: #1673 (probe memo
  follow-ups), #1679 (K&R volatile parameters) and #1684 (A7 back-end
  follow-ups).
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628, #1632 and #1666.

## Open decisions for Kim

Twelve decisions are open: the nauty proofs repository; the daily
guarantee digest; M6's exit scope; M11's hardening principles; M11's
companion-repository requests; M13's upstream requests; the GOT slice's
rulings; D2's debugger position; lean-c-frontend follow-ups; a
lean-c-frontend probe runner; A7's `cmpxchg` loop on volatile storage;
and a lean-verified-asm request for direct and conditional jumps.
