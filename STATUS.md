# Status of lean-verified-c-compiler

As of 27 Dec about 22:10 AEDT, main at `d798a31e9` (#1780, merged
22:06 on 27 Dec), after merge train 35. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`) for graphs with more
  than 64 vertices: multi-word, dense. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `f515a3f9` (spec v16) and
  pins lvcc at `f3e560e7b` (#1611). Train 35 put on main the view glue
  (#1767), PR3d heapwrap (#1764) and engine B (#1772), `KeepsOn` v17
  (#1768), the indeterminate read (#1769), and the nestG (#1775),
  asgcmp (#1776) and whileop (#1780) rules. The bump of the proofs'
  lvcc pin to `d798a31e` is starting. Still to come: DYNALLOC PR B,
  the open VCG PRs below, the nauty integration branch (`wp4-bodies`,
  the function bodies), spec v17, WP3 and WP5 (the top level).
- **VCG infrastructure** (for nauty). On main from train 35: stores
  into heap blocks (#1764), the assignment inside a condition's
  comparison over either frame mode (#1772), the frame across a
  segment's view (#1767), the caller-frame relation keeping ambiguity
  merges (#1768), assignment from an indeterminate integer cell
  (#1769), a call nested in an expression (#1775), `(x = f(..)) op B`
  operands (#1776, naugraph.c:206) and `while`/`if`/`for` conditions
  through `OpReach` (#1780, naugraph.c:80). #1721 and #1732 were closed
  as subsumed by #1749 and #1751. Open: `MemOK`'s ambiguity facts
  (#1784), nauty.c:394-399's function-pointer copies (#1782, stacked
  on #1737), the free-variable `c_val` retries (#1788), heap-mode `++`
  and `MemOK` in the call continuation (#1790), `free` over the tracked
  frame (#1791), #1765's fixtures (#1792), #1738 (the VC generator for
  call-free functions), #1737 (ZeroPtr-ii) and #1728 (ZeroPtr tests).
  Not yet PRs: DYNALLOC PR B (being opened), the tracked-block `free`
  (stacked on #1791), and the `malloc`, `getchar` and `putchar`
  statement rules for canonio.c's `main`.
- **Quake** (second priority). Calls that return a structure in memory
  are in the C semantics; the `Lc` IR and the lowering have the
  allocating call, which the pipeline still refuses. The Q5 chain is
  #1664 (C2-low-1b-i, trusted) → #1736 (1b-ii) → #1711 (1b-iii-A) →
  #1745 (1b-iii-B-1, external calls returned in memory) → B-2
  (`x = f(args);` with a structure returned in memory, not yet a PR).
  The chain is being re-gated against main. F2 (#1631) is held for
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
- **Bit-fields (M4).** BF-1 to BF-3, BF-4a (the lowering), BF-4b-i,
  BF-4b-ii and its progress invariant and catch-up at `bf`, and, from
  train 35, BF-4b-iii-a (#1766, the head of a bit-field load) and
  BF-4b-iii-a-2 (#1774, the heads at `bf`) are on main. Open:
  BF-4b-iii-b (#1785, the head of a determinate bit-field store) and
  BF-4b-iii-c-1 (#1786, compound assignment and `++`/`--`); BF-4b-iii-c-2
  is in review. The indeterminate store waits on ledger 236. BF-5
  (admission) and BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859): G2a is on main; the slice's
  only-blocker program on the tracker is `fnaddr`. Whether M6 is
  recorded complete with #859 open waits on ledger 225.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back,
  relocated root-entry offsets and D2b1a are on main. D2a2 waits on
  ledger 230.
- **AArch64 (M13).** R0, R3, R6, R7-i, R7-ii, R5-i and R5-ii are on
  main. R5's other three PRs remain; R5-iii is in progress, not yet a
  PR.
- **Test infrastructure.** #1746 (the probe memo's follow-ups) is on
  main; its own follow-ups are #1747. The fix for #1773 (`c_val`) is
  #1788.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes one merge train every two to seven hours (train
34 at 04:15 and train 35 at 21:47 to 22:06 on 27 Dec; the gap was an
outage of about 14 hours) and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; spec v16, v17 pending; train 35's VCG rules on main; the lvcc pin bump to `d798a31e` starting; DYNALLOC PR B and the canonio.c `main` rules to come; #243 and #245 open | the lvcc pin bump about 28 Dec; the nauty proof not dated |
| M4 language slices, the `quake` row compiling | Q5 chain #1664, #1736, #1711, #1745 being re-gated; B-2 not yet a PR; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-4b-iii-a and iii-a-2 on main; iii-b (#1785) and iii-c-1 (#1786) open; iii-c-2 in review; the indeterminate store waits on ledger 236 | admission about 4 Jan, low confidence |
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

- **nauty.** Unchanged at about 28 Dec for the pin bump: train 35
  landed the rules it waited for, and the bump has started. The main
  risk is the agreement between the nauty model and HexGraphIso's
  canonical form.
- **Quake.** Unchanged: the chain is still being re-gated against main
  and B-2 is not yet a PR. The tracker shows only each program's first
  refusing stage, so lifting one kind can expose others; hence the
  range and the low confidence.
- **Bit-fields.** Unchanged: BF-4b-iii-a landed and iii-b and iii-c-1
  are PRs, but the indeterminate store waits on ledger 236.
- Volatile, atomics, VLA, optimisation, PIC, debug information and
  AArch64 had no PR in trains 34 or 35; their estimates are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
still stamped "Generated from results of 2026-12-26T21:19:49Z ·
revision 6bcf46096", that is 08:19 on 27 Dec, at train 34's head
(#1763); it does not yet reflect train 35. The page shows 137
programs: 82 compile, 54 refused, 1 other. It lists 34 unblockers, each
with at least one only-blocker program (40 in all; atomics has 4, VLA
3, `fn-ptr` 2).

## Work in flight

At about 22:10 on 27 Dec:

- **Landed since the last snapshot:** train 35, 21:47 to 22:06 on 27
  Dec, 10 PRs: #1766 and #1774 (BF-4b-iii-a, iii-a-2), #1764, #1772,
  #1767, #1768, #1769, #1775 (nestG), #1776 (asgcmp) and #1780
  (whileop).
- **Train 36** candidates: #1784 (`da621191b`, `MemOK`'s ambiguity
  facts); #1782 (`59f44b8d7`, R2a-c, stacked on #1737); #1785
  (`3e39edee6`) and #1786 (`ca8767c6d`), BF-4b-iii-b and iii-c-1;
  #1788 (`4074ccfae`, the `c_val` fix); #1790 (`0ed11cb37`, the
  four-rule PR); #1791 (`e18c5523b`, `free` over the tracked frame);
  #1792 (`f32dfd0fd`, #1765's follow-ups); DYNALLOC PR B, being
  opened; and, not yet PRs and in their gates, the fix for the nightly
  `long` job and adjp-amblow. The Quake
  Q5 chain #1664 (`e4d857347`, trusted) → #1736 (`10761f79f`) → #1711
  (`d8af14ba3`) → #1745 (`7b28ea4ff`) → B-2 is being re-gated.
- **Local, in review:** BF-4b-iii-c-2; the VCG tracked-block `free`
  (stacked on #1791); the VCG `malloc`, `getchar` and `putchar`
  statement rules for nauty's canonio.c `main`.
- **nauty:** the lvcc pin bump to `d798a31e` is starting; then the
  integration branch, WP3, WP5 and spec v17.
- **Held:** #1631 (`887e81405`, trusted), for ledger 224 C.
- **AArch64:** M13 R5-iii, not yet a PR.
- **Also open, nauty and VCG:** #1738 (`f6087d386`), #1737
  (`1160c4966`), #1728 (`89e7aa194`); **atomics:** #1727
  (`3fb3c6a27`), #1725 (`d09d855ae`).
- **Priorities,** in order: nauty (more than 64 vertices, dense,
  multi-word), Quake, then the rest.
- **Older open PRs:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`),
  #1207's `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts
  #1196 (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and
  #1055 (`92f89194a`); plan drafts #709 (`592a36476`) and #712
  (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`c8875378a` (#1779, 19:01 on 27 Dec); on main's head `d798a31e9` it is
running. The nightly workflow's `long` job failed on each of the last
four nights (24 to 27 Dec); its other jobs passed. A fix is in its
gate. The full suite runs in the local gate before each merge.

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
- **#1673** (probe memo follow-ups) and **#1747** (#1746's own): open.
- **#1679** (K&R volatile parameters): open.
- **#999** (DOC findings): open.
- **#1773** (`c_val`'s retries skip a free-variable expected value):
  open; the fix is #1788, a train 36 candidate.
- **Filed since the last snapshot,** open, review follow-ups: #1777
  (nestG, #1775), #1778 (asgcmp, #1776), #1781 (CondOp, #1780), #1783
  (the `ZeroFnAsg` examples, #1782), #1787 (folding `VCompStage` into
  `CompStageW`, from #1786) and #1789 (the `c_val` retries, #1788).
- **Still open from earlier snapshots:** #1765, #1770, #1771, #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697,
  #1702, #1704, #1706, #1718, #1726, #1729, #1730, #1739, #1750 and
  #1754.

## Open decisions for Kim

Thirteen ledger decisions are open:

- 224: digest of 25 Dec
- 225: M6 exit and the GOT
- 226: M11 hardening principles
- 227: M11 companion requests
- 228: M13 upstream requests
- 229: GOT slice rulings
- 230: debugger position
- 231: lean-c-frontend `d52be3b9` follow-ups
- 232: lean-c-frontend probe runner
- 233: A7's `cmpxchg` loop on a volatile object
- 234: asm branch relaxation
- 235: digest of 26 Dec
- 236: bit-field assignment of an indeterminate value
