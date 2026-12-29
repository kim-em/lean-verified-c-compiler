# Status of lean-verified-c-compiler

As of 29 Dec about 18:45 AEDT, main at `eb8cce778` (#1827, the
previous snapshot, merged 06:08 on 28 Dec), after merge train 37. All
times are AEDT.

Work stopped from about 08:52 on 28 Dec to 18:30 on 29 Dec: the
coordinating session crashed, and every agent was restarted. No PR
merged in that window. Train 38 is now being built.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority: graphs up to `nMax`, including more than 64
  vertices, multi-word). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`). The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `b3c3c2ffe` (08:47 on 28
  Dec) and pins lvcc at `3b5daedcb` (train 37). The pin bump landed
  there at 06:15 on 28 Dec with the spec batch, items (f) to (i); four
  later Spec commits followed (nauty()'s tail in `DispatchAt`, the
  `defltwork` block, the per-callee `ArgChoices` postcondition, and the
  removal of the unused `ambHeap` invariant). Train 37 put on lvcc
  main the floating compound assignments and nauty.c:693 (#1816), the
  `Kept` frame relation (#1817), `stats->f` as a call-assignment
  destination (#1818), the heap-pointer local rules' pure layer (#1815)
  and the nested call over the tracked frame (#1813). What nauty still
  needs from lvcc is the rest of the heap rules (see *Work in flight*);
  train 38 carries the first of them.
- **Quake** (second priority). Calls that return a structure in memory
  are in the C semantics; the `Lc` IR and the lowering have the
  allocating call, which the pipeline still refuses. Train 37 landed
  the chain's first, trusted step, C2-low-1b-i (#1664). Open: #1736
  (1b-ii) → #1711 (1b-iii-A) → #1745 (1b-iii-B-1) → #1802 (1b-iii-B-2),
  and C2-low-2a (#1826). F2 (#1631) is held for an owner decision.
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
  A7's volatile case (`cmpxchg`) waits on an owner decision.
- **Volatile (M4).** The third flip (F4), K&R-style volatile
  parameters, the read-modify-write lemmas iii-3-a and c-2a-iii-3-b-1
  are on main. iii-3-b-2 and the flip c follow; no PR is open.
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 to BF-3, BF-4a (the lowering) and BF-4b-i
  to BF-4b-iii-c-2 are on main. Open: BF-4b-iii-d (#1810, concrete
  fixtures) and BF-4b-iv-a (#1824, the lowering's totality at
  `bf := true`, rvalue level); iv-b follows. The indeterminate store is
  ruled (ledger 236: the assignment's value is the bits stored); the
  change follows. BF-5 (admission) and BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859): G2a is on main; the slice's
  only-blocker program on the tracker is `fnaddr`. Whether M6 is
  recorded complete with #859 open waits on an owner decision.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back,
  relocated root-entry offsets and D2b1a are on main. D2a2 waits on an
  owner decision.
- **AArch64 (M13).** R0, R3, R6, R7-i, R7-ii, R5-i and R5-ii are on
  main. R5's other three PRs remain; none is open.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes one merge train every two to seven hours (train
36 at 01:54 to 02:13 on 28 Dec, train 37 at 05:55 to 06:02 on 28 Dec)
and rests on the work in flight below. The dates are carried forward
from the previous snapshot and do not count the stop from 08:52 on 28
Dec to 18:30 on 29 Dec, so each may slip by up to about a day and a
half.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; the proofs' main (`b3c3c2ffe`) pins lvcc at train 37, with the spec batch (f) to (i); the first heap rules in train 38, the rest still on branches; #243 and #245 open | the proof's work packages below, counted from when the lvcc gates clear |
| M4 language slices, the `quake` row compiling | Q5 C2-low-1b-i on main; #1736, #1711, #1745, #1802 and #1826 open; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | to BF-4b-iii-c-2 on main; iii-d (#1810) and iv-a (#1824) open; iv-b follows; the indeterminate store ruled (ledger 236), its change to follow | admission about 4 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice: G2a on main; the exit scope waits on an owner decision | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 and M3-d-2a on main | about 10 Jan |
| M9 atomics | A5-4b-ii-a and A4d-2 on main; A5-4b-ii-b (#1727) and A7 selection (#1725) open; A6 later; A7's volatile case waits on an owner decision | A6 about 8 Jan; A7 not dated |
| M9 VLA | 2c-i and 2c-ii on main; 2c-iii, 2c-iv remain; #1624 before the switch | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | D2a1, D2e0, the reproducibility design, the read-back and D2b1a on main; D2a2 waits on an owner decision | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0, R3, R6, R7-i, R7-ii, R5-i and R5-ii on main; three R5 PRs remain | not before February, low confidence |

The nauty proof's work packages, each counted from when the lvcc gates
it needs clear:

| Work package | Estimate |
|---|---|
| WP4c (the long pole) | about 5 weeks (4.5 to 6) |
| WP1+3 | 3.5 to 4.5 weeks |
| WP5 | 3 to 4 weeks |
| Leaves | 10 to 16 days |
| testcanlab/updatecan | about 2 weeks |

Notes on the estimates:

- **nauty.** The proofs' main now pins train 37 and carries the spec
  batch, items (f) to (i). (The previous snapshot called this batch
  "(a) to (i)"; it is (f) to (i).) The proof is dated by the work
  packages above, which are unchanged. The main risk is the agreement
  between the nauty model and HexGraphIso's canonical form.
- **Quake.** Unchanged: nothing in the chain has merged since #1664. The
  tracker shows only each program's first refusing stage, so lifting
  one kind can expose others; hence the range and the low confidence.
- **Bit-fields.** Unchanged in date: nothing has merged since the last
  snapshot; the indeterminate store's ruling removes an owner wait.
- No PR has merged in any other area since train 36; their estimates
  are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-27T21:28:31Z · revision
eb8cce778", that is 08:28 on 28 Dec, at main's head, so it reflects
train 37. The page shows 137 programs: 82 compile, 54 refused, 1
other, the same counts as before train 37. It lists 34 unblockers,
each with at least one only-blocker program (40 in all; atomics has 4,
VLA 3, `fn-ptr` 2).

## Work in flight

At about 18:45 on 29 Dec, after the restart. Priorities, in order:
nauty (graphs up to `nMax`, including more than 64 vertices,
multi-word), Quake, then the rest.

- **Landed since the last snapshot:** nothing but the snapshot itself
  (#1827, 06:08 on 28 Dec). Work stopped from about 08:52 on 28 Dec to
  18:30 on 29 Dec, when the coordinating session crashed and every
  agent was restarted; no PR merged in that window.
- **Train 38, being built:** #1833 (the base for ambiguous heap
  pointers, PR A), #1728 and #1737 (the zero-pointer chain), #1811
  (`&&`/`||` operands reading through a heap pointer), #1828
  (increments through a malloc result's ambiguity, PR B), #1830 (`&&`,
  `||`, `!` and `do`-`while` in heap conditions), #1831
  (function-pointer assignment, nauty.c:277) and #1809 (`switch`). All
  eight are nauty's.
- **nauty, the lvcc heap rules still to come** (in progress, not yet
  PRs): choice monotonicity; the pointer stores at nauty.c:580-581;
  call arguments through the heap; stores and comparisons through the
  heap (C1 to C4) and the `q == NULL` test; relational comparisons of
  heap pointers in conditions; and the rest of the function-pointer
  rules (member stores and the bare null test).
- **Other open VCG PRs for nauty:** #1820 (keeping the store locations
  over ambiguous arguments), #1812 (chained mixed
  assignments), #1782 (the rest of the zero-pointer chain), the
  dynamic-allocation chain (#1794, then #1793), #1792 (#1765's
  condition follow-ups) and #1738 (the VC generator for call-free
  functions).
- **nauty proofs:** WP1+3, WP4c, WP5 and the leaf proofs continue in
  scratch against named seams, replaced at each pin bump. The proofs'
  main is at `b3c3c2ffe`, pinning lvcc train 37.
- **Quake:** the Q5 C2-low chain #1736 → #1711 → #1745 → #1802, and
  C2-low-2a (#1826) and its successors.
- **Bit-fields:** #1810 (BF-4b-iii-d) and #1824 (BF-4b-iv-a) are open;
  iv-b and the indeterminate store's change (ledger 236) follow.
- **Held:** #1631 (trusted), for an owner decision.
- **Atomics:** #1727 and #1725, open.
- **Older open PRs:** #1238 and #1315, #1207's `extern T a[]` across
  units; #1142 (DOC); drafts #1196, #1316, #1325 and #1055; plan
  drafts #709 and #712.

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
main's head `eb8cce778` (#1827, finished 07:28 on 28 Dec). The nightly
run of 28 Dec, the first with the `long` job's fix (#1800), passed
`long`, but `difftest` failed in its `lake build` step and `kernel` was
cancelled. The run of 29 Dec, started 14:32, has passed `kernel`,
`cerberus`, `pinned` and `long`; `difftest` is still running. The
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
- **lean-verified-asm#244** (the relaxed branch layout, so lean-cc can
  emit `jcc` and direct `jmp`): filed 18:32 on 29 Dec (ledger 234).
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
- **Filed since the last snapshot,** open, review follow-ups: #1829
  (#1828) and #1832 (#1831).
- **Still open from earlier snapshots:** #1819, #1821, #1822, #1823,
  #1825, #1795, #1797, #1801, #1803, #1805, #1777, #1778, #1781, #1783,
  #1787, #1789, #1765, #1770, #1771, #1543, #1547, #1551, #1552, #1558,
  #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600, #1603,
  #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697, #1702,
  #1704, #1706, #1718, #1726, #1729, #1730, #1739, #1750 and #1754.

## Open decisions for Kim

Ledger items 224, 225, 226, 227, 228, 229, 230, 233 and 235.
