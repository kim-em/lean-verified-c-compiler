# Status of lean-verified-c-compiler

As of 29 Dec about 21:45 AEDT, main at `164b64ccf` (#1809, merged
20:26 on 29 Dec), after merge train 38. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority: graphs up to `nMax`, including more than 64
  vertices, multi-word). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`). The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `d4de77070` (20:39 on 29
  Dec) and pins lvcc at `164b64cc` (train 38). Train 38 put on lvcc
  main the first heap rules for ambiguous heap pointers (#1833,
  #1828), heap reads and conditions (#1811, #1830), the zero-pointer
  tests and assignments (#1728, #1737), function-pointer assignment
  (#1831) and `switch` (#1809). Several proofs are done in scratch and
  wait only on the lvcc rules still on branches (see *Work in
  flight*); those rules are in train 39.
- **Quake** (second priority). Calls that return a structure in memory
  are in the C semantics; the `Lc` IR and the lowering have the
  allocating call, which the pipeline still refuses. The chain's
  first, trusted step, C2-low-1b-i (#1664), is on main. Open: #1736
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
37 at 05:55 to 06:02 on 28 Dec, train 38 at 20:16 to 20:26 on 29 Dec)
and rests on the work in flight below. Train 39 is being assembled now
and is expected within about 12 hours. The dates are carried forward
from the previous snapshot; they do not count the stop from 08:52 on
28 Dec to 18:30 on 29 Dec, so each may slip by up to about a day and a
half.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; the proofs' main (`d4de77070`) pins lvcc at train 38; the remaining heap, function-pointer and zero-pointer rules open or in progress, for train 39; #243 and #245 open | the proof's work packages below, counted from when the lvcc gates clear |
| M4 language slices, the `quake` row compiling | Q5 C2-low-1b-i on main; #1736, #1711, #1745, #1802 and #1826 open; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | to BF-4b-iii-c-2 on main; iii-d (#1810), iv-a (#1824), iv-b (#1842, trusted) and the indeterminate store (#1843, trusted, ledger 236) open | admission about 4 Jan, low confidence |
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
| WP4c (the long pole) | about 5 weeks (4.5 to 6); `firstterminal` alone about 1 to 1.5 weeks |
| WP1+3 | 3.5 to 4.5 weeks |
| WP5 | 3 to 4 weeks |
| Leaves | 7 to 12 days |
| testcanlab/updatecan | days after train 39 |

Notes on the estimates:

- **nauty.** WP4c, WP1+3 and WP5 are unchanged. The leaves come down
  from 10 to 16 days to 7 to 12: `orbjoin` and `cheapautom` are proved
  in scratch, and `longprune` and `fmptn` remain. `testcanlab` and
  `updatecan` are proved in scratch and wait only on lvcc rules, so
  they follow train 39 by days rather than about two weeks. The main
  risk is still the agreement between the nauty model and
  HexGraphIso's canonical form.
- **Quake.** Unchanged: nothing in the chain has merged since #1664;
  the open PRs are re-gating over train 38. The tracker shows only each
  program's first refusing stage, so lifting one kind can expose
  others; hence the range and the low confidence.
- **Bit-fields.** Unchanged, about 4 Jan: nothing has merged since the
  last snapshot.
- Train 38 was all nauty work. No PR has merged in any other area
  since train 37; their estimates are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-27T21:28:31Z · revision
eb8cce778", that is 08:28 on 28 Dec. It predates train 38 and reflects
train 37. The page shows 137 programs: 82 compile, 54 refused, 1
other, with 34 unblockers, each with at least one only-blocker program
(40 in all; atomics has 4, VLA 3, `fn-ptr` 2). The tracker workflow's
run for main's head `164b64ccf` started at 21:10 and has not finished;
an earlier run for the same head was cancelled.

## Work in flight

At about 21:45 on 29 Dec. Priorities, in order: nauty (graphs up to
`nMax`, including more than 64 vertices, multi-word), Quake, then the
rest.

- **Landed since the last snapshot (#1835, 18:41 on 29 Dec):** train
  38, 20:16 to 20:26 on 29 Dec, all for nauty:
  - #1833 (`0f9872af`), HEAP-AMB PR A: the core of an assignment whose
    left-hand side goes through an ambiguous heap pointer.
  - #1828 (`a7a37e57`), HEAP-AMB PR B: `++p[i]` and `p += n` through a
    malloc result's ambiguity.
  - #1811 (`8ef75719`): `&&` and `||` operands that read through a heap
    pointer (nauty.c:771, :975; naugraph.c:239, :396).
  - #1830 (`e29e7743`): `&&`, `||` and `!` in heap conditions of `if`,
    `while`, `for` and `do`, and the `do` test.
  - #1728 (`f55c6ccf`): tests of a null function pointer held as zero
    bytes.
  - #1737 (`1d4af339`): an object pointer read from zero bytes and
    assigned (nauty.c:366, :393).
  - #1831 (`13953bc8`): function-pointer assignment (nauty.c:277), with
    nauty.c:352's call.
  - #1809 (`164b64cc`): `switch` (nauty.c:977).
- **Train 39, being assembled,** expected within about 12 hours.
- **nauty proofs:** the proofs' main (`d4de77070`) pins train 38.
  Proved in scratch since the last snapshot, and waiting only on lvcc
  rules still on branches: `shortprune`, `testcanlab`, `updatecan`,
  `recover`, `cheapautom` and `orbjoin`; WP5's segments 277 (now
  proved against the pin), 468 and 423h; WP4c's rows 580 and 740, and
  `firstterminal`'s rows 871, 873, 874 and 886.
- **nauty, the lvcc rules these wait on,** all for train 39: pointer
  stores through the heap (#1837, nauty.c:580-581, still based on PR
  A's branch) and choice monotonicity (#1841), both open; and, in
  progress, the remaining monotonicity rules, relational comparisons
  of heap pointers and their follow-up on raw choices, casts in call
  arguments through the heap, the zero-pointer conditions, index
  increments through the heap, and heap destinations with ambiguous
  zero stores.
- **HEAP-AMB:** C1, integer stores into a heap destination (#1834), is
  open, with C2 to C5 to follow; #1836 (the kept-memory follow-up) is
  open on main; heap destinations and ambiguous zero stores follow.
- **Function pointers:** #1838 (the truth of a null function-pointer
  member, nauty.c:274), #1839 (nauty.c:530's `!= NULL`, on #1838) and
  #1840 (nauty.c:277's static dispatch), open.
- **Zero pointers:** #1782 (a null function pointer held as zero
  bytes, assigned), open; two more PRs to follow.
- **Other open VCG PRs for nauty:** the dynamic-allocation chain
  (#1793, #1794) and chained mixed assignments (#1812); also #1820
  (store locations over ambiguous arguments), #1792 (#1765's
  condition follow-ups) and #1738 (the VC generator for call-free
  functions).
- **Quake:** the Q5 C2-low chain #1736 → #1711 → #1745 → #1802, and
  C2-low-2a (#1826), all re-gating with train 38 merged.
- **Bit-fields:** #1810 (BF-4b-iii-d) and #1824 (BF-4b-iv-a) are open.
  #1842 (iv-b, TRUSTED) and #1843 (the ledger 236 indeterminate store,
  TRUSTED) opened at 21:43 and 21:46.
- **Held:** #1631 (trusted), waiting on ledger 224 C.
- **Atomics:** #1727 and #1725, open.
- **Older open PRs:** #1238 and #1315, #1207's `extern T a[]` across
  units; #1142 (DOC); drafts #1196, #1316, #1325 and #1055; plan
  drafts #709 and #712.

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
main's head `164b64ccf` (#1809, finished 21:10 on 29 Dec). The nightly
run of 29 Dec passed `kernel`, `cerberus`, `pinned` and `long`;
`difftest` was cancelled at 19:32, after five hours. The full suite
runs in the local gate before each merge.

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
- **Review follow-ups,** open: #1829 (#1828) and #1832 (#1831). No
  issue has been filed since the last snapshot.
- **Still open from earlier snapshots:** #1819, #1821, #1822, #1823,
  #1825, #1795, #1797, #1801, #1803, #1805, #1777, #1778, #1781, #1783,
  #1787, #1789, #1765, #1770, #1771, #1543, #1547, #1551, #1552, #1558,
  #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600, #1603,
  #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697, #1702,
  #1704, #1706, #1718, #1726, #1729, #1730, #1739, #1750 and #1754.

## Open decisions for Kim

Ledger items 224, 225, 226, 227, 228, 229, 230, 233 and 235.
