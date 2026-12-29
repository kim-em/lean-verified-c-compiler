# Status of lean-verified-c-compiler

As of 30 Dec about 05:55 AEDT, main at `38c984a80` (#1844, merged
21:50 on 29 Dec), during merge train 39. Nothing has merged since the
last snapshot. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority: graphs up to `nMax`, including more than 64
  vertices, multi-word). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`). The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `52a6f987` (04:29 on 30
  Dec, RefineSpec and DorefSpec require their argument blocks apart
  from the dynamic arrays) and pins lvcc at `164b64cc` (train 38).
  Train 39 carries most of the lvcc rules the scratch proofs wait on
  (see *Work in flight*). The proof of `refine` (naugraph.c:197-330)
  is in progress in scratch.
- **Quake** (second priority). Calls that return a structure in memory
  are in the C semantics; the `Lc` IR and the lowering have the
  allocating call, which the pipeline still refuses. C2-low-1b-i
  (#1664) is on main. The rest of the chain, #1736 (1b-ii) → #1711
  (1b-iii-A) → #1745 (1b-iii-B-1) → #1802 (1b-iii-B-2), and C2-low-2a
  (#1826), are in train 39. F2 (#1631) is held for an owner decision.
- **Optimisation (M8).** Slot promotion (M3) is proved and enabled as
  the schedule's first pass. Parameter promotion: M3-d-1 (selection)
  and M3-d-2a (#1708, the prologue for parameter slots, shipped off) are
  on main. Nothing is open.
- **VLA (M9).** The typing invariant at `vla := true`, 2c-i and 2c-ii
  are on main. 2c-iii and 2c-iv remain; no PR is open. #1624 must be
  fixed before the pipeline switches to `vla := true`; #1634 is open.
- **Atomics (M9).** A5-4a, A5-4b-i, A5-4b-ii-a, A4d-1, A4d-2 and A7's
  back end are on main. A5-4b-ii-b (#1727) and A7's selection (#1725)
  are open PRs, not in train 39. A6 (admission) follows; #1554 must be
  fixed before it. A7's volatile case (`cmpxchg`) waits on an owner
  decision.
- **Volatile (M4).** The third flip (F4), K&R-style volatile
  parameters, the read-modify-write lemmas iii-3-a and c-2a-iii-3-b-1
  are on main. iii-3-b-2 and the flip c follow; no PR is open.
- **Enums (M4).** Done; nothing is in flight.
- **Bit-fields (M4).** BF-1 to BF-3, BF-4a (the lowering) and BF-4b-i
  to BF-4b-iii-c-2 are on main. In train 39: BF-4b-iii-d (#1810),
  BF-4b-iv-a (#1824) and the indeterminate store (#1843, trusted,
  ledger 236). BF-4b-iv-b (#1842, trusted) and the PRs on it, iv-c-1
  (#1877) and iv-c-2 (#1894), are held out of train 39: iv-b conflicts
  with Quake's mem flag in the lowering's invariants and is to be
  ported after the Quake chain lands. BF-5 (admission) and BF-6 to BF-8
  remain.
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
estimate. Each assumes one merge train every two to seven hours once
train 39 lands (train 37 at 05:55 to 06:02 on 28 Dec, train 38 at 20:16
to 20:26 on 29 Dec), and rests on the work in flight below. Train 39's
third gate started at 05:42 on 30 Dec; its build has passed and the
rest of the suite is running. The dates assume train 39 lands as
simulated, within about six hours; a failed gate costs one more gate
of a few hours.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; the proofs' main (`52a6f987`) pins lvcc at train 38; most of the remaining heap, zero-pointer and condition rules in train 39; the #1846 stack, #1881, the duplicate-declaration PRs and dynamic allocation (#1793, #1794) follow; #243 and #245 open | the proof's work packages below, counted from when the lvcc gates clear |
| M4 language slices, the `quake` row compiling | Q5 C2-low-1b-i on main; #1736, #1711, #1745, #1802 and #1826 in train 39; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | to BF-4b-iii-c-2 on main; iii-d (#1810), iv-a (#1824) and the indeterminate store (#1843) in train 39; iv-b (#1842), iv-c-1 (#1877) and iv-c-2 (#1894) held until after the Quake chain | admission about 5 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | GOT slice: G2a on main; the exit scope waits on an owner decision | about 2 Jan if M6 stays open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3 enabled; M3-d-1 and M3-d-2a on main | about 10 Jan |
| M9 atomics | A5-4b-ii-a and A4d-2 on main; A5-4b-ii-b (#1727) and A7 selection (#1725) open, not in train 39; A6 later; A7's volatile case waits on an owner decision | A6 about 8 Jan; A7 not dated |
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
| testcanlab/updatecan | days after train 39; `updatecan` also after #1899 and the #1846 stack land |

Notes on the estimates:

- **nauty.** WP4c, WP1+3, WP5 and the leaves are unchanged: nothing
  has merged since the last snapshot. In `refine`, part of WP4c, the
  entry, the dynamic allocation, the condition of the loop at
  naugraph.c:206, its exit and its entry invariant are proved in
  scratch; the loop body is in progress. One obligation (`Pass206`)
  waits on #1881's hypothesis being narrowed. Two of `updatecan`'s
  lines have rules outside train 39: naugraph.c:154 (#1899, G-U1) and
  :156 (#1897, G-U3, on #1846). The main risk is still the agreement
  between the nauty model and HexGraphIso's canonical form.
- **Quake.** Unchanged, about 10 to 14 Jan: the whole open chain is in
  train 39, as the estimate assumed. The tracker shows only each
  program's first refusing stage, so lifting one kind can expose
  others; hence the range and the low confidence.
- **Bit-fields.** About 4 Jan becomes about 5 Jan: iv-b (#1842) and
  the two PRs on it miss train 39 and must be ported onto the Quake
  chain's lowering first.
- No other area has a PR in train 39, and none has merged since train
  37; their estimates are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-29T13:18:16Z · revision
38c984a80", that is 00:18 on 30 Dec, so it reflects train 38. The page
shows 137 programs: 82 compile, 54 refused, 1 other, with 34
unblockers, each with at least one only-blocker program (40 in all;
atomics has 4, VLA 3, `fn-ptr` 2). Train 38 changed none of these
counts.

## Work in flight

At about 05:55 on 30 Dec. Priorities, in order: nauty (graphs up to
`nMax`, including more than 64 vertices, multi-word), Quake, then the
rest.

- **Landed since the last snapshot (#1844, 21:50 on 29 Dec):**
  nothing.
- **Train 39,** 36 PRs on main `38c984a8`, simulated tip `246cd5ba`.
  Every simulated head matches its PR's head now. Gate 3 is running;
  nothing has merged. It holds:
  - Quake: #1736, #1711, #1745, #1802 and #1826.
  - nauty conditions, chains and zero pointers: #1888
    (`reach_continue`, naugraph.c:219), #1792 (#1765's condition
    follow-ups), #1879 (`reach_vcg_assignChain` with HeapFrame), #1812
    (`count[i] = bmin = bmax = cnt`), #1782 (a null function pointer
    held as zero bytes, assigned), #1878 and #1883 (zero-pointer
    continuations at exact memories; PtrArm relational), #1860 and
    #1861 (zero-pointer fixtures and continuations).
  - HEAP-AMB and the heap view: #1841 (choice monotonicity), #1834
    (C1), #1852 (C2), #1853 (C3), #1854 (C4), #1870 (C5), #1869 (C1
    follow-up), #1871 (HeapNull), #1872 (G3), #1836 (follow-up 1),
    #1864 (follow-up 2), #1865 (`p = pa + i` at offset 0), #1850 and
    #1862 (raw choice exports), #1856 (A2), #1863 (nauty.c:488),
    #1868 (heap conditional and loop rules), #1837 (pointer stores
    through the heap, nauty.c:580-581) and #1845 (call arguments
    through the heap, part 1).
  - Bit-fields: #1810, #1824 and #1843 (trusted).
- **Held from train 39, for follow-ups:**
  - #1895 (gap 3, the mixed chain through the heap view): its invariant
    fix is not mechanical.
  - #1846 (call arguments through the heap, part 2) and the PRs on it,
    #1847, #1858, #1897 and #1885: its signature change breaks PRs
    that land before it.
  - #1881 (naugraph.c:206 with an ambiguous `active`): a hypothesis
    that cannot be met at nauty's line 206; the fix is in progress.
  - #1848, #1867, #1875, #1889 and #1892: duplicate declarations, to
    be removed by their owners.
  - #1873 (casts that drop qualifiers; compound assignment with a heap
    read): a path collision with #1852.
  - #1842, #1877 and #1894 (bit-fields): to be ported after the Quake
    chain.
  - #1793 and #1794 (dynamic allocation): after the train.
- **New PRs, not in train 39:** #1899 (G-U1, naugraph.c:154 through an
  uncommitted `canong`), #1901 (nauty.c:393's test operand as zero
  bytes or a stored null pointer) and #1903 (HeapInv, the heap
  invariant that discharges `free`'s premises).
- **Coming:** nested `malloc` at nauty.c:576 and :736 (its gate is
  running; not yet pushed), and the condition rules for the empty
  evaluation context (after train 39).
- **nauty proofs:** main `52a6f987` pins train 38. `refine` as in the
  notes above. The scratch proofs listed in the last snapshot
  (`shortprune`, `testcanlab`, `updatecan`, `recover`, `cheapautom`,
  `orbjoin`, and WP5's and WP4c's rows) still wait on lvcc rules.
- **Function pointers:** #1838 (the truth of a null function-pointer
  member, nauty.c:274), #1839 (nauty.c:530's `!= NULL`, on #1838) and
  #1840 (nauty.c:277's static dispatch), open, not in train 39.
- **Other open VCG PRs for nauty, not in train 39:** #1820 (store
  locations over ambiguous arguments) and #1738 (the VC generator for
  call-free functions).
- **Held:** #1631 (trusted), waiting on ledger 224 C.
- **Atomics:** #1727 and #1725, open.
- **Older open PRs:** #1238 and #1315, #1207's `extern T a[]` across
  units; #1142 (DOC); drafts #1196, #1316, #1325 and #1055; plan
  drafts #709 and #712.

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
main's head `38c984a80` (#1844, finished 22:10 on 29 Dec), and the
tracker workflow for it finished at 02:39 on 30 Dec. No nightly run has
started since the last snapshot. The full suite runs in the local gate
before each merge.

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
  emit `jcc` and direct `jmp`): open.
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
- **#1859** (`pv_ptrIdx` matches an unrelated IntsAt for a read
  through an undetermined pointer): open, filed 22:30 on 29 Dec.
- **Review follow-ups,** open: #1829 (#1828) and #1832 (#1831); filed
  since the last snapshot, all P3 coverage or rework: #1849 (bit-fields),
  #1851, #1855, #1857 and #1866 (HEAP-AMB), #1874 (#1873), #1876
  (#1875), #1880 (#1879), #1882 (#1881), #1884 (#1883), #1886 (#1885),
  #1887 (#1888), #1890 (#1889), #1891 (#1792), #1893 (#1892), #1896
  (#1895), #1898 (#1897), #1900 (#1899), #1902 (#1901) and #1904
  (#1903). No issue has been closed since the last snapshot.
- **Still open from earlier snapshots:** #1819, #1821, #1822, #1823,
  #1825, #1795, #1797, #1801, #1803, #1805, #1777, #1778, #1781, #1783,
  #1787, #1789, #1765, #1770, #1771, #1543, #1547, #1551, #1552, #1558,
  #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600, #1603,
  #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697, #1702,
  #1704, #1706, #1718, #1726, #1729, #1730, #1739, #1750 and #1754.

## Open decisions for Kim

Ledger items 224, 225, 226, 227, 228, 229, 230, 233 and 235.
