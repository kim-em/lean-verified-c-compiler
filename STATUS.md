# Status of lean-verified-c-compiler

As of 28 Dec about 02:20 AEDT, main at `54e8fd37d` (#1798, merged
02:13 on 28 Dec), after merge train 36. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d52be3b9` (Lake package `LeanCFrontend`),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`.

## Where the project stands

- **nauty** (top priority). The canonical-labelling statements are on
  main (`TrackerTheorems/NautyCanonIO/Canon.lean`) for graphs with more
  than 64 vertices: multi-word, dense. The proofs live in
  kim-em/lvcc-nauty-proofs, whose main is at `20f4bd6b`, with Spec v17,
  and pins lvcc at `d798a31e9` (train 35). Train 36 put on lvcc main
  the `c_val` fix (#1788), heap-mode `++` and `MemOK` in the call
  continuation (#1790), the `malloc`, `getchar` and `putchar` statement
  rules for canonio.c (#1804), #1765's deferred follow-ups (#1806),
  nauty.c:469's float store (#1807), members through a pointer static
  (#1808), and `free` and the tracked block's life over the tracked
  frame (#1791, #1798). Next: the bump of the proofs' lvcc pin to
  train 36's main, then the stdout identification and the startup-block
  lemma. The WP4c and WP5 rows continue.
- **VCG infrastructure** (for nauty). Open: the nested call over the
  tracked frame (#1813), `switch` (#1809), `&&`/`||` operands reading
  through a heap pointer (#1811), chained mixed assignments (#1812),
  the zero-pointer chain (#1728, #1737, #1782), the dynamic-allocation
  chain (#1784 with #1794, then #1793), #1765's condition follow-ups
  (#1792) and #1738 (the VC generator for call-free functions).
- **Quake** (second priority). Calls that return a structure in memory
  are in the C semantics; the `Lc` IR and the lowering have the
  allocating call, which the pipeline still refuses. The Q5 chain is
  #1664 (C2-low-1b-i, trusted) → #1736 (1b-ii) → #1711 (1b-iii-A) →
  #1745 (1b-iii-B-1) → #1802 (1b-iii-B-2, `x = f(args);` with the result
  returned in memory), all open. C2-low-2a is in progress. F2 (#1631) is
  held for an owner decision.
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
- **Bit-fields (M4).** BF-1 to BF-3, BF-4a (the lowering), BF-4b-i,
  BF-4b-ii, BF-4b-iii-a and iii-a-2 are on main, and train 36 added
  BF-4b-iii-b (#1785, the head of a determinate bit-field store),
  iii-c-1 (#1786, compound assignment and `++`/`--`) and iii-c-2
  (#1799, the bit-field stage in the expression match). Open:
  BF-4b-iii-d (#1810, concrete fixtures). BF-4b-iv-a is reviewed, not
  yet a PR; iv-b is paused until the Quake chain is in. The
  indeterminate store waits on an owner decision. BF-5 (admission) and
  BF-6 to BF-8 remain.
- **PIC (M6).** The GOT slice (#859): G2a is on main; the slice's
  only-blocker program on the tracker is `fnaddr`. Whether M6 is
  recorded complete with #859 open waits on an owner decision.
- **Hardening and debug information (M11).** The reproducibility
  design, the DWARF location interpreter, the line rows' read-back,
  relocated root-entry offsets and D2b1a are on main. D2a2 waits on an
  owner decision.
- **AArch64 (M13).** R0, R3, R6, R7-i, R7-ii, R5-i and R5-ii are on
  main. R5's other three PRs remain; none is open.
- **Test infrastructure.** The nightly `long` job's fix (#1800) is on
  main.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes one merge train every two to seven hours (train
35 at 21:47 to 22:06 on 27 Dec, train 36 at 01:54 to 02:13 on 28 Dec)
and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M14 specifications and Lean interop: the nauty theorem | statements on main; Spec v17 on the proofs' main; their lvcc pin at train 35; train 36's VCG rules on main; the pin bump to train 36 next; #243 and #245 open | the pin bump to train 36 about 28 Dec; the nauty proof not dated |
| M4 language slices, the `quake` row compiling | Q5 chain #1664, #1736, #1711, #1745, #1802 open; C2-low-2a in progress; C, the widenings and C2-slice remain | struct-return calls accepted about 10 to 14 Jan, low confidence |
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 volatile | c-2a-iii-3-b-1 on main; iii-3-b-2 and the flip c remain | read-modify-writes about 31 Dec, low confidence |
| M4 enums, E5 | E5a and E5b on main | done |
| M4 bit-fields | BF-4b-iii-b, iii-c-1 and iii-c-2 on main; iii-d (#1810) open; iv-a reviewed; iv-b paused until the Quake chain is in; the indeterminate store waits on an owner decision | admission about 4 Jan, low confidence |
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

Notes on the estimates:

- **nauty.** About 28 Dec for the next pin bump: the bump to train 35
  landed on the proofs' main (22:49 on 27 Dec), and train 36 has the
  rules the next steps use. The main risk is the agreement between the
  nauty model and HexGraphIso's canonical form.
- **Quake.** Unchanged: B-2 is now a PR (#1802), but the chain is still
  being ported forward and none of it is on main. The tracker shows
  only each program's first refusing stage, so lifting one kind can
  expose others; hence the range and the low confidence.
- **Bit-fields.** Unchanged: three BF-4b-iii PRs landed in train 36,
  but iv-b now waits on the Quake chain and the indeterminate store on
  an owner decision.
- Volatile, atomics, VLA, optimisation, PIC, debug information and
  AArch64 had no PR in trains 35 or 36; their estimates are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-27T11:18:32Z · revision
339550d93", that is 22:18 on 27 Dec, at #1766, the first PR of train
35; it does not yet reflect the rest of train 35 or train 36. The newest
Pages deployment is from `d798a31e9` (01:18 on 28 Dec). The page shows
137 programs: 82 compile, 54 refused, 1 other. It lists 34 unblockers,
each with at least one only-blocker program (40 in all; atomics has 4,
VLA 3, `fn-ptr` 2).

## Work in flight

At about 02:20 on 28 Dec. Priorities, in order: nauty (more than 64
vertices, dense, multi-word), Quake, then the rest.

- **Landed since the last snapshot:** train 36, 01:54 to 02:13 on 28
  Dec, 12 PRs: #1800, #1788, #1790, #1804, #1806, #1807, #1808, #1785,
  #1786, #1799, #1791 and #1798.
- **nauty:** the bump of the proofs' lvcc pin to train 36's main
  (`54e8fd37d`), then the stdout identification and the startup-block
  lemma; the WP4c and WP5 rows continue. The proofs' main is at
  `20f4bd6b`.
- **VCG for nauty:**
  - #1813 (`3b4ff07db`, `reach_vcgT_nestG`): gated, waiting for a
    train.
  - The heap-pointer local rules: review done, in the gate; not yet a
    PR.
  - #1809 (`e1e524e0b`, `switch`), #1811 (`137eb2adc`, heap reads) and
    #1812 (`50d3630f2`, chained mixed assignments).
  - The permutation-set pointer-argument rule and the store-tracking
    extension: in progress.
  - The `Kept`/next frame relation: stop round done, waiting to be
    gated.
  - The call-assign destination `stats->numorbits` (nauty.c:988): next.
  - nauty.c:693: stop round done, being rebased.
  - Chain A, the zero pointers: #1728 (`89e7aa194`), #1737
    (`1160c4966`) and #1782 (`59f44b8d7`), being ported forward.
  - Chain B, dynamic allocation: #1794 (`1fa4d426b`) combined with
    #1784 (`da621191b`), then #1793 (`2e0d66db5`), being ported
    forward.
  - #1792 (`f32dfd0fd`, the condition follow-ups): being ported
    forward.
  - Also open: #1738 (`f6087d386`).
- **Quake:** C2-low-2a is in progress. Chain E, #1664 (`5bf109f61`,
  trusted) → #1736 (`99c1b80dd`) → #1711 (`4eea1e1e6`) → #1745
  (`4f646f417`) → #1802 (`0284e066c`), is being ported forward together
  with the bit-field threading.
- **Bit-fields:** #1810 (`e91231ca8`, BF-4b-iii-d) is open; BF-4b-iv-a
  is reviewed; iv-b is paused until chain E is in.
- **Held:** #1631 (`887e81405`, trusted), for an owner decision.
- **Atomics:** #1727 (`3fb3c6a27`) and #1725 (`d09d855ae`), open.
- **Older open PRs:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`),
  #1207's `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts
  #1196 (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and
  #1055 (`92f89194a`); plan drafts #709 (`592a36476`) and #712
  (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI last passed on
`1303d4819` (#1796, finished 23:19 on 27 Dec); on main's head
`54e8fd37d` it is pending, and the runs on train 36's earlier heads were
cancelled as superseded. The nightly workflow's `long` job failed on
each of the last five nights (23 to 27 Dec); its other jobs passed. Its
fix (#1800) is on main, and the next scheduled run, about 14:17 on 28
Dec, is the first with it. The full suite runs in the local gate before
each merge.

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
  closed on 28 Dec (01:55) by #1788.
- **Filed since the last snapshot,** open, review follow-ups: #1795
  (adjp-amblow), #1797 (the tracked block's life, #1798), #1801 (#1800),
  #1803 (#1802) and #1805 (canonio's `putchar` rule, #1804).
- **Still open from earlier snapshots:** #1777, #1778, #1781, #1783,
  #1787, #1789, #1765, #1770, #1771, #1543, #1547, #1551, #1552, #1558,
  #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600, #1603,
  #1605, #1617, #1619, #1628, #1632, #1666, #1684, #1686, #1697, #1702,
  #1704, #1706, #1718, #1726, #1729, #1730, #1739, #1750 and #1754.

## Open decisions for Kim

Owner decisions are pending in the ledger.
