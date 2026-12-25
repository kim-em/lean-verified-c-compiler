# Status of lean-verified-c-compiler

As of 26 Dec about 00:40 AEDT, main at `c5ab2ad78` (#1645, merged 00:32
on 26 Dec), after merge train 25. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `ec2bbf49` (Lake package `LeanCFrontend`, #1642),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `d52be3b9`; the bump to it is local.

## Where the project stands

- **nauty.** The canonical-labelling statements are on main
  (`TrackerTheorems/NautyCanonIO/Canon.lean`), for graphs of any size,
  including more than 64 vertices (ledger 209). The general theorem's
  cell needs an `externals.toml` row naming a proofs repository, which
  waits for Kim (ledger 223). The proofs are in progress locally.
- **Quake.** Calls that return a structure in memory are in the C
  semantics, internal and external; the `Lc` IR and the lowering have
  the allocating call (C2-low-1a), which the pipeline still refuses. C2
  F1 and its test fixtures (#1641, closing #1607) are on main. F2 (#1631,
  the environment may not write a returned call's result buffer) is open
  and held for ledger 224 C. C2-low-1b-i is in progress; C2-low-1b,
  C2-low-2 and C2-slice remain.
- **Atomics (M9).** A2, A3, A5-1, A5-2, A5-1b, A5-1c-i, A5-1c-ii and
  A5-1c-iii-a (#1627) are on main. A5-1c-iii-b (#1650) and A5-3 (#1652)
  are open; A4 and A5-4a are in progress. A6 (admission) comes last, and
  #1554 must be fixed before it. Ledger 224 A asks how atomic accesses to
  volatile storage are defined at admission.
- **VLA (M9).** The progress invariants at `va` are on main through
  2b-p-2b (#1623) and 2b-p-3 (#1633). 2b-ii is in progress. #1624 is
  open and comes before the pipeline switches to `vla := true`. #1634 (a
  trusted fix: `unseqKids` keeps the stride of `vmPtrIncDec`
  unsequenced) is open.
- **Optimisation (M8).** For M3, slot promotion, the pass and its whole
  proof are on main, not enabled: M3-c-2b-i (#1626) and M3-c-2b-ii-1 to
  -3 (#1643, #1644, #1645, ending in `promote_correct`). M3-c-3a and
  M3-c-3b, which enable it, are opening as PRs.
- **Volatile (M4).** The third flip's F1 (#1639, inherited volatility in
  initialisation, fixing #1498 for scalars and arrays) and F2 (#1635) are
  on main. F3 (#1647) is open and F4 is in progress. Ledger 224 B asks
  for the flip's guarantee.
- **Enums (M4).** E5a (#1651, one-byte enums) and E5b (#1648, `va_arg`
  of an enum) are open.
- **Bit-fields (M4).** BF-1 (#1654, the IR's bit-field accesses,
  refused by selection) and BF-3 (#1646, `Typed`'s `bf` flag) are open;
  BF-2 is in progress.
- **PIC (M6).** The GOT slice (#859) is on the tracker as an unblocker
  with its only-blocker program `fnaddr` (#1640). G2a is in progress.
  Ledger 225 asks whether M6 is recorded complete with #859 open, and
  ledger 229 asks for the slice's rulings.
- **Hardening and debug information (M11).** `HARDENING.md` is refreshed
  (#1636) and the DWARF variable-location design is on main (#1638); the
  reproducibility-tests design (#1649) is open. Debug locations D2e0 and
  D2a1 are in progress. Ledgers 226, 227 and 230 are open.
- **AArch64 (M13).** The plan is refreshed (#1630) and R0 is on main
  (#1629, with #1655's fix): the pipeline names no back end. R3 is in
  progress. Ledger 228 is open.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Milestone | State | Estimated completion (AEDT) |
|---|---|---|
| M1 skeleton, M2 memory bridge, M3 first slice | done | done |
| M4 language slices, the `quake` row compiling | C2-low-1a and C2 F1 on main; F2 open, held for ledger 224 C; C2-low-1b-i in progress | about 4 Jan, low confidence |
| M4 volatile, the third flip | F1 and F2 on main; F3 open (#1647); F4 in progress | about 27 Dec |
| M4 enums, E5 | E5a (#1651) and E5b (#1648) open | about 27 Dec |
| M4 bit-fields | BF-1 (#1654) and BF-3 (#1646) open; BF-2 in progress | about 3 Jan, low confidence |
| M5 driver for real builds | trails M4 | a few days after M4 |
| M6 PIC, the exit record | #645 closed by #1334; GOT slice (#859) G2a in progress; ledger 225 | about 2 Jan if 225 keeps M6 open for #859, low confidence |
| M7 SSA and the proved allocator | done | done |
| M8 optimisation | M3's pass and proof on main; M3-c-3a and 3b opening | M3 enabled about 27 Dec; M8 about 10 Jan |
| M9 atomics | A5-1c-iii-a on main; A5-1c-iii-b and A5-3 open; A4 and A5-4a in progress | about 8 Jan |
| M9 VLA | 2b-p-3 on main; 2b-ii in progress; #1624 before the switch; #1634 open | about 5 Jan |
| M10 concurrency | waits on M9's atomics | not dated |
| M11 hardening and debug information | designs on main (#1636, #1638), #1649 open; D2e0 and D2a1 in progress | late Jan, low confidence |
| M12 real code at scale | shared `libc.so` statement on main, unproved | not dated |
| M13 AArch64 | R0 on main (#1629); R3 in progress | not before February, low confidence |
| M14 specifications and Lean interop | nauty statements on main; the nauty cell waits for ledger 223; #243 and #245 open | the nauty cell not dated until ledger 223 |

Notes on the estimates:

- **Quake.** The date assumes ledger 224 C is answered b (land F2's
  mark now). Answer a (redesign F2 outside `Mem`) moves it later. The
  tracker shows only each program's first refusing stage, so lifting one
  kind can expose others; hence the low confidence.
- **nauty.** The main risk in the proof is the agreement between the
  nauty model and HexGraphIso's canonical form.
- **Volatile.** The date assumes ledger 224 B is answered a.
- **Atomics, VLA and optimisation.** Unchanged: trains 24 and 25 landed
  what each row expected.
- **M6, M11 and M13** are now staffed, so they have dates for the first
  time; each rests on open ledger entries (225 and 229; 226, 227 and
  230; 228).

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-25T09:16:47Z · revision
6708021bd", that is 20:16 on 25 Dec; `6708021bd` is #1625 (after train
23). It shows 135 programs: 80 compile, 54 refused, 1 other. A tracker
run on `f3f7616e9` (train 24) has been in progress since 22:32, and one
on `3575e18b8` (train 25) has been pending since 00:30.

## Work in flight

Open PRs and local work, at about 00:40 on 26 Dec:

- **Landed since the last snapshot:**
  - train 24, 21:31 to 21:33 on 25 Dec: #1623 (VLA 2b-p-2b), #1626
    (M3-c-2b-i) and #1627 (A5-1c-iii-a);
  - train 25, 00:09 to 00:32 on 26 Dec: #1629 (M13 R0), #1630 (M13
    plan), #1633 (VLA 2b-p-3), #1635 (volatile F2), #1636 (HARDENING.md),
    #1637 (#1610's manifest fix), #1638 (D2 design), #1639 (volatile
    F1), #1640 (the GOT unblocker on the tracker), #1641 (C2 F1
    fixtures), #1642 (the lean-c-frontend pin bump to `ec2bbf49`),
    #1643, #1644 and #1645 (M3-c-2b-ii), and #1655 (a mutation-check
    fix for #1629).
- **Open:**
  - #1654 (`b6ca03d02`), bit-fields BF-1, untrusted;
  - #1652 (`5b93fbc7b`), atomics A5-3, trusted;
  - #1651 (`94384be45`), enums E5a, trusted;
  - #1650 (`e36f70504`), atomics A5-1c-iii-b;
  - #1649 (`ac89787d8`), the M11 reproducibility-tests design;
  - #1648 (`9a93f1fa4`), enums E5b, trusted;
  - #1647 (`70aab4153`), volatile F3, untrusted;
  - #1646 (`9068d7c43`), bit-fields BF-3, trusted;
  - #1631 (`887e81405`), Quake C2 F2, trusted, held for ledger 224 C.
- **In progress, not yet PRs:**
  - optimisation M3-c-3a and M3-c-3b (opening now);
  - atomics A4 and A5-4a;
  - volatile F4;
  - VLA 2b-ii;
  - Quake C2-low-1b-i;
  - bit-fields BF-2;
  - M11 debug locations D2e0 and D2a1;
  - the GOT slice's G2a (#859);
  - M13 AArch64 R3;
  - the lean-c-frontend pin bump to `d52be3b9`;
  - #1610's remaining test-infrastructure fixes;
  - the nauty proofs, local until ledger 223 is decided;
  - merge train 26.
- **Priorities,** in order: nauty (theorem scope n > 64), Quake, then
  #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI passed on
`85baceab9` (the first of train 25), `f3f7616e9` and `cee1366b8` (train
24); it is in progress on `3575e18b8` and pending on `c5ab2ad78`. The
full suite runs in the local gate before each merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main
  (`Main/ToImage.lean`, `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `ec2bbf49` (#1642; lean-c-frontend #625 is
  closed). Its main is at `d52be3b9`; that bump is local.
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open, no PR; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open, no PR; the shared-object variant
  comes with the `-shared` slice.
- **#859** (the GOT slice): open; on the tracker (#1640); G2a in
  progress; ledgers 225 and 229.
- **#1242** (varargs 1b): open; `va_arg`, `va_copy` and the any-reading
  rule are on main, and automatic `va_list` initialisers are refused.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1498** (`Step.initZero` and volatile members): open; #1639 fixed
  the scalar and array cases.
- **#1370** (completeness limits of the first volatile flip) and
  **#1004** (volatile `float` and `double`): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before atomics are admitted.
- **#1610** (theorem-ast `--check` rejections): open; #1637 fixed the
  inherited `BENCH_MANIFEST` case, and the review's further findings
  (25 Dec, 21:11) are in progress.
- **#1624** (VLA, before the switch to `vla := true`) and **#1634**
  (`unseqKids` and `vmPtrIncDec`'s stride): open.
- **#999** (DOC findings): open.
- **Closed since the last snapshot:** #592 (relro-readonly), #1607 (by
  #1641) and #1653 (initialisation of a scalar member of a volatile
  object, filed on 25 Dec and closed on 26 Dec).
- **Filed since the last snapshot,** open: #1628 (A5-1c-iii-a test
  coverage), #1632 (C2 F2 follow-ups) and #1634.
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584, #1585, #1591, #1596, #1600,
  #1603, #1605, #1617 and #1619.

## Open decisions for Kim

- **223:** create `kim-em/lvcc-nauty-proofs` (public, Apache-2.0) to
  hold the nauty theorem's proofs?
- **224:** the 25 Dec guarantee digest, blocks A (atomics on volatile
  storage), B (the third volatile flip), C (the struct-return buffer and
  F2's write mark), E (unions), F (varargs) and G (enums).
- **225:** record M6 complete with #859 open, or keep it open until
  #859 lands?
- **226:** M11 hardening, four guarantee questions.
- **227:** file three companion-repository requests for M11?
- **228:** file the M13 upstream requests in lean-verified-asm and
  Kraken?
- **229:** the GOT slice's asm relaxation request and its `-fPIC`
  rulings.
- **230:** where the values a debugger shows are promised correct.
