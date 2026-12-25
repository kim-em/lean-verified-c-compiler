# Status of lean-verified-c-compiler

As of 25 Dec about 19:00 AEDT, main at `905b4d49d` (#1622, merged 18:59
on 25 Dec), after merge train 23. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `ec2bbf49`; the bump to it is local and
waits on lean-c-frontend #625.

## Where the project stands

- **nauty.** The canonical-labelling statements are on main
  (`TrackerTheorems/NautyCanonIO/Canon.lean`). They are built with
  `WORDSIZE=64` and no `MAXN`, so nauty sizes its arrays at run time and
  graphs with more than 64 vertices are in scope (ledger 209). The
  general theorem's cell needs an `externals.toml` row, which names a
  proofs repository, and that repository waits for Kim (ledger 223).
  The proofs are in progress locally. The tracker area now runs after
  the theorems area and reads its verified nauty record (#1621, closing
  #1599).
- **Quake.** Calls that return a structure in memory, internal (C2-int)
  and external (C2-ext), are in the C semantics. The `Lc` IR and the
  lowering have the allocating call (C2-low-1a), which the pipeline still
  refuses. C2 F1 and the exposeFrags removal (#1615) are on main. F2
  (the environment's write mark after a call returns) is ready and held
  for ledger 224 C. Left after it: C2-low-1b, C2-low-2 and C2-slice.
- **Atomics (M9).** A2, A3, A5-1, A5-2, A5-1b, A5-1c-i and A5-1c-ii
  (#1618) are on main. A5-1c-iii-a is in progress, and A5-3, A5-4 and A6
  (admission) come after A5-1c. Ledger 224 A asks how atomic accesses to
  volatile storage are defined at admission.
- **VLA (M9).** 2a, 4a-iii, 2b-p-0, 2b-i, `boundObjOk`, 2b-p-1 and
  2b-p-2a are on main. 2b-p-2b (#1623) is open, and 2b-p-3 (#1584) is in
  progress. #1624 (`Typed` at `vla := true` must admit every VLA-free
  program that `vla := false` admits) is an exit criterion for switching
  the pipeline to `vla := true`.
- **Optimisation (M8).** B3 is complete. For M3, slot promotion, SSA
  construction (M3-a), the checker (M3-b), the selection (M3-c-1) and
  the pass (M3-c-2a, #1616) are on main, not enabled. The pass's proof,
  M3-c-2b-i and M3-c-2b-ii, is in progress, and M3-c-3 enables it.
- **Volatile (M4).** iii-2d is on main, ending with 2d-2d (#1622), the
  entries of functions with volatile parameters. The third flip, F1 to
  F4, is in progress; ledger 224 B asks for its guarantee.
- **Enums (M4).** E3-i, E4, E3-ii and E3b are on main. E5 (one-byte
  enums, `va_arg` of an enum, `_Atomic enum`, enum bit-fields) is next,
  with no one on it.
- Milestones 6 (its exit record), 11 and 13 have no one on them.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate. It assumes the pace of the last trains, one merge train every
two to four hours, and rests on the work in flight below.

| Item | State | Estimated completion (AEDT) |
|---|---|---|
| M4 language slices, and the `quake` row compiling | C2-int, C2-ext, C2-low-1a, C2 F1 and the exposeFrags removal on main (#1544, #1568, #1592, #1606, #1615); F2 held for ledger 224 C; then C2-low-1b, C2-low-2 and C2-slice | about 4 Jan, low confidence |
| nauty tracker theorem cells (statements on main) | the general theorem's cell waits for the proofs repository (ledger 223), then the proof and one trusted `externals.toml` PR | not dated until ledger 223 |
| M9 atomics | A5-1c-ii on main (#1618); A5-1c-iii-a in progress | about 8 Jan |
| M9 VLA | 2b-p-2b open (#1623); 2b-p-3 (#1584) in progress; #1624 before the switch | about 5 Jan |
| M8 optimisation | M3-c-2a on main (#1616); M3-c-2b-i and 2b-ii in progress; M3-c-3 enables | about 10 Jan |
| M4 volatile, the third flip | iii-2d complete (#1622); F1 to F4 in progress | about 28 Dec |
| M4 enums | E3b on main (#1614); E5 next | E5 not staffed |
| M6 PIC, the exit record | #645, its last listed item, closed by #1334; exit not recorded | not staffed |
| M11 hardening and debug information | `-g` series on main; no PR | not staffed |
| M13 AArch64 | no PR | not staffed |

Notes on the estimates:

- **Quake.** The date assumes ledger 224 C is answered b (land F2's
  mark now). Answer a (redesign F2 outside `Mem`) moves it later. The
  tracker shows only each unit's first refusing stage, so lifting one
  kind can expose others; hence the low confidence.
- **nauty.** The cell's date depends on ledger 223 and on the
  proof, whose main risk is the agreement between the nauty model and
  HexGraphIso's canonical form.
- **VLA.** #1624 adds work before the switch to `vla := true`; the date
  is unchanged but at risk.
- **Volatile.** The date assumes ledger 224 B is answered a.
- **Atomics and optimisation.** Unchanged: trains 22 and 23 landed what
  each row expected.
- **Milestones not in the table.** M1, M2, M3 and M7 are done. M5
  trails M4 by a few days. M10 waits on M9's atomics. M12 (musl; shared
  `libc.so` statement on main, unproved) and M14 (the tracker theorems
  and C function specifications) are unchanged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-25T03:48:51Z · revision
9323454a4", that is 14:48 on 25 Dec; `9323454a4` is #1602 (train 20).
A tracker run on `f7ed0389e` (#1620) has been in progress since 16:35,
and one on `cf746dfc5` (train 22) has been pending since 18:34.

## Work in flight

Open PRs and local work, with heads at about 19:00:

- **Landed since the last snapshot:**
  - train 22, 17:13 to 17:17 on 25 Dec: #1615 (Quake exposeFrags
    removal), #1616 (M3-c-2a) and #1618 (A5-1c-ii);
  - train 23, 18:57 to 18:59 on 25 Dec: #1621 (the tracker area runs
    after theorems, closing #1599) and #1622 (volatile iii-2d-2d).
- **Open:** VLA 2b-p-2b (#1623, `f2484a770`, untrusted), `SInvAt` at
  `va` and `progress_vla`.
- **In progress, not yet PRs:**
  - the volatile third flip, F1, F2, F3 and F4;
  - atomics A5-1c-iii-a;
  - optimisation M3-c-2b-i and M3-c-2b-ii, the pass's proof;
  - VLA 2b-p-3;
  - Quake F2, held for ledger 224 C;
  - the lean-c-frontend pin bump to `ec2bbf49`, waiting on
    lean-c-frontend #625 (escape diagnostic columns in macro-expanded
    and spliced literals);
  - the #1610 manifest fix (the theorems fetch obeys an inherited
    `BENCH_MANIFEST`);
  - the nauty proofs, local until ledger 223 is decided.
- **Priorities,** in order: nauty (theorem scope n > 64), Quake, then
  #243 and #245.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 (`592a36476`) and #712 (`ac5b62d62`).

**Hosted CI.** Main runs only the essentials (#1265). CI is pending on
`905b4d49d` and in progress on `26056c596`; it passed on `0eb392cdf`
and `cf746dfc5`. The full suite runs in the local gate before each
merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec (15:09).
  `CImplements.toImage` (#240) is proved on main
  (`Main/ToImage.lean`, `compile_toImage`).
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `3e8cb26e` (#1521); its main is at
  `ec2bbf49`. The bump is local and waits on lean-c-frontend #625
  (open).
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open, no PR; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open, no PR; the shared-object variant
  comes with the `-shared` slice.
- **#1242** (varargs 1b): open; `va_arg` (#1490), `va_copy` (#1502) and
  the any-reading rule (#1550) are on main, and automatic `va_list`
  initialisers are refused (#1569).
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1370** (completeness limits of the first volatile flip), **#1004**
  (volatile `float` and `double`) and **#1498** (`Step.initZero` zeroes
  a volatile member with no event; fixed in the third flip's F1): open.
- **#1554** (`addrTaken` misses direct atomic assignments): open; must
  be fixed before atomics are admitted (A5-4).
- **#1610** (theorem-ast `--check` rejections not checked to come before
  any compile; its latest comment adds the `BENCH_MANIFEST` P2): open;
  the manifest fix is in progress.
- **#999** (DOC findings): open.
- **Closed since the last snapshot:** #1580 (by #1613) and #1599 (by
  #1621).
- **Filed since the last snapshot:** #1624 (VLA exit criterion, above),
  open.
- **Still open from earlier snapshots:** #1543, #1547, #1551, #1552,
  #1558, #1567, #1573, #1578, #1579, #1584 (VLA 2b-p-3), #1585, #1591,
  #1596, #1600, #1603, #1605, #1607, #1617 and #1619.

## Open decisions for Kim

- **223:** create `kim-em/lvcc-nauty-proofs` (public, Apache-2.0) to
  hold the nauty theorem's proofs? Open.
- **224:** the 25 Dec guarantee digest, blocks A (atomics on volatile
  storage), B (the third volatile flip), C (the struct-return buffer and
  F2's write mark), E (unions), F (varargs) and G (enums). Open.
