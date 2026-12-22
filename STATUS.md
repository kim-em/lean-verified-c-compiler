# Status of lean-verified-c-compiler

As of 2026-12-23 about 04:25 AEDT, main at `75cfb19f1` (#1425, merged
04:19), after merge train 4. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`. lean-c-frontend's main is at `48c955a2`.

## Milestones

Milestones as in PLAN.md, *Milestones*. Every date is an estimate: each
assumes the current pace on main and rests on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 6–12 Jan |
| 5 | Driver for real builds | in progress | 8–14 Jan |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; #645, its last listed item, closed by #1334) | no open work; exit not yet recorded |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 17–31 Jan, low confidence |
| 9 | Further language slices | in progress | 10–20 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 20 Jan – 3 Feb |
| 11 | Hardening and debug information | in progress | 7–17 Jan |
| 12 | Real code at scale | in progress | static musl profile 14–24 Jan; shared `libc.so` 24 Jan – 7 Feb, low confidence |
| 13 | AArch64 | not staffed | 3–17 Feb, if staffed by about 27 Dec |
| 14 | C function specifications and Lean-toolchain interop | in progress | 10–20 Jan, low confidence |

Basis for each estimate:

- **4.** Volatile scalars: the c-2a-iii chain through iii-2e is on main
  (train 4); iii-2f (#1433) is in train 5, and the flip (c-2c, #1387,
  draft) should go green in about 10–16 h. Enums: E1a, E1b and E2b
  (#1280, #1332, #1351) are in train 5; E2a, E2c, E3a and E4 have no PR.
  Varargs 1b-ii (#1378) is in train 5. fn-ptr F3c and F3d are on main
  (train 4); F3e (#1356) is re-merged for train 5.
- **5.** Trails milestone 4 by a few days. It also needs the `-fcommon`
  driver flag (#1055, draft, after the Q7 stack) and #1135 PR 2 (#1417,
  train 5).
- **6.** #645 (PIC D4, after the start), the part PLAN.md lists as
  remaining, closed when #1334 merged (01:05, 23 Dec). No milestone-6 PR
  is open.
- **8.** Only constant folding is on main (#863). No optimisation PR is
  open.
- **9.** VLA/alloca semantics (4a, pre-7b) and atomics A1 are on main.
  No VLA lowering, atomics A2–A8, TLS, inline-asm or complex PR is open.
- **10.** Waits on milestone 9's atomics.
- **11.** The `-g` series (D1a to D1b3b-ii) is on main. No M11 PR is open.
- **12.** On main: the loader's writes (#1301), private loader data
  objects (#1333, B(iii)), per-object read-only checks (#1381, B(iv)a)
  and `Component.extSyms` (#1382, B(iv)b). The shared-`libc.so` statement
  (Theorem 2D) is drafted and awaits Kim (ledger 205); it is not provable
  for today's compiler until the PIC step routes libc's internal calls
  through the public symbol.
- **13.** Not staffed.
- **14.** #240's statements are on main (S1, #1350). Both are proved in
  open PRs (see #290 in *Issues of interest*). The rest of the milestone (#1181, #243,
  #245, #238) has no open PR.

Targets that are not PLAN.md milestones (estimates, from about
04:25 on 23 Dec):

| Target | Milestone work it rests on | Estimated |
|---|---|---|
| nauty: geng, dreadnaut sparse, dreadnaut dense compile | 4 (volatile) | 23 Dec 16:00 – 24 Dec 00:00 |
| nauty: countg and pickg | 4 (fn-ptr F3c, #1326) | compile on main (#1326); full build waits on the volatile flip and #1336 |
| #290: `CImplements.toImage` (#240) proved on main | 14 | 23 Dec 10:00–16:00 |
| Quake Q5 (structure results in memory) | 4 | 26–27 Dec |
| Quake Q7 (`.comm`, commons) | 5 | 25–26 Dec |
| Subobject pointers S2a (design #1037) | none named | 25–26 Dec |

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-22T14:03:38Z · revision
f2102ae5b", that is 01:03 on 23 Dec, on main as of #1331. A tracker run on
`a386bf0b5` (#1350) has been running since 02:16, and one on `0302dcd62`
(#1416) is pending; runs on the other train-4 merges were skipped.

On that page, 65 of 125 programs compile and 60 are refused. The kinds
with the most only-blocker programs:

- volatile: 4 (the three nauty rows and ticks)
- atomics: 4 (lean-binarytrees, lean-deriv, lean-rbmap, refcount)
- vla: 3 (bg-fannkuchredux, bg-spectralnorm, pascal)
- fn-ptr: 2 (inih, sentinel)
- aggregates: 2 (embench-depthconv, tagsort)
- enums-abi: 2 (coremark, lights)
- common: 2 (quake, tentative)

The page shows only the first refusing stage of each unit, so lifting one
kind can expose others.

## nauty

Status issue: #1424. The page shows all three rows (geng, dreadnaut
sparse, dreadnaut dense) blocked only by volatile: the external `volatile
int nauty_kill_request`.

- **Volatile** is the only blocker of the tracker rows. With that
  `volatile` removed (#1424, main 982d376c9 plus #1336), all 37 nauty
  checks that link pass, and the tracker's dreadnaut scripts give output
  byte-identical to a gcc build. A local build of the flip (#1387)
  compiles geng byte-identical to gcc. The flip leaves draft once iii-2f
  (#1433) is on main and its non-vacuity instance exists (in progress).
- **Function addresses in non-PIE builds:** #1336 (train 5) moves the
  guard to the link, which lets 9 units compile (#859 stays open).
- **Link time:** the dreadnaut link is down from about 1100 s to 324 s
  (#1345, on main), under the tracker's 900 s timeout.
- **countg and pickg** (not tracker rows) compile on main: #1326 does what
  #1429 asked. With `-Dvolatile=` and `-fPIE -pie` standing in for the
  volatile and non-PIE blockers, all 15 of their `runalltests` checks
  match gcc. The full build waits on the volatile flip and #1336.
- **noreturn shadowing:** #1423 (train 5) fixes #1422 (four nauty units
  that name a parameter or local `abort`).

Estimates: the three rows compile 23 Dec 16:00 – 24 Dec 00:00 (the flip
goes green, then train 5); countg and pickg with them.

## Quake

The `quake` row (WinQuake, 68 units) is refused at the driver, because
lean-cc refuses `-fcommon`.

- **Q7, `-fcommon` (#1077).** The stack #1119 (PR 3, the statement),
  #1184, #1231, #1327 (4a), #1358, #1384, #1391 (4b), #1399, #1406,
  #1415, #1413, #1420, #1430 (4c-1), #1402 and #1409 (4c-2a, 4c-2b) is in
  train 5; #1119 needs a main merge for a lakefile conflict. Next: 4c-2c in two
  parts, (a) the data image (#1435, draft) and (b) the `srcAt`
  restatement, about 1 day, then 4c-3. Then the driver flag (#1055, draft). Estimate 25–26 Dec.
- **Q5, structure results in memory.** The C chain #1030 → #1201 → #1294
  → #1043 goes first in train 5, with C1b-ii #1360 → #1397 → #1408
  (draft). Next: C1b-ii-b 2b (#1434, draft, about 1 day), then 2c and
  PR 4. Estimate
  26–27 Dec.
- **Enums.** #1280 → #1332 → #1351 (E1a, E1b, E2b) in train 5; E2a, E2c,
  E3a and E4 have no PR.
- **fn-ptr.** F3c and F3d are on main; F3e (#1356) is in train 5.
- **Varargs.** 1b-ii (#1378) in train 5.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

## Work in flight

- **Train 5, being prepared**, in this order where stacked:
  - #1030 → #1201 → #1294 → #1043 (#1132; Quake Q5 C chain), first;
  - #1280 → #1332 → #1351 (enums E1a, E1b, E2b);
  - #1360 → #1397 → #1408 (Quake Q5 C1b-ii-a, C1b-ii-b-1, C1b-ii-b 2a;
    #1408 is a draft);
  - #1336 (non-PIE function addresses, #859 step) and #1378 (varargs
    1b-ii);
  - #1377 → #1419 → #1421 (#240 S2, S3, S4; #1421 is a draft);
  - the Q7 stack #1119 … #1430 (see *Quake*), after a main merge;
  - #1373 (S2a-0) and #1407 (S2a P3);
  - #1423 (#1422, noreturn shadowing) and #1417 (#1135 PR 2, GNU fold
    guards);
  - #1433 (volatile iii-2f);
  - #1356 (fn-ptr F3e), re-merged after its last review round.
- **In review or being implemented:**
  - #1411, S2a P1, Codex round 3; then S2a P4 (no PR yet);
  - #1387 (draft), volatile c-2c flip: its non-vacuity instance;
  - Quake C1b-ii-b 2b: #1434 (draft, on #1408);
  - Q7 4c-2c: (a) the data image is #1435 (draft, on #1430); (b) the
    `srcAt` restatement has no PR yet.
- **Also open.**
  - #1238 → #1315 (#1207, `extern T a[]` across units).
  - #1142 (COMMONS.md follow-up, DOC).
  - #1086 (d72-unions U1) stays open until union PR B.
  - #1196 (draft, tracker theorems PR 2b) has a merged base branch.
  - #1316 and #1325 (drafts, merge-gate S3 and S3a).
  - #709 (aggregates plan) and #712 (fn-ptr plan) are drafts.

**Hosted CI.** Main runs only the essentials (#1265). The CI run on `75cfb19f1` is pending. The full
suite runs in the local gate before each merge.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the gap where lean-cc is less defined
than C17 for unsequenced accesses through union pointers that the
environment hands over).

## Issues of interest

- **#290** (priority; from verified_extern): open. Lean-cc's AST-only
  image check (#648, #662), `lvcc-compile` (#483), foreign `PT_TLS` (#532)
  and PIE linking are on main. What remains is `CImplements.toImage`
  (#240):
  - S1, the statements `ToImageStatement` and the invariant-relative
    `ToImageFromStatement`, is on main (#1350);
  - the Sem split lemmas (#1375) are on main (train 4);
  - #1377 (S2, `image_safe`) → #1419 (S3, `compile_toImage`) → #1421
    (S4, draft, `compile_toImageFrom`) prove both statements, and are in
    train 5.

  Estimate: both proved on main 23 Dec 10:00–16:00. The issue's last
  comment (01:38, 23 Dec) reports S1.
- **#36** (environment activity between top-level calls): open.
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29).
  Main pins lean-c-frontend at `d4fe3bf7` (pin bump 4, #1168).
  lean-c-frontend's own main is at `48c955a2`.
- **#1181** (from lean-c-ffi-proofs): open, no PR. It asks for
  `CImplementsFrom.topLevel_entry`.
- **#243** (lean-cc as Lake's C compiler): open. It needs `lean.h`, so it
  comes after milestone 9's atomics.
- **#245** (symbol visibility): open. The shared-object variant comes with
  the `-shared` slice.
- **#238** (contract libraries): open, and PR 3a has no PR.
- **#859** (function addresses in non-PIE builds): open; #1336 is a step.
- **#987** (an environment object declared only with an enumerated type
  has an unconstrained block size): open. Enums E1b (#1332) fixes it.
- **#1207** (`extern T a[]` across units, the MMIO idiom): open. PR 1 is
  #1238 and PR 2 is #1315.
- **#1242** (varargs 1b): open. 1b-i is on main; 1b-ii is #1378.
- **#1370** (lifting the completeness limits of the first volatile flip):
  open.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.

## Open decisions for Kim

- **205:** the `Correctness.lean` text of statement B (Theorem 2D), the
  guarantee for a program run against the shared musl `libc.so`.
