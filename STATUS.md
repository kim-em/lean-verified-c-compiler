# Status of lean-verified-c-compiler

As of 2026-12-22 about 19:45 AEDT, main at `eb75e7bf7` (#1305, merged
18:17). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`. lean-c-frontend's main is at `0a13a72c`.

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
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 25–28 Dec, at risk |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 17–31 Jan, low confidence |
| 9 | Further language slices | in progress | 10–20 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 20 Jan – 3 Feb |
| 11 | Hardening and debug information | in progress | 7–17 Jan |
| 12 | Real code at scale | in progress | static musl profile 14–24 Jan; shared `libc.so` 24 Jan – 7 Feb, low confidence |
| 13 | AArch64 | not staffed | 3–17 Feb, if staffed by about 27 Dec |
| 14 | C function specifications and Lean-toolchain interop | in progress | 10–20 Jan, low confidence |

Basis for each estimate:

- **4.** The enum chain sets the date: E1a (#1280), then E1b, E2a to E2c,
  E3a and E4. That is about 8 working days with two agents, starting about
  23 Dec. Volatile scalars (c-2c) land about 30 Dec, and varargs 1b, the
  struct-result chain and fn-ptr F3c–F3e run alongside.
- **5.** Trails milestone 4 by a few days. It also needs the `-fcommon`
  driver flag (#1055, after #1077) and #1135 PR 2.
- **6.** #645 (PIC D4, after the start) is all that is left, and no #645
  PR is open on origin.
- **8.** Only constant folding is on main (#863, 20 Dec). No optimisation
  PR is open. Host runtimes on the tracker range from about 1× to 8× gcc
  `-O1`.
- **9.** VLA/alloca semantics PRs (4a, pre-7b) and atomics A1 are on main.
  No VLA, atomics A2–A8, TLS, inline-asm or complex PR is open.
- **10.** Waits on milestone 9's atomics.
- **11.** The `-g` series (D1a to D1b3b-ii) is on main. No M11 PR is open,
  and S2a waits on milestone 9's VLA IR.
- **12.** The binding across images (#1268), the shared inventory (#1270,
  #1284) and multi-range code (#1291) are on main. Next: the loader's
  writes (#1301, gated) and B(iii) (#1304, issue). The Theorem 2D draft has
  not yet gone to Kim. No musl test counts as evidence until a correctness
  theorem covers weak-alias links (`WF.noFunAttrs`).
- **13.** Not staffed.
- **14.** Tracker theorems PRs 3, 4a and 4b are on main (#1285, #1293,
  #1297), and 4c-i is #1313 (train 1). The long pole is
  `CImplements.toImage` (#240), which waits on #36. Neither has a PR.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-22T06:28:05Z · revision
fed4012b6", that is 17:28 on 22 Dec, on main as of #1291. The newest Pages
deployment is from 18:24. A tracker run on `eb75e7bf7` has been queued
since 19:07.

On that page, 65 of 125 programs compile and 60 are refused. 45 refused
programs have a single blocker kind. The kinds with the most only-blocker
programs:

- volatile: 4 (the three nauty rows and ticks)
- atomics: 4
- vla: 3
- fn-ptr: 2 (inih, sentinel)
- aggregates: 2
- enums-abi: 2 (coremark, lights)
- common: 2 (quake, tentative)

The page shows only the first refusing stage of each unit, so lifting one
kind can expose others.

## nauty

The page shows all three rows (geng, dreadnaut sparse, dreadnaut dense)
blocked only by volatile. The scout's run found three blockers:

1. **Volatile.** One external `volatile int nauty_kill_request`. This is
   geng's only blocker. The chain runs in this order:
   1. #1320 (`5664c3b5b`, c-2a-iii-2b, Codex fixes)
   2. a small trusted PR that refuses volatile read-modify-write
   3. a reduced iii-2b-1
   4. iii-2c
   5. c-2c, the flip that admits volatile scalar globals

   c-2b-ii (startup coverage) runs in parallel. Volatile read-modify-write
   is lifted later (iii-3).
2. **Function addresses in non-PIE builds** (#859, open). There are 26
   sites in dreadnaut.c. The fix being implemented drops the compile-time
   non-PIE refusal and keeps the link-time check. No PR is open yet.
3. **Link time.** The dreadnaut link takes about 1100 s, over the
   tracker's 900 s timeout, because of a quadratic in `ifaceOf` and
   `unitSyms`. The fix being implemented is proved `@[csimp]` fast versions
   of these computations. No PR is open yet.

Estimates:

- **geng compiles** 29 Dec – 2 Jan, gated by the volatile chain (five
  sequential PRs, about 1–2 days each).
- **dreadnaut, sparse and dense,** 30 Dec – 2 Jan. It is gated by the same
  chain; #859 and the link-time fix should land before it.

## Quake

The `quake` row (WinQuake, 68 units) is refused at the driver, because
lean-cc refuses `-fcommon`. In a scratch run behind `-fcommon` (not on the
page), 13 of 68 units compile. Enums dominate: `qboolean` causes 4178 of
the 4179 struct-member refusals and the 1622 enum-type refusals.

The chains that remain:

- **`-fcommon`.**
  - In landing: #1119 (`818da6f00`, draft, Q7 PR 3, the statement, whose
    text Kim approved in ledger 189), then #1184 (`eac6ad6fa`, stacked) and
    #1231 (`1557b200d`, stacked).
  - Then #1077 (issue, Q7 PR 4, stages 4a to 4c), then #1055 (`92f89194a`,
    draft, the driver flag).
  - #1142 (`4e5d7f71d`) is the COMMONS.md follow-up (DOC).
- **Enums.** #1280 (`dcd8f173e`, E1a) waits for #1238 (`b84931bd4`). Then
  E1b (sizes) and E2b (conversions) in parallel, then E2a, E2c, E3a
  (intake admission, which clears all enum refusals) and E4 (enum members).
  None of these has a PR yet.
- **Struct results in memory (21 sites).** #1043 (`7addcf906`, draft)
  waits for #1294. Then C1b-i, C1b-ii and C2.
- **fn-ptr (71 diagnostics not caused by enums).**
  - F3c (floats in signatures) is #1326 (`699944274`), in review round 1.
  - F3e (unprototyped pointees) and F3d (variadic pointees) follow.
- **Varargs.** `va_start` and `va_end`, stages 1b-i and 1b-ii of #1242
  (26 diagnostics).
- **A no-argument unprototyped call** (2 diagnostics): one PR.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

Estimate: Quake compiles (linked, not run) 5–14 Jan. The `-fcommon` chain
should land by about 29 Dec. The enum chain (about 8 working days with two
agents) and the struct-result chain set the date. The range is wide
because the scratch run shows only each unit's first refusing stage.

## Work in flight

Heads are the live PR heads from gh at about 19:45. Drafts are marked;
every other PR is ready for review. Review and gate states are the
coordinator's.

- **Merge trains.**
  - Train 1, gating: #1269 (`9c1079d52`, union admission A2, B1) and #1313
    (`818eabb0a`, stdio 4c-i).
  - Train 2 follows: #1299 (`5a96e45dc`, stdio tests), #1309
    (`478e0731e`, a union's volatile array member, c17-1296-1), #1301
    (`aef9c926a`, the loader's EnvOp writes, gated) and #1322
    (`e60128480`, #839 docs).
- **#1132 batch.** #1030 (`ab2f6a6af`, C2b), #1201 (`fc0c4e104`) and
  #1294 (`3e8d338c5`, C2c, Codex round 6) land together.
- **#839, indeterminate pointers** (ledger 203 a). #1322 (docs), then
  #1323 (`add42fed4`, S1, gate green on #1322's branch). S2 is in progress,
  then S3.
- **Subobject pointers** (design #1037, on main). S0 is on main (#1305).
  S1 is #1319 (`56b8a1b74`), gating.
- **#1207 PR 2.** #1315 (`2460ae84c`, on #1238's branch) follows #1238.
- **musl shared libc.** #1301 (in train 2), then B(iii) (#1304).
- **Merge gate.** S3 is #1316 (`f4c604c48`, draft, lakefile roots), with
  S3a in #1325 (`6ab76d8de`, draft).
- **Benchmarks.** The broad run and `bench/run-all.sh` are on main
  (#1147). Next: #1266 (issue), size parameters for 23 sub-millisecond
  classics.
- **Also open.**
  - #1086 (`707649c9b`, d72-unions U1) stays open until union PR B.
  - #1196 (`6be74db26`, draft, tracker theorems PR 2b) has a merged base
    branch.
  - #709 (aggregates plan) and #712 (fn-ptr plan) are drafts.

**Hosted CI.** Main runs only the essentials (#1265). The CI run on
`eb75e7bf7` passed (finished 19:07). The full suite runs nightly and in
the local gate before each merge.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the gap where lean-cc is less defined
than C17 for unsequenced accesses through union pointers that the
environment hands over).

## Issues of interest

- **#290** (priority; from verified_extern): open. What remains is
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open, and neither has a PR. The
  estimate is milestone 14's, 10–20 Jan. The last comment on the issue was
  at 00:42 on 19 Dec. It says that `lvcc-compile` (#483), foreign `PT_TLS`
  (#532) and PIE linking with Lake/lld are merged, and that the issue stays
  open until the AST-only image check and `toImage` land.
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29).
  Main pins lean-c-frontend at `d4fe3bf7` (pin bump 4, #1168).
  lean-c-frontend's own main is at `0a13a72c`.
- **#1181** (from lean-c-ffi-proofs): open, no PR. It asks for
  `CImplementsFrom.topLevel_entry`.
- **#243** (lean-cc as Lake's C compiler): open. It needs `lean.h`, so it
  comes after milestone 9's atomics.
- **#245** (symbol visibility): open. The shared-object variant comes with
  the `-shared` slice.
- **#238** (contract libraries): open, and PR 3a has no PR.
- **#859** (function addresses in non-PIE builds): open, being
  implemented (see *nauty*).
- **#987** (an environment object declared only with an enumerated type
  has an unconstrained block size): open. Enums E1b fixes it.
- **#1207** (`extern T a[]` across units, the MMIO idiom): open. PR 1 is
  #1238 and PR 2 is #1315.
- **#1242** (varargs 1b): open, staffed as 1b-i and 1b-ii.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.

## Open decisions for Kim

None are open in `.decisions/`, and ledgers up to 203 are answered.
Coming: the musl Theorem 2D draft, and the stdio hello-row summary when
4c-ii is ready.
