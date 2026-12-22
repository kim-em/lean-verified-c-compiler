# Status of lean-verified-c-compiler

As of 2026-12-23 about 10:55 AEDT, main at `d4fb78ac2` (#1439, merged
10:04), after merge train 5 (08:37–09:32), #1450 and #1439. All times
are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`. lean-c-frontend's main is at `4d2a0d66`.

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

- **4.** Volatile: the first flip of `vol := true` (c-2c, #1387) is on
  main; #1370 tracks its completeness limits. Pointers to volatile
  (#1190(a)) come next. fn-ptr F3c–F3e and varargs 1b-ii (`va_start`,
  `va_end`) are on main; `va_arg` (varargs PR 2) and arrays of structures
  PR 1 are local. Enums E1a, E1b and E2b (#1280, #1332, #1351) go in
  train 6; E2a, E2c, E3a and E4 have no PR.
- **5.** Trails milestone 4 by a few days. #1135 PR 2 (#1417) is on main.
  It still needs the `-fcommon` driver flag (Q7 PR 5, reworking #1055).
- **6.** No milestone-6 PR is open.
- **8.** Only constant folding is on main (#863). No optimisation PR is
  open.
- **9.** VLA/alloca semantics, the VLA's typed `Block.ty` (#1407) and
  atomics A1 are on main. No VLA lowering, atomics A2–A8, TLS, inline-asm
  or complex PR is open.
- **10.** Waits on milestone 9's atomics.
- **11.** The `-g` series is on main. No M11 PR is open.
- **12.** The musl loader's TRUST.md facts (D1, #1450) are on main. Kim
  approved the text of the shared-`libc.so` statement (Theorem 2D, ledger
  205 a); #1447 adds it, unproved. D2a and D2b are local.
- **13.** Not staffed.
- **14.** #240 is proved on main (see #290 below). #1181, #243, #245 and
  #238 have no open PR.

Targets that are not PLAN.md milestones (estimates, from about 10:55 on
23 Dec):

| Target | Milestone work it rests on | Estimated |
|---|---|---|
| #290: `CImplements.toImage` (#240) proved on main | 14 | done (#1419, #1421); #290 and #240 not yet closed |
| nauty: geng, dreadnaut sparse, dreadnaut dense compile | 4 | done on main (local run on 357b606df); on the page after the next successful CI run on main |
| nauty: a theorem through the external-proof mechanism | 14 | mechanism PR 24–25 Dec, after ledger 209; nauty statements 26–28 Dec; proof late Jan, low confidence |
| Quake Q7 (`.comm`, commons) | 5 | 24–26 Dec |
| Quake Q5 (structure results in memory) | 4 | 27–29 Dec, low confidence |
| Subobject pointers S2a (design #1037) | none named | 24–26 Dec |
| #243: lean-cc as Lake's C compiler | 9 (atomics, for `lean.h`) | 20–31 Jan, low confidence |
| #245: symbol visibility, shared objects | 12 (the `-shared` slice) | 24 Jan – 7 Feb, low confidence |

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-22T21:20:17Z · revision
04c6ac122", that is 08:20 on 23 Dec, on main as of #1438, before train 5.
The page runs only after a successful CI run on main. No CI run on main
has succeeded since then (see *Hosted CI*), so the page does not yet show
train 5.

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

Status issue: #1424.

- **The three rows compile.** A local tracker collection on main
  `357b606df` (#1448) at `-O1`: geng, dreadnaut sparse and dreadnaut dense
  compile, link, and their runs give the same output as gcc's.
- **Theorem.** Kim asked for nauty's theorem to be proved in another
  repository and recorded here (ledger 208). Ledger 209 asks where it
  lives (recommended: statements here, proofs in a new repository on
  lvcc and HexGraphIso). The mechanism's first PR is local; its PR waits
  for 209.
- **countg and pickg** (not tracker rows) compiled on main before train 5
  with `-Dvolatile=` and `-fPIE -pie`; both stand-ins are now on main
  (#1387, #1336). Not rechecked since.

## Quake

The `quake` row (WinQuake, 68 units) is refused at the driver, because
lean-cc refuses `-fcommon`.

- **Q7, `-fcommon` (#1077).** The stack #1119 … #1430 (PR 3 to 4c-1c-D),
  with 4c-2c (a) #1435, (b) #1440 and 4c-3 #1442 (drafts), is being ported
  onto main for train 6. PR 5 (the driver flag, reworking #1055) and PR 6
  (`__DATE__`/`__TIME__` replay) are local. #1446 holds the remaining
  test obligations. Estimate 24–26 Dec.
- **Q5, structure results in memory.** The C chain (#1030, #1201, #1294,
  #1043) is on main. Train 5b carries #1360 → #1397 → #1408 → #1434. Then
  2c-i and 2c-ii (local), 3, the call-site temporaries (C2-int) and PR 4.
  Estimate 27–29 Dec, low confidence.
- **Arrays of structures** (`r_aclip.c`, `r_draw.c`): PR 1 is local; PR 2
  has no branch.

`net_main.c:953` has known undefined behaviour. It passes one argument
through `void (*)()` to functions declared `(void)` (C17 6.5.2.2p6). This
goes in a tracker note; it is not a guarantee item.

## Work in flight

- **Train 5b:** #1360 → #1397 → #1408 → #1434 (Quake Q5 C1b-ii), being
  prepared, with a goldens refresh.
- **Q7 stack:** #1119 … #1442, ported onto main for train 6; PR 5 and PR
  6 local, not yet PRs.
- **Varargs PR 2 (`va_arg`):** local, not yet a PR.
- **Arrays of structures PR 1:** local, not yet a PR; Codex round 2.
- **musl D2a (the reader) and D2b (the run guard):** local, not yet PRs.
- **#1190(a), pointers to volatile:** (a)-1a local, for train 6; (a)-2
  being implemented.
- **Enums:** #1280 → #1332 → #1351, being ported onto main for train 6.
- **lean-c-frontend pin bump** (to `a681af13`): local, not yet a PR.
- **#1411** (S2a P1): being merged; its gate is running.
- **#1443** (#1383, `twinStmt`): review done; to be re-gated on main.
- **#1447** (Theorem 2D statement, approved text): open.
- **Also open:** #1238 → #1315 (#1207); #1142 (DOC); #1086 (until union
  PR B); #1196, #1316 and #1325 (drafts); #709 and #712 (plan drafts).

**Hosted CI.** Main runs only the essentials (#1265). The run on
`d4fb78ac2` fails: `tests/fixtures/foreign-unproto` (from #1439) has no
`a.c`/`b.c`, and the generic two-unit fixture loop (`tests/run.sh:541`)
picks it up, giving 33 failures. No fix PR is open. The full suite runs
in the local gate before each merge.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the gap where lean-cc is less defined
than C17 for unsequenced accesses through union pointers that the
environment hands over).

## Issues of interest

- **#290** (priority; from verified_extern): open. What remained was
  `CImplements.toImage` (#240). Both statements are proved on main:
  `compile_toImage` (#1419) and `compile_toImageFrom` (#1421), with
  `image_safe` (#1377); `scripts/main-unproved.txt` no longer lists them.
  The issue's last comment (01:38, 23 Dec) reports S1 only.
- **#36** (environment activity between top-level calls): open.
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins `d4fe3bf7`; lean-c-frontend's main is at `4d2a0d66`.
- **#1181** (from lean-c-ffi-proofs): open, no PR. It asks for
  `CImplementsFrom.topLevel_entry`.
- **#243** (lean-cc as Lake's C compiler): open. Its exit is a pinned
  third-party Lake package, which needs `lean.h`, so it comes after
  milestone 9's atomics.
- **#245** (symbol visibility): open. Hidden definitions in executables
  are on main; the shared-object variant comes with the `-shared` slice.
- **#238** (contract libraries): open, no PR.
- **#859** (function addresses in non-PIE builds): open; #1336 (on main)
  moved the guard to the link.
- **#987** (an environment object declared only with an enumerated type
  has an unconstrained block size): open. Enums E1b (#1332) fixes it.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1242** (varargs 1b): open. 1b-i and 1b-ii are on main; `va_arg` is
  varargs PR 2.
- **#1370** (completeness limits of the first volatile flip): open.
- **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.

## Open decisions for Kim

- **209:** where externally proved theorems (first: nauty) live.
