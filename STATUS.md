# Status of lean-verified-c-compiler

As of 2026-12-19 23:30 AEDT, main at `cbb4f2813` (#236, merged 22:34).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`), lean-verified-asm
`d905d0e3`, Kraken `35c1bf14`, hardwarefloat `030807f8`. #749 (draft) moves
all four.

Since #741 (string literals' addresses in static initialisers) fizzbuzz
compiles, and since #743 (calls of up to 22 arguments) `times` does; the
`strings` and `varargs-calls` tracker unblockers are retired.

## Hosted CI and the tracker page

- CI on main went green at `81c398b41` (#745, 20:23) and stayed green at
  `44c154502` (#726). The runs at `25f1bec67` and `539c960ba` were cancelled
  by later pushes; `9e0dc14d5` (#747) is in progress, and `baf4b28aa`
  (#701) and `cbb4f2813` (#236) are queued.
- The live page is generated from results of 21:12, at revision
  `81c398b41`: 22 compile, 81 refused, 103 programs. It predates #743 and
  #741, so `times` and fizzbuzz still show as refused there. The next
  tracker run (off `9e0dc14d5`, 21:59) failed fetching the programs:
  raw.githubusercontent.com answered 429.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | not estimated (its floats lane: about 1–2 days) |
| 5 | Driver for real builds | in progress | not estimated |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | about a day |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 1b-i at its gate; 1b-ii over the next day; full milestone several days |
| 9 | Further language slices | in progress (semantics) | not estimated |
| 10 | Concurrency | in progress (stdio design merged, #430) | not estimated |
| 11 | Hardening and debug information | not started | not estimated |
| 12 | Real code at scale | not started | not estimated |
| 13 | AArch64 | not started | not estimated |
| 14 | C function specifications and Lean-toolchain interop (PLAN, #236) | in progress | not estimated: #237 is done (#703); #239 and #240 have no PRs |

- **4.** Floats: S2b2a (#744) is merged. Left: S2b2b (xmm emission,
  TRUSTED), then S3 (floats switched on); no PRs yet. About 1–2 days.
- **6.** PIC PR 6c (#725) and #645's PR A (#732) are merged. Left: #645's
  TRUSTED PRs B (#751, draft) and C; about a day.
- **8.** PR 1b-i (#713) finished review (round 6, no P1 or P2) and is
  merged with main; 1b-ii follows.
- **Tracker unblockers.** aggregates (#718), ptr-diff (#706) and fn-ptr
  (#752, F3a; F3b follows): each about a day. bounds is unowned and not
  estimated.

## Work in flight

Heads are the live PR heads at 23:30.

- #718 (`1644a6025`): aggregates PR A, automatic structures without an
  initialiser. Codex round 11 counted 2 P2, fixed in this head.
- #709 (`592a36476`, draft): aggregates plan (PRs A, B and C).
- #706 (`412e344c1`, draft): ptr-diff, pointer subtraction (TRUSTED). A
  targeted round on its merge with #741 counted 0 P1, 0 P2.
- #713 (`805e497e8`): milestone 8 PR 1b-i, the pass framework. Review
  stopped at round 6; this head merges main.
- #714 (`e9b7486f9`): fib sample theorems (#698), `c_spec` and
  `machine_spec` proved; hanoi follows.
- #752 (`f334357a1`): fn-ptr F3a, function pointers in the intake (TRUSTED);
  makes rpn compile, and leaves qsort as the program only F3b blocks.
- #712 (`ac5b62d62`, draft): fn-ptr plan. F2 is merged (#726); F3a is #752.
- #751 (`26bbea78e`, draft, branch `d4b-stack-witness`): #645 PR B, the
  layout witness on the boundary events (TRUSTED). Codex round 1 answered.
- #749 (`0536e3d41`, draft): port to lean-hardware-float's value-type API,
  and adopt lean-c-frontend decision 56 (new pins for all four
  dependencies).

## Merged today

| PR | Merge commit | Time | What |
|---|---|---|---|
| #501 | `4fb21ea26` | 00:03 | PIC PR 4b: a shared object's relocations, protected slots and initialisers |
| #483 | `a72141ad2` | 00:17 | The frozen-AST compile API, `lean-cc --compile-frozen` |
| #639 | `87507e93d` | 00:20 | Benchmarks: protocol 4 and `-O1` results |
| #532 | `d54cee15f` | 00:39 | A character read of a never-written byte picks it (#267) |
| #578 | `71eea9d80` | 00:50 | Nightly runs in CI's pinned container |
| #644 | `8c6a937df` | 00:59 | Driver: dependency files that alias the object or are shared |
| #558 | `589669049` | 01:16 | Decision 50, PR C2c: main statements as `RefinesBy` through the ABI relation |
| #468 | `10078c301` | 01:44 | `mutation_check`: named tests' ranges from ilean |
| #648 | `7ea92f498` | 01:44 | The AST-only image check, part A |
| #575 | `8f84b133e` | 02:12 | Tracker: publish a revision that follows the page's |
| #659 | `f85668b39` | 02:13 | link-image: the `-z norelro` fixture's JUMP_SLOT |
| #653 | `5c201d053` | 02:34 | Tracker: nine real programs, and a backlog of twenty |
| #673 | `9d46522d6` | 03:25 | Nightly: install jq in the pinned container |
| #674 | `214e42ea4` | 04:46 | STATUS.md snapshot (03:30) |
| #469 | `8706996fb` | 04:47 | Symbol visibility, part a (#245) |
| #661 | `49707dfc4` | 04:50 | Tracker tests: process-group checks by handshake |
| #642 | `8271c9c4e` | 04:57 | Tracker: an only-blocker demo for every unblocker |
| #664 | `75bfb19b6` | 05:06 | Floats, the assembly A |
| #662 | `b18b4cd2d` | 05:10 | The AST-only image check, part B |
| #629 | `4ee1369d0` | 05:14 | Daily full local run of main |
| #654 | `35214a805` | 05:14 | Dependency files: #634's open items |
| #636 | `cfec2f598` | 06:23 | Static objects are the symbols and the string literals, placed at their labels |
| #679 | `d808dfcba` | 06:43 | Floats, the assembly B |
| #680 | `d076d4bbe` | 06:45 | The checker's evidence as `LinkedFrom` |
| #678 | `588d02e63` | 06:47 | Tracker: float pointee conversions and typed subobject initialisers |
| #657 | `f0f209f24` | 06:51 | Emitted CFI (#247, PR B) |
| #683 | `febdeef78` | 07:14 | Tracker: ptr-diff is its own unblocker |
| #681 | `8aee64d93` | 07:21 | Floats, the assembly C |
| #677 | `4285f2384` | 07:36 | Image check reads localised hidden definitions (#245, part b) |
| #568 | `11efd26ca` | 08:24 | lean-c-frontend `92db4912`: labels as values refused |
| #689 | `44dc8fdfa` | 08:45 | Floats, the assembly D |
| #643 | `4aa1e0bc6` | 09:21 | #440 PR 3: lift slice.ptr-bytes |
| #685 | `a4d6038bc` | 10:02 | Driver: a code on every outside-the-subset refusal |
| #647 | `812860664` | 10:03 | PIC PR 5: the library statement (D4), start-only |
| #694 | `398506de8` | 10:07 | Benchmarks: protocol 5, GCC 14 and Clang 20 |
| #702 | `58bc6afda` | 10:46 | Floats selection S1 (#692) |
| #424 | `403ea886f` | 11:45 | Milestone 8 PR 1a: the optimisation level |
| #671 | `6f6ad9026` | 12:14 | #440 PR 3b: object pointer–integer conversions |
| #708 | `a4a803943` | 12:31 | Floats S2a: emission of the floating instructions |
| #715 | `b56ce7ed0` | 12:39 | Tests: visibility refusal message after #424 |
| #691 | `967c9a0f3` | 13:09 | `regLikeIn` reads `LocalVar.notRegisterable` (c17-140) |
| #667 | `9e8059766` | 13:43 | PIC PR 6b: the checked `-shared` link |
| #704 | `00d3b2ff5` | 13:50 | VerifiedCCLogic and a minimal `c_exec`; closes #241 |
| #690 | `4a0330415` | 14:07 | Calls of variadic functions, at most six arguments; collatz compiles |
| #695 | `93af1345f` | 15:04 | String literals in function bodies; hello, sieve, wc compile |
| #720 | `d1139fb93` | 15:24 | Floats S2b1: per-class foreign-function contracts in the image check |
| #735 | `db4a75c51` | 15:33 | Proof: the pinned startup memory has a consistent placement (closes #733) |
| #742 | `ae4de03ee` | 16:07 | PinConsistent covers the string-literal blocks of statics (fix main after #695) |
| #703 | `790795e7c` | 16:41 | Memory-aware environment contracts, the shared view (closes #237) |
| #732 | `59dc2c76e` | 17:08 | PIC D4 after the start, PR A: the stack nobody owns becomes a parameter |
| #725 | `e7b13b511` | 17:08 | PIC PR 6c: a checked link against a checked library (#722) |
| #711 | `a60567ac8` | 17:29 | names: block-scope static objects |
| #430 | `2067a9814` | 17:36 | Design: the stdio stream model for the concurrency profile |
| #744 | `f9a05dd9f` | 18:06 | Floats S2b2a: the Mx SSE class, and selection of floating signatures |
| #745 | `81c398b41` | 20:23 | CI: fix the hosted test failures on main |
| #726 | `44c154502` | 20:34 | fn-ptr F2: the IR marks function-pointer reads |
| #743 | `25f1bec67` | 21:17 | Calls of up to 22 arguments: stack arguments for calls out |
| #747 | `9e0dc14d5` | 21:39 | Tests: failure text survives `tests/run.sh`'s result-line filter |
| #741 | `539c960ba` | 22:02 | Strings PR 3: string literals' addresses in static initialisers |
| #701 | `baf4b28aa` | 22:10 | Tracker: every runtime links to what was measured |
| #236 | `cbb4f2813` | 22:34 | PLAN: milestone 14, C function specifications and Lean-toolchain interop |

## Issues of interest

All open.

- **#290** (downstream request): the pieces a downstream verification
  project needs. Done: frozen-AST compile API (#483), foreign `PT_TLS`
  (#532), PIE linking (#244), the AST-only image check (#648, #662), the
  `LinkedFrom` handoff (#680), consistent placement of the pinned startup
  memory (#735). Left: the fixture instantiating `CImplements.toImage`,
  which waits on #36, #239 and #240 (open, no PRs).
- **#243**: lean-cc as Lake's C compiler. Closes when a pinned third-party
  Lake package's `extern_lib` C builds, links and passes its tests under
  an unmodified Lake; needs `lean.h`, so after milestone 9 (atomics).
- **#245**: symbol visibility; parts a (#469) and b (#677) merged.
- **#748**: three pre-existing test-harness defects found reviewing #745.
- **#750**: external-contract view wording stale after #703.
- **#716**: benchmark-protocol and tracker doc problems found reviewing
  #701.
- **#727**: fn-ptr documentation and raw-lowering items from #726's review.
- **#739** (string-literal follow-ups) is closed.
- **Milestone 14:** PLAN merged (#236); #239 (no PR), #240 (no PR); #237 closed
  by #703.
- **#698**: tracker sample theorems; fib in #714, then hanoi.
- **#719**: `Red.memcpy` picks `.undef` bytes at the copy (row c17-149).

## Waiting for Kim

- #684 (this STATUS PR).
