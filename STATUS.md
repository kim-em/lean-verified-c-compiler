# Status of lean-verified-c-compiler

As of 2026-12-19 15:25 AEDT, main at `d1139fb93` (#720, merged 15:24).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`), lean-verified-asm
`d905d0e3`, Kraken `35c1bf14`, hardwarefloat `030807f8`.

Hello world with `printf` compiles since #695 (string literals in function
bodies) and #690 (calls of variadic functions, at most six arguments).
hello, sieve and wc compile with output matching GCC's; collatz compiles.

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
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | about 1–2 days |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 1b-i/1b-ii over the next day; full milestone several days |
| 9 | Further language slices | in progress (semantics) | not estimated |
| 10 | Concurrency | in progress (design, #430) | not estimated |
| 11 | Hardening and debug information | not started | not estimated |
| 12 | Real code at scale | not started | not estimated |
| 13 | AArch64 | not started | not estimated |
| 14 | C function specifications and Lean-toolchain interop (proposed, #236) | in progress | first exit: about a day, on #237 (#703) landing |

- **4.** Floats: S2b2a (selection of float calls, untrusted), then S2b2b
  (xmm emission, TRUSTED), then S3 (floats switched on); about 1–2 days.
- **6.** PIE and PIC PRs 5 and 6b are merged. Left: PIC PR 6c (#725,
  issue #722), expected this evening, and #645 (D4 after the start: PR A
  #732, proof prep, then TRUSTED PRs B and C), about 1–2 days.
- **8.** PR 1a (#424) is merged. PR 1b-i (#713) is in review; 1b-ii
  follows.
- **Tracker unblockers.** Aggregates, names, fn-ptr, ptr-diff and stack
  args: each about a day. bounds is unowned and not estimated.

## Work in flight

- #430: stdio stream model design. Codex round 46; narrowed to literal or
  const formats, with no foreign-installed stream storage.
- #718: aggregates PR A (automatic structures without an initialiser).
  Round 4 next; makes wjcrypt md5, rc4, sha256 and sha512 compile; adds
  less-defined row c17-149 (#719).
- #709: aggregates plan (draft; PRs A, B and C).
- #703: #237, memory-aware environment contracts (TRUSTED). Past round 6.
- Call-stack args PR 1 (branch `call-stack-args`, no PR yet): calls with up
  to 22 integer arguments through a 128-byte stack window; target `times`.
- #706: ptr-diff, pointer subtraction (TRUSTED, draft). Checkpoint before
  round 6.
- Floats S2b2a, S2b2b, S3 (#692): no PRs yet.
- #713: milestone 8 PR 1b-i, the pass framework. Round 5.
- #701: tracker runtimes link to what was measured. Round 10 next.
- #725: PIC PR 6c, consumer link against a checked library (#722; draft).
- #645: PIC D4 after the start. PR A is #732 (proof prep, draft); TRUSTED
  PRs B and C follow.
- Strings PR 3 (no PR yet): literal addresses in static initialisers;
  makes fizzbuzz compile and retires the strings unblocker.
- #714: fib sample theorems (#698), `c_spec` and `machine_spec` proved.
  Round 4 next; hanoi follows.
- #712: fn-ptr plan (draft). F2 is #726 (draft), round 3.
- #711: names N1, block-scope statics (draft). At its gate.
- #733: consistent placement for the pinned startup memory, a proof-only
  lemma for `compileObj`; draft PR #735.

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

## Issues of interest

All open.

- **#290** (downstream request): the pieces a downstream verification
  project needs. Done: frozen-AST compile API (#483), foreign `PT_TLS`
  (#532), PIE linking (#244), the AST-only image check (#648, #662), the
  `LinkedFrom` handoff (#680). Left: the fixture instantiating
  `CImplements.toImage`, which waits on #36, #239 and #240 (open, no PRs).
- **#733** (downstream request): consistent placement for the pinned
  startup memory; draft PR #735.
- **#243**: lean-cc as Lake's C compiler. Closes when a pinned third-party
  Lake package's `extern_lib` C builds, links and passes its tests under
  an unmodified Lake; needs `lean.h`, so after milestone 9 (atomics).
- **#245**: symbol visibility; parts a (#469) and b (#677) merged.
- **Milestone 14:** #236 (PLAN), #237 (#703), #239 (no PR), #240 (no PR);
  #241 closed by #704.
- **#698**: tracker sample theorems; fib in #714, then hanoi.
- **#719**: `Red.memcpy` picks `.undef` bytes at the copy (row c17-149).
- **#559**: the frontend's header-cache symlink.

## Waiting for Kim

- #236 (PLAN, milestone 14): ready at `101e5f73f`.
- #684 (this STATUS PR).
