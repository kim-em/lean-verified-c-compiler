# Status of lean-verified-c-compiler

As of 2026-12-19 11:30 AEDT, main at `58bc6afda` (#702, merged 10:46).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`, moved by
#568), lean-verified-asm `d905d0e3`, Kraken `35c1bf14`, hardwarefloat
`030807f8`.

## Milestones

Milestones as in PLAN.md, *Milestones*. Estimates assume the current
pace on main holds (85 PRs merged in the last 24 hours). Each rests on
the work in flight listed below; where a milestone needs PRs that do
not exist yet, the estimate is a guess and says so.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 2026-12-20 to 12-23 |
| 5 | Driver for real builds | in progress | 2026-12-21 to 12-27 (guess) |
| 6 | Code-model slices (PIE, then PIC) | in progress | 2026-12-20 to 12-21 |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 2027-01-05 to 01-31 (guess) |
| 9 | Further language slices | in progress (semantics) | 2026-12-24 to 2027-01-10 (guess) |
| 10 | Concurrency | in progress (design) | 2027-01-10 to 02-15 (guess) |
| 11 | Hardening and debug information | not started | 2027-01-10 to 01-31 (guess) |
| 12 | Real code at scale | not started | 2027-02-01 to 03-15 (guess) |
| 13 | AArch64 | not started | 2027-02-15 to 04-15 (guess) |

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop (#236, open).

- **4.** Left: #695 (string literals in function bodies; hello world
  needs it), #671 (#440 PR 3b, pointer–integer conversions, merges
  after #424), and the floats selection after S1 (#692): S2a
  (emission), S2b (the float ABI, TRUSTED) and S3 (floats switched
  on), none of which has a PR yet. #690 (calls of variadic functions)
  is also open. The upper end of the estimate is a guess on how long
  S2b takes in review.
- **5.** Still waits on string literals (4, #695) and VLAs (9).
- **6.** PIE is done, and PIC PR 5 (#647, the library statement) has
  merged. Left: #667 (PIC PR 6b, the checked `-shared` link), in
  targeted review rounds.
- **8.** Left: #424 (PR 1a, the optimisation level), merging next.
  Then PR 1b (constant folding) and `OPT.md` section 8's passes; the
  milestone closes on the first passing protocol verdict. The bench
  protocol (5, GCC 14 baseline and Clang 20 pinned) has merged (#694).
- **10.** Left: #430 (the stdio stream model design).

## Work in flight

Heads as read at 11:30.

- **Merge order.** Code merges touching the compiler driver, proofs,
  selection or emission are held until #424 lands.
  1. #424 (milestone 8 PR 1a, the optimisation level). Codex round 31,
     on the merge of main `58bc6afda` (`27d8ec6cb`), found no P1 or
     P2. The pushed head is still `24dcf8143`, which merges main at
     `398506de8`; the merge of `58bc6afda` is not pushed yet.
  2. #671 (#440 PR 3b, `needs-human-review`, head `46a79328a`, which
     includes main `58bc6afda`). Round 11 was its stop round.
- **In review:**
  - #430 (stdio stream model design, head `b2ec0e775`): round 32's
    fixes are pushed. Counted findings, rounds 28 to
    32: 7, 6, 4, 3, 2. Next checkpoint before round 36.
  - #667 (PIC PR 6b, head `5ec2dde61`): round 10, targeted at the new
    `.eh_frame` exemption, found 2 P2s.
  - #695 (string literals in function bodies, `needs-human-review`,
    head `d87a975e9`): in Codex review.
  - #703 (#237, memory-aware environment contracts, TRUSTED, head
    `5192bcb55`): round 2 found 1 P1 and 3 P2s.
  - #704 (#241, VerifiedCCLogic and `c_exec`, head `b206fa290`): round
    4 found 4 P2s, all in `c_exec`.
  - #236 (the milestone 14 PLAN PR, head `3701ffae6`, round 60's
    fixes): Kim merges it at its stop round.
  - #690 (calls of variadic functions, TRUSTED, head `df8c687db`):
    round 5's fixes; round 5 tests next.
  - #701 (the tracker links each runtime to what it measured, head
    `0cbe59a20`): in Codex review.
- **Waiting:** #691 (`regLikeIn` reads `notRegisterable`, TRUSTED,
  head `4e4cf600f`): its stop round has passed; it merges main and
  reruns the gate after #424 merges.
- **No PR yet:**
  - Floats S2a, then S2b, then S3 (#692).
  - Tracker sample theorems (#698): fib's body is proved (branch
    `sample-theorems-fib`, head `3667f4665`, stacked on #704). Next:
    `print_ulong`, `main`, the whole-program theorem and the assembly
    corollary; then hanoi.
- **Later:** the frontend repin to `e6b879d0` (#559).

## Issues of interest

All open.

- **#290** (from a downstream verification project; current
  priority). Done: the frozen-AST compile API (#483), foreign
  `PT_TLS` (#532), PIE linking with Lake and lld (#244, closed), the
  AST-only image check, parts A and B (#648, #662), and the
  checker-to-`LinkedFrom` handoff (#680). Left: the fixture that
  instantiates `CImplements.toImage`, which waits on #36, #239 and
  #240 (all open, no PRs).
- **#243** (current priority): lean-cc as Lake's C compiler. Lake's
  eager (`-z now`) link of the in-repo fixture passes `--check-image`
  since #677; Lake's default lazy link is still refused. By Kim's
  ruling the issue closes only when a pinned third-party Lake package
  whose `extern_lib` C lean-cc compiles builds, links and passes its
  tests under an unmodified Lake. That needs `lean.h`, so it comes
  after milestone 9 (atomics).
- **#245** (current priority): symbol visibility. Parts a (#469) and
  b (#677) have merged; the issue is still open.
- **Milestone 14:**
  - #236, the PLAN PR: in review (above).
  - #237, memory-aware environment contracts: #703, in review.
  - #239, `C.CallInTotal`, `CImplements` and `ImageGuarantee`: no PR.
  - #241, VerifiedCCLogic and a minimal `c_exec`: #704, in review.
- **Tracker sample theorems** (#698, fib and hanoi first): fib's body
  is proved on a branch stacked on #704; the rest of fib, then hanoi,
  follow (above). No PR yet.
