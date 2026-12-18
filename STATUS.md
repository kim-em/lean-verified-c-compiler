# Status of lean-verified-c-compiler

As of 2026-12-19 03:30 AEDT, main at `9d46522d6` (#673, merged 03:25).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `f8a2f9da` (Lake package `LeanCFrontend`),
lean-verified-asm `d905d0e3`, Kraken `35c1bf14`, hardwarefloat
`030807f8`. The open #568 moves lean-c-frontend to `92db4912`.

## Milestones

Milestones as in PLAN.md, *Milestones*. Estimates assume the current
pace on main holds (73 PRs merged in the last 24 hours), and move with
the maintainer's reviews where a milestone waits on one.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 2026-12-20 to 12-24 |
| 5 | Driver for real builds | in progress | 2026-12-21 to 12-27 |
| 6 | Code-model slices (PIE, then PIC) | in progress | 2026-12-20 to 12-24 |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 2027-01-05 to 01-31 |
| 9 | Further language slices | in progress (semantics) | 2026-12-24 to 2027-01-10 |
| 10 | Concurrency | in progress (design) | 2027-01-10 to 02-15 |
| 11 | Hardening and debug information | not started | 2027-01-10 to 01-31 |
| 12 | Real code at scale | not started | 2027-02-01 to 03-15 |
| 13 | AArch64 | not started | 2027-02-15 to 04-15 |

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop (#236, open).

- **4.** Open: #636 (string literals as static objects, ledger 49:d;
  it changes `Correctness.lean` statement text, so it waits for the
  maintainer's approval), #664 (floats, the assembly, part A), #568
  (frontend repin, labels as values refused), and #643 and #671
  (#440 PRs 3 and 3b, both `needs-human-review`).
- **5.** Open: #654 (dependency-file follow-ups, #634) and #469
  (visibility, #245 part a). Still waits on string literals (4) and
  VLAs (9).
- **6.** PIE is done. Open: #647 (PIC PR 5, the library statement) and
  #667 (PIC PR 6b, the checked `-shared` link).
- **8.** Open: #424 (PR 1a, the optimisation level). Then PR 1b
  (constant folding) and `OPT.md` section 8's passes; the milestone
  closes on the first passing protocol verdict.
- **10.** The design note #149 has merged. Open: #430 (the stdio
  stream model).

## Work in flight

Open PRs unless marked. "No PR" means no open PR was found.

- **Main's CI.** CI on `9d46522d6` (#673) is running (started 03:25).
  The last CI runs on main to finish, on `7ea92f498` and `5c201d053`,
  failed (the two between were cancelled); #673 fixes the failing check. The tracker page
  publishes once CI on `9d46522d6` passes, expected about 04:15 to
  04:40.
- **Merge queue**, held until the page publishes (05:00 at the
  latest), in this order:
  1. #469: symbol visibility (#245, part a).
  2. #642: the tracker's only-blocker table.
  3. #654: dependency-file fixes (#634).
  4. #664: floats, the assembly, part A.
  5. #636: string literals. Hello world compiles after it.
  6. Then #657 (emitted CFI, #247 PR B), #662 (the image check,
     part B), #643 (#440 PR 3, `needs-human-review`), #568, #424 and
     #629 (daily full local run of main, issue #615).
- **In review:** #430 (concurrent stdio design, Codex round 10), #671
  (#440 PR 3b, integer and pointer casts, round 2, `needs-human-review`),
  #661 (tracker tests by handshake, #650), #667 (PIC PR 6b, round 4).
  #647 (PIC PR 5) is also open.
- **No PR yet:** the image check handoff, PR 7a (branch
  `image-handoff`; it opens after #662 merges); floats, the assembly,
  part B (branch `floats-assembly-b`; it opens after #664); floats,
  part C, the last proof step before the selection PR lifts the float
  refusal; #245 part b.

## The tracker page

https://kim-em.github.io/lean-verified-c-compiler/, read at 03:28:
still stale. Its stamp reads "Generated from results of
2026-12-17T05:41:08Z" (2026-12-17 16:41), revision `653d16dad`, with 3
programs compiling. #575 (publishing) and #653 (nine real programs
that lean-cc compiles, links and runs) have merged; the page should
show 12 compiling once it publishes from main.

## Issues of interest

All open.

- **#290** (from a downstream verification project; current
  priority). Done: the frozen-AST compile API (#483), foreign
  `PT_TLS` (#532), PIE linking with Lake and lld (#244, closed), and
  the AST-only image check part A (#648). Left: part B (#662, in the
  merge queue) and the handoff, PR 7a (no PR yet). The issue stays
  open until both land. Estimate: about 1 day.
- **#243** (current priority): lean-cc as Lake's C compiler. Waits
  on #245.
- **#245** (current priority): symbol visibility. Part a is #469,
  first in the merge queue; part b has no PR.
- **#323**: slim the tracker, treating our own corpus, TOML and
  diagnostics as trusted input.
- **The `queued` label**: 70 open issues carry it, tracking the
  former private queue and older issues, among them #290 and #615.
