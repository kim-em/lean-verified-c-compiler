# Status of lean-verified-c-compiler

As of 2026-12-18 23:35 AEDT, main at `f68f20ec5` (#550). All times are
AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `f8a2f9da` (Lake package `LeanCFrontend`, from #526),
lean-verified-asm `d905d0e3`, Kraken `35c1bf14`, hardwarefloat
`030807f8`. The draft #568 moves lean-c-frontend to `92db4912`.

## Milestones

Milestones as in PLAN.md, *Milestones*. Estimates assume the current
pace on main holds (67 PRs merged in the last 24 hours), and move with
the maintainer's reviews where a milestone waits on one. A PR "in its
gate" is open and not a draft; its gate state is unverified.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | open PRs: about 1 day; milestone: 2026-12-20 to 12-24 |
| 5 | Driver for real builds | in progress | 2026-12-21 to 12-27 |
| 6 | Code-model slices (PIE, then PIC) | in progress | #501: about 1 day; milestone: 2026-12-20 to 12-24 |
| 7 | SSA and the proved allocator | done (#306, merged 2026-12-17 21:06) | |
| 8 | Optimisation slices | in progress | PR 1a: about 1 day; milestone: 2027-01-05 to 01-31 |
| 9 | Further language slices | in progress (semantics) | 2026-12-24 to 2027-01-10 |
| 10 | Concurrency | in progress (design) | 2027-01-10 to 02-15 |
| 11 | Hardening and debug information | not started | 2027-01-10 to 01-31 |
| 12 | Real code at scale | not started | 2027-02-01 to 03-15 |
| 13 | AArch64 | not started | 2027-02-15 to 04-15 |

Proposed, not yet in PLAN.md: milestone 14, C function specifications
and Lean-toolchain interop (#236, open).

- **4.** Open: #532 (indeterminate read, C1), #543 (decision 72,
  #514), #553 (memcpy of length 0, `needs-human-review`) and #568
  (frontend repin, labels as values refused; draft). These land in
  about a day. The milestone itself still needs string literals as
  expressions, varargs, floats, structures and unions as values, the
  128-bit types and enumerated objects, none of which has an open
  PR, so its estimate does not move. #468 (mutation tooling) is not
  milestone 4 work; it is listed under *Work in flight*.
- **5.** No change. Waits on string literals (4), VLAs (9) and hidden
  visibility (#245, #469).
- **6.** PIE is done. Open: #501 (PIC PR 4b). Left after it: PR 5,
  the library statement, which waits on the maintainer's review, and
  the rest of PR 6 (`-shared`). #550 (merged) and #244 are not milestone 6:
  they are the lld chain under #290 (*Issues*, below).
- **8.** #424 (PR 1a, the optimisation level) is open, not a draft.
  Then PR 1b (constant folding) and `OPT.md` section 8's passes; the
  milestone closes on the first passing protocol verdict.
- **10.** #149 (design part B, `needs-human-review`) is open; the
  draft #430 (stdio stream model) follows it.

## Work in flight

Open PRs unless marked. "No PR" means no open PR was found.

- Tracker publishing and only-blocker programs: #575.
- lean-cc runtimes on the bench machine: branch `bench-lean-cc`
  (last commit 2026-12-18 23:21, protocol 4 with fib and hanoi), no PR.
- Daily full local run on main: #629, for issue #615.
- CFI emission: issue #247, no PR.
- String-literal expressions, the hello-world path: no PR. Order:
  the statement PR (ledger 49:d), then literals in function bodies,
  then static initialisers.
- The c17-147 less-defined row: #576, for issue #574.
- Nightly `long` and `cerberus` failures: #578, for issue #573. The
  nightly of 2026-12-18 14:24 failed in exactly those two jobs.
- Image check (#290 series): #519 merged 23:28; open: #483 (PR 5, frozen-AST
  compile API), #558 (decision 50, C2c).
- lld chain (#244): #550 (foreign RELRO objects) merged 23:29; checking what remains of #244.
- Milestone 4: #532, #543 (#514), #553, #568 (draft).
- PIC: #501. Optimisation: #424. Concurrency: #149, #430 (draft).
- Visibility: #469 (#245, part a).
- Driver: #563 (#540, dependency files from the frontend's read set).
- Tooling: #468 (`mutation_check.py` ranges from `.ilean`).

## The tracker page

https://kim-em.github.io/lean-verified-c-compiler/, read at 23:28: still
stale. Its stamp reads "Generated from results of 2026-12-17T05:41:08Z"
(2026-12-17 16:41), revision `653d16dad`. It shows 3 of 22 programs
compiling (fib, hanoi, reverse the arguments), 19 refused, no lean-cc
benchmark results, and 0 only-blocker programs for every unblocker
except VLAs and `alloca` (2: fannkuch-redux and spectral-norm). The
tracker workflow's runs on main report success or skipped, but none
has published since; #575 fixes that.

## Issues of interest

All open unless marked.

- **#290** (from a downstream verification project; current
  priority). Done: #495 (merged 22:58) and #496 (merged 23:19), and
  the first three lld PRs of #244, merged in the order #488 (20:58),
  #467 (20:59), #490 (21:30). Plain C links with lld are now checked.
  #519 merged 23:28 and #550 (foreign RELRO objects beside our pieces, so
  a Lake executable with the Lean runtime passes) merged 23:29; whether
  #290 can now close is being checked. At the same priority: #483 and #558. Estimate: about 1 to 2 days.
- **#243** (current priority): lean-cc as Lake's C compiler. Waits
  only on #245.
- **#245** (current priority): symbol visibility. Part a is #469.
- **#323**: slim the tracker, treating our own corpus, TOML and
  diagnostics as trusted input.
- **The `queued` label** (new): 71 issues carry it. #581 to #627
  (47 issues, all open) track the former private queue; the rest are
  older issues, among them #290, #514, #540, #574 and #615.

## Last 24 hours on main

67 PRs merged since 2026-12-17 23:25
(`gh pr list --state merged --search "merged:>=2026-12-17T12:25:00Z"`).
Main head: `dffe33d9b021c4caafdf6ce2e2c5bb8cf0b5d791` (#577, merged
2026-12-18 23:23). Hosted CI on it is pending; the last completed
success on main is on `21f10b467` (#526).
