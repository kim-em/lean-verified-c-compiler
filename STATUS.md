# Status of lean-verified-c-compiler

As of 2026-12-20 about 23:30 AEDT, main at `1f6e866e3` (#873, merged 23:26).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `cd0ea7c5` (Lake package `LeanCFrontend`), lean-verified-asm
`4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `cc7213ac`. #887 moves
lean-c-frontend to `9d5795b4`; lean-c-frontend's main is at `33c81cfe`, 20
commits further on.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 26–28 Dec |
| 5 | Driver for real builds | in progress | 27 Dec – 3 Jan |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 22–23 Dec |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan |
| 9 | Further language slices | in progress | 3–10 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan |
| 11 | Hardening and debug information | in progress | 3–10 Jan |
| 12 | Real code at scale | in progress | 10–17 Jan |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan |

No estimate moves since the 19:30 snapshot. What each one rests on:

- **4.** Left in flight: fn-ptr F3a (#752) and F3b-i (#782), the functions
  unblocker's PRs A and B (#865, #907), float arrays and pointers (#927).
  F3a and F3b-i are still the long pole: #782's Codex round 13 found three
  P2s.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. #749 (the dependency pins) is merged; #887 (the lean-c-frontend
  pin) is gating, and the interim driver refusals (#938) are in review.
- **6.** #645 C2b-ii (#929) is merged. The estimate holds if the remaining
  #645 PRs go through in one or two review rounds each.
- **8.** The pass framework (#713) and 2a, B1 (#895) are merged. The rest
  of the pass schedule is ahead.
- **9.** Volatile c-1b-ii (#918) and the VLA design (#873) are merged;
  volatile c-1c-i (#943) is re-gating and M9 PR 1 is starting. VLA 7b
  waits on the lean-c-frontend pin bump after #887; that is what holds the
  range.
- **10.** Waits on milestone 9's atomics; no PR in flight.
- **11.** D1b2 (#921) is merged; D1b3a (#939) is at its stop round.
- **12.** RC-1b (#848): Codex round 12 found six P2s, so the stop rule is
  not met. The estimate follows the tracker unblockers.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** The call-in bridge (#884, closing #729) and top-level caller
  monotonicity (#931, part of #913) are merged; #853 (frozen system files,
  #731) is gating and #872 is at its stop round. `CImplements.toImage`
  (#240) is the long pole.

## Work in flight

Heads are the live PR heads at about 23:30. "Draft" is marked; every other
PR is ready for review.

**Gating or re-gating.**

- #853 (`07118a0ff`): the frozen unit's system files in `VerifiedCCSpec`
  (#731, TRUSTED). Gate 23.
- #887 (`3125bb95e`): re-pin lean-c-frontend to `9d5795b4` (TRUSTED). It
  was stacked on #749, which is merged; its base is now main. Gate 9.
- #943 (`45a9347cd`, draft): volatile c-1c-i, the volatile access table
  (TRUSTED). Codex round 4 was the stop round; re-gate.

**In review.**

- #938 (`ad8df708d`): the driver refuses the patterns behind the known
  frontend miscompiles until the pin that fixes them, and TRUST.md's
  known-defects list (ledger 173 F, TRUSTED). Codex round 4.
- #752 (`f06d036b1`): fn-ptr F3a, function pointers in the intake
  (TRUSTED).
- #782 (`a2ae042f3`, draft): fn-ptr F3b-i, stacked on #752 (TRUSTED).
  Codex round 13 found three P2s.
- #848 (`2f2a232e7`): milestone 12 RC-1b, integer members of static
  aggregates (#807). Codex round 12 found six P2s.
- #865 (`7c6b398be`): `_Noreturn` functions in the intake (A19, functions
  unblocker PR A, TRUSTED). Then #907 (`12484c32e`): static functions
  without a prototype (PR B, TRUSTED).
- #927 (`3bb9c9916`): arrays of `float` and `double` and pointers to them
  (#869, TRUSTED).
- #942 (`d697914cb`, draft): `Slice.intake`'s top-level loops over
  `toList`, linear in the kernel (#933, TRUSTED).
- #900 (`c3026250a`): design note for the tracker sample theorems beyond
  fib and hanoi (`docs/design/TRACKER-THEOREMS.md`).
- #951 (`157a1c72e`, draft): `CImplementsFrom.link`, link monotonicity of
  the call-in bridge (#913).

**At the stop round, waiting to merge.**

- #939 (`7eaaf97ed`, draft): `-g` in the driver, records and replay
  (milestone 11 D1b3a, TRUSTED). Codex round 3 was the stop round.
- #872 (`3828b3b69`): milestone 14, the views at the last handoffs (#699,
  TRUSTED).
- #885 (`af36a7bf3`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #904 (`10873ef24`): tests, sub-harnesses that ran nothing or stopped
  early fail (#773).

**Quake workstream.** See *Quake* below.

**Not yet on origin.**

- M9 PR 1: starting.
- Tracker sample theorems group A PR 3, on branch
  `tracker-group-a-structs` (`e32ec6106`, no PR yet), and g3-cells2, after
  `g3-cells` (`f842009ee`).

**Not staffed.** Milestone 13 (AArch64); C.Choice (#610), which PR 4
waits on; #922 (`C.usedSyms` ignores typed static initialisers, so
`InitExprsOK` can pass vacuously); #818 (a foreign startup pointer with a
block of its own, c17-154).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 19:30 snapshot.** #921 (`527480e9f`), #930
(`203d586f9`), #932 (`c9c7498e7`), #884 (`fa4144144`), #918
(`708878d5e`), #931 (`f7c13d203`), #749 (`1f04b3fd5`), #929
(`2450bd63e`), #934 (`fc8c996dc`), #924 (`81f487c83`), #940
(`49c9e0142`), #920 (`3de338127`), #873 (`1f6e866e3`).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). PR A is the lean-c-frontend
  option (lean-c-frontend #419, open). PR B, #950 (`b40f5bf76`, draft),
  common symbols in the linked semantics: in Codex review. Then PR C
  (`.comm` emission, the object model, the image check, lifting the intake
  refusal) and PR D (the driver's `-fcommon`).
- **Q1, enums.** Not yet on origin. lean-c-frontend's enum erasure
  (`Program.eraseEnums`, its #381) comes after #887's `9d5795b4`, so it
  needs the next pin bump.
- **Q4, floating trailing arguments of variadic calls.** #946
  (`632c40fbe`, draft, closes #868): Codex round 4 was the last round.
- **Q5, structure assignment with `float` and `double` members.** #949
  (`0f128c693`, draft), PR A: re-gate. It lifts 16 of Quake's structure
  assignment refusals; the `trace_t`, `sizebuf_t` and `model_t` copies wait
  for Q1 and for PR C (structure returns by value), not yet on origin.
- **Q6, subobject provenance.** PR 3a, the `Layout` move (#597): not yet on
  origin.
- **Q8, small refusals.** PR A, #952 (`9500bb651`, draft): `slice.goto-back`
  refuses only a jump that reaches a declaration again, lifting all 9 of
  Quake's `goto` diagnostics. Then #808 (identity pointer casts) and #870
  (qualified floating types), both open.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last status comment on the
  issue: 19 Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: #887 and the next
  frontend bump.** #887 (`3125bb95e`) is open, ready for review, at gate 9;
  it re-pins lean-c-frontend from `cd0ea7c5` to `9d5795b4`. The next bump,
  to `33c81cfe` or later, has no PR yet. `33c81cfe` is lean-c-frontend's
  main (merged 23:19), 20 commits after `9d5795b4`; it includes the enum
  erasure (#381), the `__builtin_constant_p` folds (its issue #382) and the kernel-cheap
  checker functions (#427). It follows #887.
- **#933** (from lean-c-ffi-proofs): open. `Slice.intake`'s top-level
  loops over `toList`; PR #942 (draft).
- **#728** (from lean-ffi-proofs): open. It asks for a lean-c-frontend pin
  at or after `0b548ecf`. Main's pin since #749 (20:53), `cd0ea7c5`, is
  after both `0b548ecf` and `85c8b066`, so main already meets it.
- **#913** (from lean-ffi-proofs): open. Top-level caller monotonicity
  (#931) is merged; link monotonicity is #951 (draft).
- **#731** (from lean-ffi-proofs): open; PR #853 (gate 23). **#729** is
  closed by #884.
- **#243** (lean-cc as Lake's C compiler): open. The issue's exit, a
  pinned third-party Lake package, needs `lean.h` and so comes after
  milestone 9 (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.
