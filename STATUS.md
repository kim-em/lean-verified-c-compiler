# Status of lean-verified-c-compiler

As of 2026-12-20 about 19:30 AEDT, main at `2bb7921f5` (#914, merged 19:26).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`), lean-verified-asm
`d905d0e3`, Kraken `35c1bf14`, hardwarefloat `030807f8`. #749 (draft) moves
all four (lean-c-frontend to `14f507a3`); #887, stacked on #749, then moves
lean-c-frontend to `9d5795b4`.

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

What each estimate rests on (unchanged from the 11:30 snapshot unless said):

- **4.** Floats are switched on (#878) and structure assignment is in
  (#771). Left in flight: fn-ptr F3a (#752) and F3b-i (#782), the functions
  unblocker's PRs A and B (#865, #907), float arrays and pointers (#927).
  F3a and F3b-i are the long pole.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. #749 and #887 (the dependency pins) gate several of them.
- **6.** #645 C2b-prep (#906) and C2b-i (#914) are merged; C2b-ii is the
  next piece (in progress, not yet pushed). The estimate holds if C2b-ii
  and the remaining #645 PRs go through in one or two review rounds each.
- **8.** 2a, B1 (#895) is merged. The rest of the pass schedule is ahead.
- **9.** VLA 7a (#879) and volatile c-1b-i (#909) are merged; volatile
  c-1b-ii (#918) is re-gating. The VLA design (#873) is at Codex round 34,
  and VLA 7b waits on our next lean-c-frontend pin bump, after #887, to
  take lean-c-frontend #386 (merged at `870a92d5`); that is what holds the
  range.
- **10.** Waits on milestone 9's atomics; no PR in flight.
- **11.** D1b1 (#902) is merged; D1b2 (#921) is re-gating.
- **12.** RC-1b (#848) is at Codex round 9. The estimate follows the
  tracker unblockers.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 (the second view, #699) and #884 (the call-in bridge, #729)
  are at their stop rounds; #853 (frozen system files, #731) is gating.
  `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads at 19:28. "Draft" is marked; every other PR is
ready for review.

**Milestone 6 (#645).**

- C2b-ii: in progress on branch `d4c2b-ii`, not yet on origin. C2b-i
  (#914) merged at 19:26 as `2bb7921f5`.

**Gating or re-gating.**

- #853 (`bc6462fe5`): the frozen unit's system files in `VerifiedCCSpec`
  (#731, TRUSTED). Gate 15.
- #749 (`a6339d69c`, draft): port to lean-hardware-float's value-type API
  and adopt lean-c-frontend decision 56 (new pins for all four
  dependencies). Codex round 21 was the stop round; the full test suite gate
  at `a6339d69c` passed. Then #887.
- #887 (`3d2740dcd`): re-pin lean-c-frontend to `9d5795b4`, stacked on
  #749 (TRUSTED). Round 5 was the stop round; follows #749.
- #865 (`81366e601`): `_Noreturn` functions in the intake (functions
  unblocker PR A, TRUSTED). Gate.
- #907 (`9f5b18253`): static functions without a prototype (functions
  unblocker PR B, TRUSTED). Gate.
- #921 (`4ce8fb0f5`, draft): milestone 11 D1b2, line rows and the file
  table. Codex round 2 was the stop round; re-gate after merging main.
- #927 (`92a834440`, draft): arrays of `float` and `double` and pointers
  to them (#869, TRUSTED). Gate.
- #918 (`cbbc44e11`): volatile c-1b-ii, selection with the fixed rules.
  Round 2 was the stop round; re-gate.
- #920 (`a41a98fde`): docs batch E, pre-existing items from #781, #901,
  #911 and #861. Round 7 was the stop round; final gate.

**In review.**

- #752 (`850ff32da`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Merging main, then Codex round 13.
- #782 (`5516938c6`, draft): fn-ptr F3b-i, function-pointer parameters,
  results, members, variadic arguments and conversions, stacked on #752
  (TRUSTED). Round 10's fixes are in; round 11 next.
- #848 (`e33f06f17`): milestone 12 RC-1b, integer members of static
  aggregates (#807). Codex round 9.
- #873 (`eec392070`): milestone 9, the VLA and alloca design
  (`docs/design/VLA.md`). Codex round 34.
- #900 (`0e51e3796`): design note for the tracker sample theorems beyond
  fib and hanoi (`docs/design/TRACKER-THEOREMS.md`). Round 25 to 26. Kim's
  answers 168, 170 and 171 are folded in: argv has no gap, `st.top` is the
  entry `%rsp`, and strrev is published unflagged once its docs fix and
  checks pass.
- #924 (`b8953b7c3`, draft): tracker sample theorems group A PR 2,
  ptrdiff's 9 first occurs at index 5 (#698). Round 2.

**At the stop round, waiting to merge.**

- #872 (`3828b3b69`): milestone 14, the views at the last handoffs (#699,
  TRUSTED).
- #884 (`cea699ea3`): the call-in bridge, `CImplements` from an `Exec`
  proof of the body (#729).
- #885 (`af36a7bf3`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #904 (`10873ef24`): tests, sub-harnesses that ran nothing or stopped
  early fail (#773).

**Not staffed.** Milestone 13 (AArch64); #898 (the intake skips unused
static definitions whose types are refused); #922 (`C.usedSyms` ignores
typed static initialisers, so `InitExprsOK` can pass vacuously); #923 (the
`_Bool` initialiser token check skips pointer and floating initialisers).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 11:30 snapshot.** #895 (`35661054a`), #909
(`5ca89b1b1`), #879 (`11e7bf43c`), #906 (`d9e7541a8`), #888 (`7fc52d66f`),
#902 (`7b5d6d9eb`), #910 (`0261725fd`), #878 (`736b7158c`), #771
(`ba2c375a4`), #914 (`2bb7921f5`). #751, #767, #713, #756 and #714 merged
on 19–20 Dec before 11:30.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls) and on #240's extra premise that no reachable
  environment response takes the `envPlaceUB` fallback. Both are open.
  Last status comment on the issue: 19 Dec 00:42.
- **#243** (lean-cc as Lake's C compiler): open. The in-repo Lake fixture
  passes `--check-image` for Lake's eager link. The issue's exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.
- **#728** (from lean-ffi-proofs): open. Asked 20 Dec 18:34 for a
  lean-c-frontend pin at or after `0b548ecf`; it is the last external
  blocker for lean-ffi-proofs milestone 1's statement. #749 alone pins
  `14f507a3`, which is after `85c8b066` but not after `0b548ecf`; #887's
  `9d5795b4` is after both, so #749 then #887 closes it.
- **#913** (from lean-ffi-proofs): open, not staffed. Link monotonicity
  for `CImplementsFrom` (`LeanCImplements.link`); blocks lean-ffi-proofs
  milestone 1's exit.
- **#729**, **#731** (from lean-ffi-proofs): open; PRs #884 (stop round)
  and #853 (gating).
