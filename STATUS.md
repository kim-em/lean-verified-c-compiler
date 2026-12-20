# Status of lean-verified-c-compiler

As of 2026-12-20 about 11:30 AEDT, main at `6fbcf15d3` (#889, merged 11:26).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`), lean-verified-asm
`d905d0e3`, Kraken `35c1bf14`, hardwarefloat `030807f8`. #749 (draft) moves
all four; #887 (draft, stacked on #749) then moves lean-c-frontend to
`9d5795b4`.

## Hosted CI and the tracker page

- CI on main last passed at `dec26285a` (#881, finished 10:30). The run at
  `1e059e495` (#883) is in progress and the run at `6fbcf15d3` (#889) is
  pending; the runs at `a9de9c420`, `4add11cbf`, `62b598f19`, `ad235c909`
  and `dea694b07` were cancelled by later pushes.
- The live page is generated from results of 10:32, at revision
  `dec26285a` (#881): 36 compile, 69 refused, 105 programs.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress (aggregates C #778 and the initialiser-order fix #785 merged) | 26–28 Dec |
| 5 | Driver for real builds | in progress | 27 Dec – 3 Jan; follows the tracker unblockers |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; #645 PR C2a #835 merged) | 22–23 Dec |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress (1c, constant folding, #863 merged) | 27 Dec – 3 Jan |
| 9 | Further language slices | in progress (volatile c-1a #883 merged; VLA design #873 open) | 3–10 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan |
| 11 | Hardening and debug information | in progress (P2a #866 and D1a #886 merged) | 3–10 Jan |
| 12 | Real code at scale | in progress (RC-1 #795 merged; D1–D4 recorded, #891) | 10–17 Jan |
| 13 | AArch64 | in progress (plan #757 and R2 #823 merged); not staffed | 17–31 Jan |
| 14 | C function specifications and Lean-toolchain interop | in progress (#872 open) | 3–10 Jan |

- **4.** Floats S3b (#878) is gating. Aggregates B (#771) is queued.
  Fn-ptr F3a (#752) and F3b-i (#782, on top of it) are in review. The
  functions unblocker's PRs A (#865, noreturn) and B (#907, static
  functions without a prototype) are in review.
- **6.** #645 C2b-prep (#906) is in review; C2b-i, the stack share in
  Flat, Mx and emission, is in progress on top of it.
- **8.** 2a, B1 (#895), is queued to merge.
- **9.** VLA PR 7a (#879) is queued to merge; 7b waits on lean-c-frontend
  #386. Volatile c-1b-i (#909) is in review.
- **11.** D1b1 (#902) is in review.
- **12.** RC-1b (#848) is in review.
- **13.** Not staffed. The plan's questions (`docs/design/AARCH64.md`
  section 8) are open.
- **14.** #699's second view (#872, TRUSTED) is queued to merge.

## Work in flight

Heads are the live PR heads at 11:30.

**Merge queue (serial).** #879, #895, #888, then #771, #853, #872, #885,
#904.

- #879 (`1281f8d1b`): milestone 9 VLA PR 7a, the `-fstack-clash-protection`
  setting recorded in the unit notes, and the dynamic-allocation gate
  (TRUSTED).
- #895 (`bb7fe7b55`): milestone 8 PR 2a, B1: 32-bit values set by a 64-bit
  copy. Micro suite instructions −9.19 % (geometric mean), corpus `.text`
  −9.25 %.
- #888 (`efb100fcc`): docs, pre-existing items from #781's later comments.
- #771 (`4c6813ff4`, draft): aggregates PR B, structure assignment
  (TRUSTED).
- #853 (`c6382969f`): the frozen unit's system files in `VerifiedCCSpec`
  (#731, TRUSTED).
- #872 (`3828b3b69`): milestone 14, the views at the last handoffs (#699,
  TRUSTED).
- #885 (`af36a7bf3`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #904 (`10873ef24`): tests, sub-harnesses that ran nothing or stopped
  early fail (#773).

**In review or gating.**

- #887 (`3d2740dcd`, draft): re-pin lean-c-frontend to `9d5795b4`, stacked
  on #749 (TRUSTED). Review round 5.
- #752 (`d50f19be5`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Round 10.
- #782 (`a876d0cd1`, draft): fn-ptr F3b-i, function-pointer parameters,
  results, members and conversions, stacked on #752 (TRUSTED). Round 9.
- #878 (`7bd160672`): floats S3b, floats switched on (#692, TRUSTED).
  Gating.
- #865 (`e54e507fe`): `_Noreturn` functions in the intake (functions
  unblocker PR A, TRUSTED). Round 8.
- #907 (`39d892820`): static functions without a prototype (functions
  unblocker PR B, TRUSTED).
- #848 (`e7b36c201`): milestone 12 RC-1b, integer members of static
  aggregates (#807). Round 6.
- #873 (`720c445b1`): milestone 9, the VLA and alloca design
  (`docs/design/VLA.md`). Round 16.
- #900 (`9e55596ac`): design note for the tracker sample theorems beyond
  fib and hanoi (`docs/design/TRACKER-THEOREMS.md`). Round 9.
- #910 (`ae9d26b65`): tracker sample theorems group A PR 1: rgb's C and
  machine-code theorems, proved (#698).
- #902 (`555c3bf41`): milestone 11 D1b1, source positions through Lc, Cfg
  and Mx.
- #906 (`653234e12`): #645 C2b-prep, frame out areas and wider environment
  operations.
- #909 (`df2c4a69f`): volatile c-1b-i, Mx vload/vstore through emission.

**No PR yet.** #645 C2b-i (in progress, on #906).

**Not staffed.** Milestone 13 (AArch64); #898 (the intake skips unused
static definitions whose types are refused).

**Other.**

- #749 (`3d2f1ef7d`, draft): port to lean-hardware-float's value-type API
  and adopt lean-c-frontend decision 56 (new pins for all four
  dependencies).
- #709 (`592a36476`, draft): aggregates plan. #712 (`ac5b62d62`, draft):
  fn-ptr plan.

**Requests to lean-c-frontend.** Open there: #356 (`__alignof__` of an
object), #379 (record only the noreturn GCC applies), #384 (calls through
a pointer to a qualified function type), #386 (a marker for a variably
modified type name erased from a `sizeof` operand; VLA PR 7b needs it).
Closed there, reaching here with a pin bump: #374 (`Program.eraseEnums`,
closed 09:55), #382 (`__builtin_constant_p` of address comparisons, closed
11:27), #365 (`__builtin_alloca`, closed 08:15).

## Recent merges on main

| PR | Merge commit | Time | What |
|---|---|---|---|
| #785 | `669aaba5c` | 07:36 | An initialiser list's values are evaluated in any order, C17 6.7.9p23 (TRUSTED) |
| #836 | `dcdec1abf` | 07:36 | Docs: pre-existing items from #781, #804 and #819 |
| #866 | `a6f5b6d56` | 07:56 | Milestone 11 P2a: the canary slot |
| #778 | `6d7cb72cb` | 08:02 | Aggregates PR C: arrays of arrays and pointers to arrays (TRUSTED) |
| #795 | `e3afb557b` | 08:32 | Milestone 12 RC-1: BoolInit's integer scanner |
| #784 | `d9afbcfc0` | 09:02 | PLAN.md: four stale passages |
| #863 | `3d5e9b36b` | 09:04 | Milestone 8 PR 1c: constant folding, the first pass of the schedule |
| #881 | `dec26285a` | 09:36 | `mutation_check`: a stop signal removes the scratch and ends the children (#779) |
| #835 | `a9de9c420` | 09:56 | #645 PR C2a: the stack the units' calls hold (TRUSTED) |
| #891 | `4add11cbf` | 10:03 | Milestone 12: decisions D1–D4 recorded |
| #821 | `62b598f19` | 10:08 | Pre-existing defects: fetch.sh, difftest, run.sh, unblockers' PRs and the docs (#766) |
| #883 | `1e059e495` | 10:21 | Volatile c-1a: IR vload/vstore through the IR semantics and the bridge |
| #897 | `ad235c909` | 10:43 | Tracker page: separate Compiles and Refused tables, theorem summaries, nauty's dreadnaut row |
| #886 | `dea694b07` | 11:02 | Milestone 11 D1a: a `.loc` line entry puts no bytes in its section (TRUSTED) |
| #889 | `6fbcf15d3` | 11:26 | Docs: Correctness and other docstrings, pre-existing items from #838, #840, #850 and #781 |

All on 20 Dec.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Items 1 (`lvcc-compile`,
  #483) and 2's foreign `PT_TLS` (#532), PIE linking and the AST-only
  image check (#648) are merged. Left: instantiating
  `CImplements.toImage`, which waits on #36 and #240 (both open). Last
  status comment 19 Dec 00:42.
- **#243** (lean-cc as Lake's C compiler): open. The in-repo Lake fixture
  passes `--check-image` for Lake's eager link; the issue's exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469); the
  shared-object variant comes with the `-shared` slice.

## Issues of interest

All open unless marked.

- **#729** (from lean-ffi-proofs): a call-in bridge, to be opened as a PR
  here in `VerifiedCCLogic`.
- **#731** (from lean-ffi-proofs): occurrence-keyed `systemFiles` in
  `VerifiedCCSpec`. PR #853, queued.
- **Milestone 14:** #240 (`CImplements.toImage`), #699 (the parts #237
  deferred; #872 queued).
- **#698**: tracker sample theorems; #900 and #910 in review.
- **#829, #844**: frontend miscompiles; #837 closed 08:32.
- **#748**: pre-existing test-harness defects.
- **#773**: sub-harness wrappers that accept an empty exit 0; #904 queued.
- **#783**: c17-153; #885 queued.
- **#719**: `Red.memcpy` picks `.undef` bytes at the copy (c17-149).
- **#514**: pointer-fragment copies (c17-143, c17-144).
- **#416**: objects of enumerated type have no access; lean-c-frontend
  #374 (closed) gives the route.
- **#861**: #645 PR C2a follow-ups from #835's review.
- **#867**: the intake accepts `inline main` (C17 6.7.4p4).
- **#868, #869, #870, #871**: floats follow-ups (variadic trailing
  arguments, arrays, qualified types, `FENV_ROUND` in `<math.h>`).
- **#874**: the intake accepts `sizeof` of a function designator (C17
  6.5.3.4p1).
- **#875**: noreturn by symbol.
- **#898**: skip unused static definitions whose types are refused. Not
  staffed.

## Waiting for Kim

- Five principles for the tracker sample theorems, from #900's section 13:
  what a printed fact means when output fails, premises about library state,
  corollaries that wait on #645, tracker-row changes and third-party ASTs,
  and C17 conditions the library contracts can't see.

The milestone 13 plan's questions (`docs/design/AARCH64.md` section 8) and
the milestone 11 plan's (`docs/design/HARDENING.md` section 9) are
answered: Kim accepted the recommendations on 20 Dec (about 09:05).
