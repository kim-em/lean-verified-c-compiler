# Status of lean-verified-c-compiler

As of 2026-12-21 about 11:30 AEDT, main at `d0b3aab9a` (#968, merged 11:26).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1` (#955 moves it to rc2). Pins
(`lake-manifest.json`): lean-c-frontend `9d5795b4` (Lake package
`LeanCFrontend`), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `cc7213ac`. #978 re-pins lean-c-frontend to `a467f1b8`;
lean-c-frontend's main is at `b431c5fc`, 13 commits further on.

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

No estimate moves since the 07:30 snapshot. What each one rests on:

- **4.** Both functions-unblocker PRs (#865, #907) are merged. Left in
  flight: fn-ptr F3a (#752) and F3b-i (#782), still the long pole;
  qualified floating types (#1016) and GNU statement expressions at
  statement position (#1025).
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. The frontend bump to `a467f1b8` (#978) and the driver refusals for
  the frontend's wrong folds (#982 for #980, #1006 for #997) are in merge
  batch 3. The next frontend pin bundles `b431c5fc` with a P1 fix now in
  final checks.
- **6.** The estimate holds if the remaining #645 PRs go through in one or
  two review rounds each.
- **8.** The pass framework (#713) and 2a, B1 (#895) are merged. Next: the
  integer -O1 reloads (M2, #1024), then the XMM-homes plan (#1017).
- **9.** Atomics A1 (#1010), volatile c-1c-iii (#1000) and c17-profile PR
  3b (#996) are merged. In flight: atomics A2 and A3, c17-profile 3c
  (#1008) and 3d, the #998 volatile proofs (#1023, #1031), M9 PR 1c
  (#981). VLA 7b waits on the frontend bump (#978); that is what holds the
  range.
- **10.** Waits on milestone 9's atomics (A1 merged; A2 and A3 not yet on
  origin).
- **11.** D1b3b-i (#983) and D1b3b-ii (#995) are merged.
- **12.** RC-1b (#848) is in merge batch 3. The milestone 12 plan has no PR
  yet. The estimate follows the tracker unblockers.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 is at its stop round. `CImplements.toImage` (#240) is the
  long pole.

## Work in flight

Heads are the live PR heads at about 11:30. "Draft" is marked; every other
PR is ready for review.

**Merge process.** PRs merge in gated batches. Batch 1 (#983, #907) and
the docs PRs #1007, #1013, #1011, #1001 merged at 09:43–09:53. Batch 2
(#996, #1000, #995, #968, #1010) merged at 11:26. Batch 3, queued: #1002,
#978, #982, #1006, #981, #966 or #973, #950, #1020, #848, #1015, #1019,
#1023, #1008, #1028. #752 and #782 join it when #752 reaches its stop
round.

**Batch 3.**

- #1002 (`f54168b7f`): a key-merge driver for the statement-deps goldens
  (merge-gate S1).
- #978 (`a78582599`): re-pin lean-c-frontend to `a467f1b8` (TRUSTED).
- #982 (`0743190d5`, draft): the driver refuses three GNU folds the pinned
  frontend gets wrong (#980). At its stop round.
- #1006 (`827dc72d0`, draft): the driver refuses a statement expression
  ending in an attribute statement (#997). At its stop round.
- #981 (`7c5e4df70`): M9 PR 1c, `Cfg.prune`, the `Cfg.Ok` declaration
  facts and the `Cfg.DynOk` checker.
- #966 (`1127a42cf`, draft): a dead pointer's fragment reads as its
  address byte (choice oracle C2a, TRUSTED).
- #973 (`0145c4327`, draft): a structure result returned in memory at the
  environment boundary (Q5 PR C1a-i, TRUSTED). At its stop round.
- #950 (`d0454cc4c`, draft): common symbols in the linked semantics (Q7
  PR B, TRUSTED).
- #1020 (`0c16f247d`, draft): tracker sample theorems, lcg and roman (#698,
  group A PR 4).
- #848 (`9f70327ee`): milestone 12 RC-1b, integer members of static
  aggregates (#807).
- #1015 (`0692e1ed7`, draft): typed static initialisers' references are
  used symbols (#922, TRUSTED).
- #1019 (`d6d6ffe9a`): d72-sequencing S1 (TRUSTED). At its stop round.
- #1023 (`b553d52b9`): volatile #998 A, label-avoidance infrastructure. At
  its stop round.
- #1008 (`8c57af9e6`): c17-profile PR 3c, writability per bit (TRUSTED). At
  its stop round.
- #1028 (`f16fdefa0`): inline type-changing accesses whose classification
  cannot matter (#361 P1, TRUSTED). At its stop round.

**In review.**

- #752 (`f02d847a9`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Round 23, after the approved trusted fix of round 22 (explicit
  `__builtin_` declarations refused).
- #782 (`f273eb450`, draft): fn-ptr F3b-i, stacked on #752 (TRUSTED). At
  its stop round; waits on #752.
- #1016 (`9e2584acf`): qualified floating types in the intake (#870,
  TRUSTED). Codex round 4. The same agent then takes #1024 (M2) and the
  XMM plan (#1017).
- #1025 (`51130410d`): GNU statement expressions at statement position
  (gnu-ext PR 1, TRUSTED). Round 3 next. To be stacked on #978; the pushed
  head is still on main.
- #1026 (`c7fb487ec`): d72-unions U2, a union member's address passed to a
  confined parameter of a static callee. Round 2.
- #1005 (`be5b7f1d7`, draft): `regate_plan.py` and the area-inputs manifest
  (merge-gate S2). Round 4.
- #1029 (`6d995f62e`, draft): `mutation_check` scratch under `/var/tmp`
  when `TMPDIR` is unset (follow-up of #1005).
- #1030 (`10df86401`): choice oracle C2b, the handovers resolve shared
  dead fragments; the refusal is a fault (TRUSTED). Stacked on #966; the
  untrusted ripple is in progress.
- #1031 (`53b3f15ba`, draft): volatile #998 B, straight-line and
  terminator sites run with label avoidance. Stacked on #1023.

**Open, not in a batch.**

- #872 (`3828b3b69`): milestone 14, the views at the last handoffs (#699,
  TRUSTED). At its stop round.
- #885 (`af36a7bf3`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #904 (`10873ef24`): tests, sub-harnesses that ran nothing or stopped
  early fail (#773).
- #938 (`4ae766c18`): driver refusals of the known frontend miscompiles,
  and TRUST.md's known-defects list (ledger 173 F, TRUSTED).
- #942 (`b82d297df`, draft): `Slice.intake`'s top-level loops over
  `toList`, linear in the kernel (#933, TRUSTED).
- #946 (`32f46758e`, draft): floating trailing arguments of variadic calls
  (Q4-0, #868, TRUSTED).
- #965 (`d16d57eca`, draft): the SSE class in the variadic layout (Q4-1,
  TRUSTED).
- #955 (`c51e780c0`): toolchain to `v4.38.0-rc2`, hardwarefloat to
  `v4.38.0-rc2-patch1`.

**Not yet on origin.** Atomics A2 and A3 (stacked on A1); c17-profile 3d,
volatility in the declared type (stacked on #1008); Q5 C1a-ii, calls out
returning structures in memory (encoding approved, in implementation);
volatile #998 C; void-pointer #361 P2 (`checkBackCast` redundancy); Q1 E1a
(waits for #978); the next lean-c-frontend pin; the milestone 12 plan.

**Other workstreams.** Docs follow-up #999 (DOC findings) has its own
agent. Tracker: the dreadnaut row is dense; the tracker theorems for lcg
and roman are #1020 (batch 3).

**Quake workstream.** See *Quake* below.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own, c17-154).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 07:30 snapshot.** #991 (`cd3ad8e84`), #983
(`2017202a3`), #907 (`4827b8bec`), #1007 (`39c44e008`), #1013
(`dabc8d706`), #1011 (`0829eeaff`), #1001 (`639359ee9`), #1000
(`a05424669`), #1010 (`a8aa6f82c`), #996 (`37464e390`), #995
(`fb8bc3e48`), #968 (`d0b3aab9a`).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). PR A, the lean-c-frontend option
  (lean-c-frontend #434), is in `a467f1b8`, which #978 pins. PR B, #950:
  in merge batch 3. Then PR C (`.comm` emission, the object model, the
  image check, lifting the intake refusal) and PR D (the driver's
  `-fcommon`).
- **Q1, enums.** E1a is approved and waits for #978, which carries
  lean-c-frontend's enum erasure (`Program.eraseEnums`, its #381).
- **Q4, floating trailing arguments of variadic calls.** Q4-0, #946
  (closes #868), and Q4-1, #965 (the SSE class): open, not in a batch.
- **Q5, structure assignment with `float` and `double` members.** PR A
  (#949) is merged. PR C1a-i, #973 (structure results returned in
  memory), is at its stop round. C1a-ii (calls out returning structures
  in memory) is in implementation. The `trace_t`, `sizebuf_t` and
  `model_t` copies wait for Q1 and for PR C.
- **Q6, subobject provenance.** PRs 3a (#954) and 3b, typed blocks (#996),
  are merged. 3c (#1008) is in merge batch 3; 3d is in progress.
- **Q8, small refusals.** PR A (#952, `goto` back) and PR B (#968,
  identity pointer casts, part of #808) are merged. Qualified floating
  types (#870) are #1016, in review.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last status comment on the
  issue: 19 Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is `9d5795b4`. #978, the bump to `a467f1b8`,
  is in merge batch 3; lean-c-ffi-proofs waits on it. `a467f1b8` includes
  the enum erasure (#381), the `__builtin_constant_p` folds (its issue
  #382), the kernel-cheap checker functions (#427, #437) and `-fcommon`
  (#434).
- **#933** (from lean-c-ffi-proofs): open. `Slice.intake`'s top-level
  loops over `toList`; PR #942 (draft, not in a batch).
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. The issue's exit, a
  pinned third-party Lake package, needs `lean.h` and so comes after
  milestone 9 (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.

New issues, all open:

- **#375**: legacy per-placement UB rules, existential for exhaustion.
  Blocks the tracker's arena theorem.
- **#980**: the driver should refuse three GNU constant folds the frontend
  gets wrong; #982 does it (batch 3).
- **#986**: pre-existing difftest and bench test gaps (from #985's review).
- **#987**: an environment object declared only with an enumerated type
  has an unconstrained block size (c17-168).
- **#989**: `Slice.prune` drops a system-header definition named only by a
  retained typed initialiser.
- **#990**: debug-section read-back refuses compressed debug sections (a
  trusted inflate would lift it).
- **#992**: weak resolution reads the frontend's merged weak, which GCC's
  binding can contradict (asm-label alternate names).
- **#1021**: an `__asm__` label on a GNU builtin's declaration redirects its
  direct call (wrong code on main). Fixed by #752.
- **#1027**: a statement expression ending in a null statement, such as
  `({ 1; ; })`, gets type `void`. Fixed by #978's pin; closes when #978
  merges.
