# Status of lean-verified-c-compiler

As of 2026-12-21 about 15:30 AEDT, main at `ba49515de` (#1031, merged 14:35).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1` (#955 moves it to rc2). Pins
(`lake-manifest.json`): lean-c-frontend `a467f1b8` (Lake package
`LeanCFrontend`), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `cc7213ac`. lean-c-frontend's main is at `8a79910a`, 16
commits past `a467f1b8`; the next pin bump targets `04bd13ea`, two commits
behind that main.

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

No estimate moves since the 11:30 snapshot. What each one rests on:

- **4.** In flight: fn-ptr F3a (#752) and F3b-i (#782, draft), still the
  long pole; qualified floating types (#1016, batch 3c); GNU statement
  expressions at statement position (#1025, next batch).
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. The frontend pin `a467f1b8` (#978) and the driver refusals for the
  frontend's wrong folds (#982, #1006) are merged. Next: the pin bump to
  `04bd13ea` (batch 4), and #1056 (`__builtin_expect` hint), in review.
- **6.** The estimate holds if the remaining #645 PRs go through in one or
  two review rounds each.
- **8.** M2, SSA of the non-floating temporaries (#1052), is in batch 3c.
  Then the XMM-homes plan (#1017) and PR 1d (linearise/SSA, not yet on
  origin).
- **9.** M9 PR 1c (#981) and volatile #998 A (#1023) and B (#1031) are
  merged. In flight: c17-profile 3c (#1008, next batch) and 3d (#1048,
  draft), volatile #998 C (#1039, draft), choice oracle C2a/C2b (#966,
  #1030, batch 3c). The VLA/alloca plan is not yet on origin.
- **10.** Waits on milestone 9's atomics (A1 merged; A2 and A3 not yet on
  origin).
- **11.** No change since 11:30.
- **12.** RC-1b (#848) is in batch 3c. The musl profile design (#1047) is
  in review.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 is a 3c candidate if its head arrives by the cutoff.
  `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads at about 15:30. "Draft" is marked; every other
PR is ready for review.

**Merge process.** PRs merge in gated batches. Batch 3c is being assembled
and gated now; the cutoff for late heads is 17:00. Batch 4 follows 3c. The
next batch follows batch 4.

**Batch 3c.**

- #1026 (`8881c5481`): d72-unions U2, a union member's address passed to a
  confined parameter of a static callee.
- #848 (`5c2046322`): milestone 12 RC-1b, integer members of static
  aggregates scanned like integer objects (#807).
- #885 (`1007d4543`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #1016 (`ab2414900`): qualified floating types in the intake (#870,
  TRUSTED).
- #1052 (`6ea8e7bab`): M2, SSA of the non-floating temporaries, and the SSA
  value lemma (#1024).
- #1028 (`a9c8a7e9a`): inline type-changing accesses whose classification
  cannot matter (#361 P1, TRUSTED).
- #1020 (`7e36d5280`): tracker sample theorems, lcg and roman (#698, group
  A, PR 4).
- #1059 (`4a8447ac9`): tracker sample theorems, revcast and gcdkr (#698,
  group A, PR 5).
- #1058 (`ff9b73f7b`): tracker, nauty's dense isomorphism (dreadnaut in
  dense mode).
- #1042 (`4f6aa30ba`): d72-sequencing S2, `slice.call-order` refuses only
  pairs a call can separate.
- #1029 (`6ac328ce2`, draft): `mutation_check` scratch under `/var/tmp`
  when `TMPDIR` is unset.
- #966 (`ca5e20cdc`): a dead pointer's fragment reads as its address byte
  (choice oracle C2a, TRUSTED).
- #1030 (`7fb6bf051`): C2b, the handovers resolve shared dead fragments;
  the refusal is a fault (TRUSTED).

Join 3c if their heads arrive by 17:00: #938 (`2166ec195`, driver
refusals of the known frontend miscompiles and TRUST.md's known-defects
list, TRUSTED), #965 (`0b785ca79`, the SSE class in the variadic layout,
Quake Q4-1, TRUSTED), #872 (`1100704a3`, the views at the last handoffs,
#699, TRUSTED), #1045 (`e2e0b01c6`, `checkBackCast` removed, #361 P2,
TRUSTED). #1039 (`0744fc3c7`, draft, volatile #998 C: calls, entry and
cleanup) joins if it makes the cutoff, otherwise the next batch.

**Batch 4, after 3c.** #955 (`c51e780c0`): toolchain to `v4.38.0-rc2`,
hardwarefloat to `v4.38.0-rc2-patch1`; it currently conflicts with main.
Then the lean-c-frontend pin bump `a467f1b8` → `04bd13ea` (not yet a PR).

**Next batch.**

- #1008 (`0bf06db03`): c17-profile PR 3c, typed blocks, writability per
  bit (#597, TRUSTED).
- #1015 (`2df240446`): typed static initialisers' references are used
  symbols (#922, TRUSTED).
- #1025 (`691996936`): GNU statement expressions at statement position
  (gnu-ext PR 1, TRUSTED). Follow-ups in #1044.
- #1039, if it misses 3c.

**In review.**

- #1037 (`85214e39f`): design, pointers that carry the subobject they
  designate (decision 52:b), narrowed. Follow-ups split out as issues
  #1066 (subobject-precise `__builtin_object_size` and `_chk` contracts)
  and #1067 (intake lifts for designated union and flexible-array
  accesses).
- #1063 (`8104bf74d`, draft): design, common symbols as real `.comm`, and
  `TotalStatement` over resolution (ledger 183). The image check moved to
  issue #1068.
- #1047 (`299632596`): milestone 12 D3, the musl profile (design).
- #1057 (`35305ed21`): member accesses through a converted pointer carry
  `C.MemberRepr` (#599 class C, C1, TRUSTED).
- #752 (`5407f47bc`): fn-ptr F3a, function pointers in the intake (tables,
  indirect calls; rpn compiles), with explicit `__builtin_` declarations
  refused (TRUSTED).
- #782 (`f273eb450`, draft): fn-ptr F3b-i, stacked on #752 (TRUSTED).
- #1043 (`46b7910fc`, draft): a call out whose result is returned in
  memory (Quake Q5 PR C1a-ii, TRUSTED).
- #1048 (`edf4b1112`, draft): volatility per bit (c17-profile PR 3d, #597,
  Quake Q6, TRUSTED).
- #1005 (`51c836770`, draft): `regate_plan.py` and the area-inputs
  manifest (merge-gate S2).
- #1056 (`752a4ac8c`): the driver refuses a `__builtin_expect` hint the
  frontend drops (`driver.expect-hint`, #358).

**Open, not in a batch.**

- #942 (`d5b525517`, draft): `Slice.intake`'s top-level loops over
  `toList`, linear in the kernel (#933, TRUSTED).
- #1054 (`d3f6f1bd3`, draft): emit common definitions, admit them at
  intake, refuse foreign winners (#960, TRUSTED).
- #1055 (`92f89194a`, draft): the driver accepts `-fcommon` (#960, PR D,
  TRUSTED).

**Not yet on origin.** The sequencing and unions unblocker; PR 1d
(linearise/SSA); the VLA/alloca plan; atomics A2 and A3; the
lean-c-frontend pin bump to `04bd13ea`.

**Other workstreams.** Docs follow-up #999 (DOC findings) has its own
agent. Tracker sample theorems (#698): lcg, roman (#1020), revcast and
gcdkr (#1059) are in batch 3c.

**Quake workstream.** See *Quake* below.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own, c17-154).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 11:30 snapshot.**

- Batch 3a, 13:42–13:43: #1002 (`d0537b33e`), #1023 (`937c59653`), #904
  (`a70c5fa82`), #1019 (`9121b1422`), #950 (`1c27acd26`), #1033
  (`67ab12849`).
- Batch 3b, 14:33–14:35: #978 (`e5273c082`), #982 (`4070a2f1e`), #1006
  (`6dce59e74`), #981 (`18baa5f02`), #946 (`8475a35d6`), #973
  (`7cda9c75e`), #1031 (`ba49515de`).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). PR A (lean-c-frontend #434) is in
  the pinned `a467f1b8`. PR B (#950) is merged. The design for real `.comm`
  is #1063 (in review); PR C is #1054 and PR D is #1055 (both draft); the
  image check is issue #1068 (and #960).
- **Q1, enums.** E1a was waiting for #978, now merged; not yet on origin.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) is
  merged and closed #868. Q4-1, #965 (the SSE class), is a 3c candidate.
- **Q5, structure assignment with `float` and `double` members.** PR A
  (#949) and PR C1a-i (#973) are merged. C1a-ii is #1043 (draft, in
  review).
- **Q6, subobject provenance.** 3a (#954) and 3b (#996) are merged. 3c
  (#1008) is in the next batch; 3d is #1048 (draft, in review). The
  subobject pointer redesign is #1037.
- **Q8, small refusals.** Qualified floating types (#870) are #1016, in
  batch 3c.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last comment on the issue: 19
  Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is now `a467f1b8` (#978, merged 14:33). It
  includes the enum erasure (#381), the `__builtin_constant_p` folds (its
  issue #382), the kernel-cheap checker functions (#427, #437) and
  `-fcommon` (#434). The next bump, to `04bd13ea`, is in batch 4.
- **#933** (from lean-c-ffi-proofs): open. PR #942 (draft, not in a
  batch).
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. Its exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.

Other issues, state as of 15:30:

- **#375** (open): legacy per-placement UB rules, existential for
  exhaustion. Blocks the tracker's arena theorem.
- **#980** (open): the three GNU folds; the driver refusal #982 is merged.
- **#986** (open): pre-existing difftest and bench test gaps.
- **#987** (open): an environment object declared only with an enumerated
  type has an unconstrained block size (c17-168).
- **#989** (open): `Slice.prune` drops a system-header definition named
  only by a retained typed initialiser.
- **#990** (open): debug-section read-back refuses compressed debug
  sections.
- **#992** (open): weak resolution reads the frontend's merged weak, which
  GCC's binding can contradict.
- **#997** (open): frontend GNU folds that differ from GCC beyond #980.
- **#1021** (open): an `__asm__` label on a GNU builtin's declaration
  redirects its direct call (wrong code on main). Fixed by #752.
- **#1027** (closed at 14:33 with #978's pin).
- **#1044** (open): gnu-ext PR 1 follow-ups.
- **#1060** (open): `slice.call-order`, a nested assignment counts its own
  access key twice at the 64-access cap (#1042).
- **#1061** (open): hypothetical element of an empty flexible array member.
- **#1062** (open): `litZeroAgg` omits bit-field coordinates.
- **#1064** (open): an SSA value lemma for mixed links whose skipped units
  are not in SSA form.
- **#1065** (open): `tracker_test` should check each MANIFEST record's
  used-by against `programs.toml`.
- **#1066, #1067, #1068** (open): split from #1037 and #1063, above.

## Open decisions for Kim

None.
