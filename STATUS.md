# Status of lean-verified-c-compiler

As of 2026-12-21 about 23:30 AEDT, main at `993c53d08` (#1111, merged 22:42).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `650ee909` (Lake package `LeanCFrontend`, #1096), lean-verified-asm
`4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`. lean-c-frontend's
main is at `30eb0bdd`, 4 commits past `650ee909`; the next pin bump (bump 4)
follows batch 5.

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
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 23–24 Dec (was 22–23 Dec) |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan |
| 9 | Further language slices | in progress | 3–10 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan |
| 11 | Hardening and debug information | in progress | 3–10 Jan |
| 12 | Real code at scale | in progress | 14–24 Jan |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan |

One estimate moved since the 19:30 snapshot: milestone 6. What each one
rests on:

- **4.** The pin bump #1096 merged at 21:19, so fn-ptr F3a (#752) no longer
  waits for it; F3b-i (#782, draft) is stacked on #752. Qualified and
  general floats (#1090, for #1034) is in batch 5.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. The pin bump to `650ee909` (#1096) is merged; next is batch 5, then
  pin bump 4.
- **6.** Moved by a day: #645 is open, no #645 PR is open on origin, and none
  merged since 19:30.
- **8.** The VLA lane, below; all of it is in batch 5.
- **9.** The subobject pointer design (#1037), member representation C2
  (#1105) and volatile c-2a-i (#1079) are open; member representation C1
  (#1057) is in batch 5. d72-unions U1 (#1086) is held for Kim (ledger 185).
- **10.** Waits on milestone 9's atomics (A1 merged; no A2 or A3 PR on
  origin).
- **11.** No change since 19:30.
- **12.** No musl test counts as evidence until a correctness theorem covers
  attributed (weak-alias) links (`WF.noFunAttrs`). The musl profile design
  (#1047) is in review; the commons design (#1063, draft) is in batch 5.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 is in batch 5. `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads at about 23:30. "Draft" is marked; every other
PR is ready for review.

**Merge process.** PRs merge in gated batches. Batch 4 has landed (#955,
#1096). Batch 5 is being assembled on main `993c53d08`. #1043 resumes
after #1030 lands, in batch 6.

**Batch 5**, in merge order:

- #885 (`2332d0696`): a decay of an array type with no run-time length asks
  no bytes (TRUSTED).
- #1106 (`4e0741171`): tracker theorem, heapsort (#698).
- #1081 (`091bd9826`): VLA 4a-i, the flat dynamic pointer rules.
- #1085 (`dba51f136`): VLA 4a-ii-a, the flat activation's stack pointer is
  a field.
- #1092 (`5a4aee873`): VLA 4a-ii-b, the frame layout's outgoing area and the
  dynamic header.
- #1098 (`4d8bfc6ac`): VLA 4a-ii-c, the flat dynamic state.
- #1082 (`e18bf7c35`): VLA pre-7b-4a, the intake's checks reach the VLA
  statements' and nodes' operands (TRUSTED).
- #1100 (`6511ff114`): VLA pre-7b-4b, variably modified types with the
  holdback (TRUSTED).
- #1084 (`a8be674e2`): VLA pre-7b-3, the checks of lean-c-frontend #219's
  evaluated `sizeof *p` (TRUSTED).
- #1091 (`5a35b9006`): VLA 7c-1, alloca re-specified to lean-c-frontend
  #365's node (TRUSTED).
- #1080 (`5e10fd7e6`), #1087 (`907984e2a`), #1088 (`5f638ada5`): VLA 1d-i,
  1d-ii, 1d-iii.
- #1110 (`f1ec7f374`): tests for lean-c-frontend #482 (`__builtin_alloca`).
- #1063 (`30b9c8d82`, draft): design, common symbols as real `.comm`
  (ledger 183).
- #1102 (`fb3df60f3`): an allocated `STT_COMMON` is an object (a defect
  recorded on #1068, TRUSTED).
- #1083 (`0cf2485e2`): tracker, isqrt and crc32 (#698).
- #942 (`6edf645b1`): `Slice.intake`'s top-level loops over `toList` (#933,
  TRUSTED).
- #1057 (`2400b65e5`): member accesses through a converted pointer carry
  `C.MemberRepr` (#599 class C, C1, TRUSTED).
- #1090 (`c4af76c96`): floats credited only for a refused floating type
  (#1034, TRUSTED).
- #1104 (`4c6d91dee`, draft): Q7 PR 1, the link and object models for
  common symbols (#1075, TRUSTED).
- #872 (`1841544aa`): the views at the last handoffs (#699, TRUSTED).
- #1015 (`25690ed4e`): typed static initialisers' references are used
  symbols (#922, TRUSTED).
- #1070 (`5dbd63811`): d72-sequencing S3, the effective type rule in
  `slice.call-order` (TRUSTED).
- #1113 (`ba04866e1`): no objects of incomplete array type (#1107,
  TRUSTED).

**Batch 6 (next)**, in merge order:

- #1030 (`22880fe88`): choice oracle C2b, the handovers resolve shared dead
  fragments (TRUSTED).
- #1008 (`96228d75d`): c17-profile PR 3c, writability per bit (TRUSTED).
- #1048 (`26a7035b6`, draft): c17-profile PR 3d, volatility per bit
  (TRUSTED).
- #1025 (`3b0cdb7c2`): GNU statement expressions at statement position
  (TRUSTED). Follow-ups in #1044.
- The `Resolve.blk` follow-up to #1015 (no PR on origin yet).

**In review.**

- #1037 (`82ab34c8e`): design, pointers that carry the subobject they
  designate (decision 52:b). Follow-ups: issues #1066, #1067, #1093, #1094,
  #1095. Ledger 185 G asks Kim about its scope.
- #1047 (`42d93f86d`): milestone 12 D3, the musl profile (design).
- #1105 (`d241e0f63`): `slice.pun` admits member chains the semantics
  recognises (#599 C2, TRUSTED).
- #1115 (`e6ccd41a9`, draft): Q7 PR 2, the image check's evidence for our
  common symbols (#1068, TRUSTED).
- #752 (`953e68472`): fn-ptr F3a, function pointers in the intake
  (TRUSTED).
- #1005 (`99b4e5b24`, draft): `regate_plan.py` and the area-inputs manifest
  (merge-gate S2).

**Held.**

- #1086 (`2e03f108e`, d72-unions U1), for Kim's ledger 185 H.
- Q7 PR 3 (issue #1076, the `Correctness.lean` statement for common
  symbols), for Kim's ledger 186.

**Open, not in a batch.** #782 (`f273eb450`, draft, fn-ptr F3b-i, stacked
on #752); #1043 (`7addcf906`, draft, Quake Q5 C1a-ii, resumes after batch
6); #1055 (`92f89194a`, draft, the driver accepts `-fcommon`); #1079 (`805a67a4f`, volatile c-2a-i); #1101 (`98c2560fb`,
tracker theorems isqrt and crc32, proved).

**Follow-ups filed.** #1112 (the frontend-header pruning test on a real
pinned run's record); #1114 (system-header leniency keyed by presumed
name); #1116 (flexible-member structures and zero-length arrays at the link
boundary).

**Other workstreams.** Docs follow-up #999 (DOC findings) is open. Tracker
sample theorems (#698): heapsort (#1106) and isqrt and crc32 (#1083) are in
batch 5.

**Quake workstream.** See *Quake* below.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the less-defined gap for unsequenced
accesses through union pointers the environment hands over).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 19:30 snapshot.** #1096 (`a16f34198`, 21:19): the
lean-c-frontend pin bump to `650ee909`. #1108 (`e60affb99`, 21:56):
LowerTests skips fixtures with any preprocessing directive. #1111
(`993c53d08`, 22:42): a frozen unit's system files named as its locations
name them. Closed unmerged: #1054, #1056.

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). The design for real `.comm` is
  #1063 (batch 5). Its PRs: PR 1, link and object model (#1075, PR #1104,
  batch 5); PR 2, image check (#1068, PR #1115, in review); PR 3, statement
  (#1076, held for ledger 186); PR 4, emission (#1077); the driver (#1055,
  draft). #1102 (batch 5) fixes a pre-existing ELF reader defect recorded
  on #1068.
- **Q1, enums.** E1a: no PR on origin.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) and
  Q4-1 (#965) are merged.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft), resuming after batch 6.
- **Q6, subobject provenance.** 3c (#1008) and 3d (#1048, draft) are in
  batch 6. The subobject pointer redesign is #1037.
- **Q8, small refusals.** Qualified floating types (#1016) are merged.

## Issues of interest

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last comment on the issue: 19
  Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is `650ee909` (#1096, merged 21:19). The next
  bump (pin bump 4) follows batch 5.
- **#1071** (from lean-c-ffi-proofs): open. Asks for a lean-c-frontend pin
  at `6a46f80a` or later; main's pin `650ee909` (#1096) contains it.
- **#1072** (from lean-c-ffi-proofs): open. `EnvSpec.topLevel` cannot name
  the called function.
- **#933** (from lean-c-ffi-proofs): open. PR #942 is in batch 5.
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. Its exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.

Other issues, state as of 23:30:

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
- **#1044** (open): gnu-ext PR 1 follow-ups.
- **#1060** (open): `slice.call-order`, a nested assignment counts its own
  access key twice at the 64-access cap (#1042).
- **#1061** (open): hypothetical element of an empty flexible array member.
- **#1062** (open): `litZeroAgg` omits bit-field coordinates.
- **#1064** (open): an SSA value lemma for mixed links whose skipped units
  are not in SSA form.
- **#1065** (open): `tracker_test` should check each MANIFEST record's
  used-by against `programs.toml`.
- **#1066, #1067, #1093, #1094, #1095** (open): split from #1037, above.
- **#1097** (open, not staffed): the union-pointer less-defined gap, above.
- **#1107** (open): foreign incomplete arrays of non-scalar elements get an
  unconstrained block size; #1113 (batch 5) fixes it.
- **#1109** (open): Lake does not track files that test modules read at
  elaboration time.
- **#1112, #1114, #1116** (open): follow-ups, above.

## Open decisions for Kim

- Ledger 185: the 21 Dec guarantee digest (six blocks, C–H).
- Ledger 186: the `Correctness.lean` statement shape for common symbols
  (#1063's design, lands in Q7 PR 3, #1076).
