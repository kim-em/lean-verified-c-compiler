# Status of lean-verified-c-compiler

As of 2026-12-22 about 00:50 AEDT, main at `5caaf24db` (#1015, merged 00:46),
just after batch 5 landed. All times are AEDT.
After the snapshot, #1131 (`d624f6a9d`) and #1127 (`082408491`) merged; main is now `082408491`.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `650ee909` (Lake package `LeanCFrontend`, #1096), lean-verified-asm
`4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`. lean-c-frontend's
main is at `e08fb0ca`, 5 commits past `650ee909`; the next pin bump (bump 4)
follows batch 5 and has no PR on origin yet.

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
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 23–24 Dec, at risk |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan |
| 9 | Further language slices | in progress | 3–10 Jan |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan |
| 11 | Hardening and debug information | in progress | 3–10 Jan |
| 12 | Real code at scale | in progress | 14–24 Jan |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan |

No estimate moved since the 23:30 snapshot; milestone 6's is now at risk.
What each one rests on:

- **4.** Batch 5 brought qualified and general floats (#1090, for #1034)
  and member representation C1 (#1057). The fn-ptr stack is #752 (F3a,
  ready), #782 (F3b-i, draft, on #752) and #1141 (F3b-ii, draft, on
  #782). nauty's aggregates PR 1 is #1126; see *nauty* below.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. Batch 5 has landed; next is pin bump 4, with batch 6.
- **6.** At risk: #645 is open, and no #645 PR is open on origin or merged
  since 19:30. Without one by about 12:00 on 22 Dec, the estimate moves by a
  day.
- **8.** The VLA lane's batch-5 PRs have all landed (4a-i to 4a-ii-c, 1d-i
  to 1d-iii, pre-7b-3, pre-7b-4a, pre-7b-4b, 7c-1). No further VLA PR is on
  origin.
- **9.** Member representation C1 (#1057) has landed. The subobject pointer
  design (#1037), member representation C2 (#1105), volatile c-2a-i (#1079)
  and c-2b-i (#1136) are open. d72-unions U1 (#1086) is held for Kim
  (ledger 185).
- **10.** Waits on milestone 9's atomics (A1 merged; no A2 or A3 PR on
  origin).
- **11.** No change since 23:30.
- **12.** No musl test counts as evidence until a correctness theorem covers
  attributed (weak-alias) links (`WF.noFunAttrs`). The musl profile design
  (#1047) is in review; the commons design (#1063) has landed.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 is in batch 6; #1122 (for #1072) and #1131
  (`Libc.hostedTopAt`) are in review. `CImplements.toImage` (#240) is the
  long pole.

## Work in flight

Heads are the live PR heads at about 00:50. "Draft" is marked; every other
PR is ready for review.

**Merge process.** PRs merge in gated batches. Batch 5 has landed: 22 PRs,
00:36 to 00:46 (listed under *Merged since the 23:30 snapshot*). Of the
PRs batch 5 named, #885 (`2332d0696`) and #872 (`1841544aa`) were held
out of it to be ported to main; they are in batch 6. #1070 was withdrawn
and closed unmerged: d72-sequencing S3 is unsound under the `.unchecked`
profile, and #1145 tracks reviving it. #1043 resumes after #1030 lands, in
batch 6.

**Batch 6 (next)**, in merge order:

- #1030 (`22880fe88`): choice oracle C2b, the handovers resolve shared dead
  fragments (TRUSTED).
- #1008 (`96228d75d`): c17-profile PR 3c, writability per bit (TRUSTED).
- #1048 (`26a7035b6`, draft): c17-profile PR 3d, volatility per bit
  (TRUSTED).
- #1025 (`3b0cdb7c2`): GNU statement expressions at statement position
  (TRUSTED). Follow-ups in #1044.
- The `Resolve.blk` follow-up to #1015 (no PR on origin yet).
- #1101 (`98c2560fb`): tracker theorems, isqrt and crc32, proved (#698).
  It merges before #885.
- #885 (`2332d0696`): a decay of an array type with no run-time length
  asks no bytes (TRUSTED); being ported to main.
- #872 (`1841544aa`): the views at the last handoffs (#699, TRUSTED);
  being ported to main.

**In review.**

- #1037 (`74b0c6541`): design, pointers that carry the subobject they
  designate (decision 52:b). Follow-ups: issues #1066, #1067, #1093, #1094,
  #1095. Ledger 185 G asks Kim about its scope.
- #1047 (`5b6624551`): milestone 12 D3, the musl profile (design).
- #1105 (`6206871e2`): `slice.pun` admits member chains the semantics
  recognises (#599 C2, TRUSTED).
- #1115 (`0cf9f3153`, draft): Q7 PR 2, the image check's evidence for our
  common symbols (#1068, TRUSTED).
- #752 (`f851f2e44`): fn-ptr F3a, function pointers in the intake
  (TRUSTED).
- #1126 (`47d2d5a7f`): uninitialised unions whose members all cover them
  (nauty's `struct sigaction`; nauty aggregates PR 1, TRUSTED).
- #1136 (`15441e1d9`): volatile c-2b-i, `vols_in` and `vols_correspond`
  for any volatile objects (#998).
- #1137 (`e0e558433`): decision-72 rows and refusals for five soundness
  gaps from the sop-185 second opinion (TRUSTED).
- #1122 (`dbfd2cb58`): the shared view names each function block's
  function (closes #1072, TRUSTED).
- #1131 (`8eb410f5b`): `Libc.hostedTopAt` (TRACKER-THEOREMS PR 1a, first
  part, TRUSTED).
- #1127 (`d6d43be42`): tracker classification, an out-of-place structure
  assignment is aggregates, not builtins.
- #1125 (`144dbe193`): Lake tracks the fixture files test modules read
  while they elaborate (closes #1109).
- #1005 (`e595a68a3`, draft): `regate_plan.py` and the area-inputs manifest
  (merge-gate S2).

**Held.**

- #1086 (`2e03f108e`, d72-unions U1), for Kim's ledger 185 H.
- #1119 (`be068cb2c`, draft): Q7 PR 3, the `Correctness.lean` statement for
  common symbols (#1076), for Kim's ledger 189 (approving its statement
  text). Statement text only; its
  Codex rounds come first.

**Open, not in a batch.** #782 (`748a20fa7`, draft, fn-ptr F3b-i, stacked on
#752); #1141 (`8003e1c9a`, draft, fn-ptr F3b-ii, stacked on #782); #1043
(`7addcf906`, draft, Quake Q5 C1a-ii, resumes after batch 6); #1055
(`92f89194a`, draft, the driver accepts `-fcommon`); #1079 (`805a67a4f`,
volatile c-2a-i); #1120 (`bfa7f2f51`, draft, tracker theorems digits, endian and
bytes).

**Follow-ups filed.** #1112 (the frontend-header pruning test on a real
pinned run's record); #1114 (system-header leniency keyed by presumed
name); #1116 (flexible-member structures and zero-length arrays at the link
boundary).

**Other workstreams.** Docs follow-up #999 (DOC findings) is open. Tracker
sample theorems (#698): heapsort (#1106) and isqrt and crc32 as plain
classics (#1083) have landed; #1101 is in batch 6 and #1120 is open.

**Quake and nauty workstreams.** See *Quake* and *nauty* below.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the less-defined gap for unsequenced
accesses through union pointers the environment hands over).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 23:30 snapshot.** Batch 5, in merge order:

- #1106 (`905ba0dee`, 00:36): tracker theorem, heapsort (#698).
- #1081 (`e9a939952`, 00:36): VLA 4a-i, the flat dynamic pointer rules.
- #1085 (`00b2175b7`, 00:37): VLA 4a-ii-a, the flat activation's stack
  pointer is a field.
- #1092 (`66059d8dc`, 00:37): VLA 4a-ii-b, the frame layout's outgoing area
  and the dynamic header.
- #1098 (`356b1523f`, 00:38): VLA 4a-ii-c, the flat dynamic state.
- #1082 (`f53c16df6`, 00:38): VLA pre-7b-4a, the intake's checks reach the
  VLA statements' and nodes' operands (TRUSTED).
- #1100 (`2e4d63e73`, 00:39): VLA pre-7b-4b, variably modified types with
  the holdback (TRUSTED).
- #1084 (`bd15ff1fe`, 00:39): VLA pre-7b-3, the checks of lean-c-frontend
  #219's evaluated `sizeof *p` (TRUSTED).
- #1091 (`6bf3c4343`, 00:40): VLA 7c-1, alloca re-specified to
  lean-c-frontend #365's node (TRUSTED).
- #1080 (`d4c0ac38c`, 00:40), #1087 (`4648f42ca`, 00:41), #1088
  (`12200a312`, 00:41): VLA 1d-i, 1d-ii, 1d-iii.
- #1110 (`8166557cf`, 00:42): tests for lean-c-frontend #482
  (`__builtin_alloca`).
- #1063 (`099cd8107`, 00:42): design, common symbols as real `.comm`
  (ledger 183).
- #1102 (`4745197a0`, 00:43): an allocated `STT_COMMON` is an object
  (TRUSTED).
- #1083 (`a66618cb8`, 00:43): tracker, isqrt and crc32 as plain classics
  (#698).
- #942 (`a4ac043fa`, 00:44): `Slice.intake`'s top-level loops over
  `toList` (closes #933, TRUSTED).
- #1057 (`c815e9fc9`, 00:44): member accesses through a converted pointer
  carry `C.MemberRepr` (#599 class C, C1, TRUSTED).
- #1090 (`eb0e8bed9`, 00:45): floats credited only for a refused floating
  type (closes #1034, TRUSTED).
- #1104 (`4ecd7172a`, 00:45): Q7 PR 1, the link and object models for
  common symbols (#1075, TRUSTED).
- #1113 (`daf95385b`, 00:46): no objects of incomplete array type (closes
  #1107, TRUSTED).
- #1015 (`5caaf24db`, 00:46): typed static initialisers' references are
  used symbols (closes #922, TRUSTED).

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-21T11:03:39Z · revision
29b9253fb" (results of 22:03 on 21 Dec; deployed 23:12). It predates batch
5. A tracker build at `919dafeae` (the 23:30 snapshot) started at 23:52 and
is still running; none has started on a batch-5 commit.

On that page, 53 of 116 programs compile and 63 are refused. Unblockers
with only-blocker programs: atomics 4 (lean-binarytrees, lean-deriv,
lean-rbmap, refcount); fn-ptr 3 (inih, qsort, rpn); gnu-ext 3
(halfsiphash, kadane, siphash); vla 3 (bg-fannkuchredux, bg-spectralnorm,
pascal); aggregates 2 (embench-depthconv, inssort); common 2 (quake,
tentative); and one each for floats, abi-domain, varargs-defs, functions,
jumps, volatile, builtins, enums-abi, attributes, pragma, names, driver,
provenance, d72-unions, d72-sequencing, pic, codegen-settings, tls, asm,
complex, hardening-debug, unsupported, computed-goto, flexible-init,
math-builtins, return-void-expr and frontend.

Per-program blockers of the rows followed here:

- **quake**: common (68 `driver.option` diagnostics, `-fcommon`).
- **nauty-geng**: fn-ptr, volatile (160 diagnostics).
- **nauty-dreadnaut** and **nauty-dreadnaut-dense**: fn-ptr, aggregates,
  volatile (320 diagnostics).

The page shows each unit's first refusing stage only, so lifting a kind can
expose others.

## nauty

The tracker's three nauty rows are refused. Batch 5 changed no nauty or
Quake refusal. Re-probed on main `5caaf24db`:

- **geng**: 4 of 7 units refused; fn-ptr 154, volatile 6.
- **dreadnaut** (sparse and dense, identical): 6 of 11 units refused;
  fn-ptr 282, aggregates 22 (18 padded structure assignments, 4 unions
  without an initialiser), volatile 16.

The order of blockers: the fn-ptr stack (#752, then #782, draft, then
#1141, draft); then the volatile c-2 lane (#1079, #1136; c-2b-ii not on
origin); then, for dreadnaut only, aggregates PR 2 (no PR on origin; the 4
union locals are #1126, in review). Each unit shows only its first
refusing stage, so lifting these can expose more.

Estimates: geng compiles 25–27 Dec, after the fn-ptr stack and the volatile
c-2 lane. dreadnaut (sparse and dense together) compiles 26–29 Dec, after
aggregates PR 2 as well. The long poles are the fn-ptr stack (two drafts)
and the volatile c-2 lane.

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). The design (#1063) and PR 1, the
  link and object model (#1075, PR #1104), landed in batch 5, with #1102's
  ELF reader fix. Next: PR 2, image check (#1068, PR #1115, draft); PR 3,
  statement (#1076, PR #1119, draft, held for ledger 189); PR 4, emission
  (#1077, no PR); the driver (#1055, draft).
- **Q1, enums.** E1a: no PR on origin.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) and
  Q4-1 (#965) are merged.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft), resuming after batch 6. #1127 reclassifies the
  `-fno-common` probe's 21 out-of-place structure assignments as aggregates.
- **Q6, subobject provenance.** 3c (#1008) and 3d (#1048, draft) are in
  batch 6. The subobject pointer redesign is #1037.
- **Q8, small refusals.** Qualified floating types (#1016) are merged.

Estimates: Q7 lands, and the row moves past `-fcommon`, 26–29 Dec; this
rests on Kim's ledger 189 and PR 4, which has no PR yet. Quake compiling
(linked, not run) follows Q1, Q5 and Q6: 30 Dec – 6 Jan.

## Issues of interest

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last comment on the issue: 19
  Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is `650ee909` (#1096, merged 21:19 on 21 Dec).
  The next bump (pin bump 4) follows batch 5.
- **#1071** (from lean-c-ffi-proofs): open. Asks for a lean-c-frontend pin
  at `6a46f80a` or later; main's pin `650ee909` (#1096) contains it.
- **#1072** (from lean-c-ffi-proofs): open. `EnvSpec.topLevel` cannot name
  the called function. #1122 (in review) closes it.
- **#933** (from lean-c-ffi-proofs): closed by #942 (batch 5).
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. Its exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.

Other issues, state as of 00:50:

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
- **#1109** (open): Lake does not track files that test modules read at
  elaboration time. #1125 (in review) closes it.
- **#1112, #1114, #1116** (open): follow-ups, above.
- Closed by batch 5: #922 (#1015), #933 (#942), #1034 (#1090), #1107
  (#1113).

## Open decisions for Kim

- Ledger 185: the 21 Dec guarantee digest (six blocks, C–H).
- Ledger 189: approving #1119's statement text (Q7 PR 3, common symbols).
  Ledger 186, the statement shape, was answered (a).
