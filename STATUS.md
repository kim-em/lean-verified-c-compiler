# Status of lean-verified-c-compiler

As of 2026-12-22 about 03:50 AEDT, main at `62b10366b` (#1176, batch 6,
merged 03:46). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `650ee909` (Lake package `LeanCFrontend`, #1096), lean-verified-asm
`4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`. lean-c-frontend's
main is at `194d8913`, 7 commits past `650ee909`. Pin bump 4 is #1168, to
`d4fe3bf7` (6 commits past `650ee909`).

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 26–28 Dec (unchanged; batch 6 landed on plan) |
| 5 | Driver for real builds | in progress | 27 Dec – 3 Jan (unchanged) |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 23–24 Dec, at risk (no #645 PR yet) |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan (unchanged) |
| 9 | Further language slices | in progress | 3–10 Jan (unchanged) |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan (unchanged) |
| 11 | Hardening and debug information | in progress | 3–10 Jan (unchanged) |
| 12 | Real code at scale | in progress | 14–24 Jan (unchanged) |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan (unchanged; assumes staffing by about 24 Dec) |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan (unchanged; #1157 and #1122 landed) |

What each one rests on:

- **4.** On main now: GNU statement expressions at statement position
  (#1025), c17-profile 3c and 3d (#1008, #1048), member representation C2
  (#1105), and uninitialised unions whose members all cover them (#1126).
  Next: the fn-ptr stack (#1137, #752, #782, #1141), nauty aggregates PR 2
  (#1162), unprototyped definitions (#1172) and varargs 1a-i-P (#1175).
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. Next is pin bump 4 (#1168).
- **6.** At risk: #645 is open, and no #645 PR is open on origin. Without
  one by about 12:00 on 22 Dec, the estimate moves by a day.
- **8.** No VLA PR is open on origin.
- **9.** Volatile c-2b-i (#1136) and member representation C2 (#1105) have
  landed. Open: volatile c-2a-i (#1079) and c-2a-iii iii-1 (#1146), the
  subobject pointer design (#1037), and d72-unions U1 (#1086, held for Kim).
- **10.** Waits on milestone 9's atomics (A1 merged; no A2 or A3 PR on
  origin).
- **11.** No change.
- **12.** No musl test counts as evidence until a correctness theorem covers
  attributed (weak-alias) links (`WF.noFunAttrs`). The musl profile design
  is #1047, in review.
- **13.** Not staffed.
- **14.** Contract libraries PR A (#1157, for #238) and the shared view's
  function names (#1122, closing #1072) have landed. Next: #238 PR 3a (no PR
  on origin yet) and tracker theorems libraries PR 2 (#1165).
  `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads from gh at about 03:50. "Draft" is marked;
every other PR is ready for review. Review rounds and gate states are the
coordinator's report; they are not recorded on most PRs, so they are not
verified here.

**Merge process.** PRs merge in gated batches. Batch 6 (#1176) has landed.
#872 (`5e0e3785d`, the views at the last handoffs, #699, TRUSTED) lands
next as its own mini-batch. #1030 (`4f5476952`, choice oracle C2b, TRUSTED)
waits for Kim's ledger 188 F; #1043 (`7addcf906`, draft, Quake Q5 C1a-ii)
resumes after #1030.

**Milestone 4: function pointers.**

- #1137 (`f3c98c688`): decision-72 rows and refusals for five soundness
  gaps (TRUSTED). Merging main, re-gating.
- #752 (`c734ab70e`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Round 31. Also fixes #1021.
- #782 (`44c19a781`, draft): fn-ptr F3b-i, stacked on #752.
- #1141 (`fe78db505`, draft): fn-ptr F3b-ii, on #782's branch. Stop round
  passed; gate next.
- #1149 (`e48bb4706`): refuses the `nullToPointer` conversion of a null
  pointer that is not a null pointer constant (`(void *)(void *)0`; #1121
  hotfix, TRUSTED). Round 3.

**Milestone 4: other unblockers.**

- #1162 (`29f560a1e`): structure assignment of padded structures (nauty
  aggregates PR 2, TRUSTED). Green; merging main.
- #1172 (`f6bfd052f`): definitions without a prototype at any linkage
  (functions unblocker, TRUSTED). Re-gating.
- Varargs: 1a-i is split into 1a-i-P, #1175 (`7e898eacf`, C progress
  through a variadic entry; its trusted `VaCallOut` types-only change is
  approved), and 1a-i-L (the Lower simulation; no PR on origin). Follow-up
  issue #1170.

**Milestone 5.**

- #1168 (`4fe5691c2`): pin bump 4, `LeanCFrontend` to `d4fe3bf7`
  (TRUSTED). Stop gate after merging main.

**Milestone 9: volatile.**

- #1079 (`f47735b19`): volatile c-2a-i. Round 4.
- #1146 (`9000f946d`): volatile c-2a-iii iii-1, accesses through volatile
  lvalues lower to vload/vstore; stacked on #1079. Merging main.
- c-2a-iii iii-0: in progress; no PR on origin.

**Milestone 9: subobjects and unions.**

- #1037 (`07bbbcb5f`): design, pointers that carry the subobject they
  designate (decision 52:b). Follow-ups #1066, #1067, #1093, #1094, #1095.
- #1086 (`707649c9b`): d72-unions U1, held for Kim.

**Milestone 12.**

- #1047 (`26617cb3c`): D3, the musl profile (design). Round 42.
- Quake Q7 commons: see *Quake* below.

**Milestone 14.**

- #1165 (`768b1910a`): tracker theorems libraries PR 2 (#698). Round 3.
- #238 contract libraries: PR 3a next; no PR on origin.
- The digits tracker theorem: in progress; no PR on origin.

**Benchmarks and infrastructure.**

- #1147 (`13fb92d6c`): benchmarks, the library workloads, and lean-cc in
  the nightly pinned run. Round 6. Follow-up issue #1163.
- The linkWithFast benchmark: in progress; no PR on origin.
- #1005 (`748d893cb`, draft): `regate_plan.py` and the area-inputs
  manifest (merge-gate S2). Round 25. gate.sh fix8 is live; fix9 is
  pending.
- #1125 (`eda6a16b8`): Lake tracks the fixture files test modules read
  while they elaborate (closes #1109). Re-gate pending.

**Not staffed.** Milestone 13 (AArch64); #1167 (commons Handoff lemmas);
#818 (a foreign startup pointer with a block of its own); #1097 (the
less-defined gap for unsequenced accesses through union pointers the
environment hands over).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 00:50 snapshot**, in merge order:

- #1131 (`d624f6a9d`, 01:04): `Libc.hostedTopAt` (TRACKER-THEOREMS PR 1a,
  first part, TRUSTED).
- #1127 (`082408491`, 01:04): tracker classification, an out-of-place
  structure assignment is aggregates.
- #1143 (`4f01568cc`, 01:10): the previous STATUS.md snapshot.
- #1150 (`5f3a52601`, 01:23): Cfg SemTests, the test rules agree with the
  shared rules (#937).
- #1126 (`530a58235`, 01:44): uninitialised unions whose members all cover
  them (nauty aggregates PR 1, TRUSTED).
- #1144 (`6f372297f`, 01:47): tracker theorems PR 7, pointer half (#238).
- #1120 (`5147edce6`, 02:08): tracker theorems, endian and bytes (#698).
- #1136 (`da89c15be`, 02:17): volatile c-2b-i, `vols_in` and
  `vols_correspond` for any volatile objects (#998).
- #1157 (`874fe575c`, 02:45): contract libraries, `Libc.Library` and the
  glibc header unit (#238 PR A, TRUSTED).
- #1176 (`62b10366b`, 03:46): batch 6, one squash commit of #1008
  (c17-profile 3c), #1122 (closes #1072), #1025 (GNU statement
  expressions), #1048 (c17-profile 3d), #1101 (tracker theorems isqrt and
  crc32), #885 (array decay with no run-time length) and #1105 (member
  representation C2). The seven PRs are closed, not merged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-21T15:16:04Z · revision
5caaf24db" (results of 02:16 on 22 Dec, at batch 5's last commit). It
predates #1126, #1157 and batch 6.

On that page, 55 of 118 programs compile and 63 are refused. Unblockers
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

- **quake**: common (68 diagnostics, `driver.option`, `-fcommon`).
- **nauty-geng**: fn-ptr, volatile (160 diagnostics).
- **nauty-dreadnaut** and **nauty-dreadnaut-dense**: fn-ptr, aggregates,
  volatile (320 diagnostics each).

The page shows each unit's first refusing stage only, so lifting a kind can
expose others.

## nauty

The tracker's three nauty rows are refused. Aggregates PR 1 (#1126) has
landed and PR 2 (#1162) is green. The coordinator's latest probe (not
re-run for this snapshot) leaves these refusals across the three rows: 247
`slice.type` for function-pointer types and 59 `slice.expr` for indirect
calls (fn-ptr), and 12 `slice.type` and 4 `bounds.volatile` (volatile).

The order of blockers: the fn-ptr stack (#1137, #752, #782, #1141); the
volatile c-2 lane (#1079, #1146, iii-0); and, for dreadnaut only, #1162.
Each unit shows only its first refusing stage, so lifting these can expose
more.

Estimates: geng compiles 25–27 Dec, after the fn-ptr stack and the volatile
c-2 lane. dreadnaut (sparse and dense together) compiles 26–29 Dec. The
long poles are the fn-ptr stack (two drafts) and the volatile c-2 lane.

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). The design (#1063) and PR 1
  (#1104) are on main. Next: PR 2, image check (#1068, PR #1115,
  `1b073f6f4`, draft, round 7 next); PR 3, statement (#1076, PR #1119,
  `5a0d0a3a2`, draft, review round 4, its statement text awaiting Kim's
  ledger 189); PR 4, emission (#1077, no PR); the driver (#1055,
  `92f89194a`, draft); the commons Handoff lemmas (#1167, unstaffed).
  #1142 (`4e5d7f71d`, COMMONS.md follow-up, DOC) is held to merge right
  after #1115.
- **Q1, enums.** E1a: no PR on origin.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) and
  Q4-1 (#965) are merged. Varargs definitions: #1175, above.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft), resuming after #1030.
- **Q6, subobject provenance.** 3c (#1008) and 3d (#1048) are on main
  (batch 6). The subobject pointer redesign is #1037.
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
  Main's lean-c-frontend pin is `650ee909` (#1096). Pin bump 4 is #1168,
  to `d4fe3bf7`.
- **#1071** (from lean-c-ffi-proofs): open. Asks for a lean-c-frontend pin
  at `6a46f80a` or later; main's pin `650ee909` contains it, and #1168
  says it subsumes the issue.
- **#1072** (from lean-c-ffi-proofs): closed by #1122 (batch 6).
- **#933** (from lean-c-ffi-proofs): closed by #942.
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. Its exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.
- **#238** (contract libraries): open. PR A (#1157) is merged; PR 3a is
  next. Follow-ups in #1158.

Other open issues:

- **#375**: legacy per-placement UB rules, existential for exhaustion.
  Blocks the tracker's arena theorem.
- **#980**: the three GNU folds; the driver refusal #982 is merged.
- **#986**: pre-existing difftest and bench test gaps.
- **#987**: an environment object declared only with an enumerated type has
  an unconstrained block size (c17-168).
- **#989**: `Slice.prune` drops a system-header definition named only by a
  retained typed initialiser.
- **#990**: debug-section read-back refuses compressed debug sections.
- **#992**: weak resolution reads the frontend's merged weak, which GCC's
  binding can contradict.
- **#997**: frontend GNU folds that differ from GCC beyond #980.
- **#1021**: an `__asm__` label on a GNU builtin's declaration redirects
  its direct call (wrong code on main). Fixed by #752.
- **#1044**: gnu-ext PR 1 follow-ups.
- **#1060**: `slice.call-order`, a nested assignment counts its own access
  key twice at the 64-access cap (#1042).
- **#1061**: hypothetical element of an empty flexible array member.
- **#1062**: `litZeroAgg` omits bit-field coordinates.
- **#1064**: an SSA value lemma for mixed links whose skipped units are not
  in SSA form.
- **#1065**: `tracker_test` should check each MANIFEST record's used-by
  against `programs.toml`.
- **#1066, #1067, #1093, #1094, #1095**: split from #1037, above.
- **#1097** (not staffed): the union-pointer less-defined gap, above.
- **#1109**: Lake does not track files that test modules read at
  elaboration time. #1125 closes it.
- **#1112, #1114, #1116**: the frontend-header pruning test on a real
  pinned run's record; system-header leniency keyed by presumed name;
  flexible-member structures and zero-length arrays at the link boundary.
- **#1121**: the frontend treats `(void *)(void *)0` as a null pointer
  constant. #1149 refuses it; #1168's pin fixes it upstream.
- **#1145**: an `Aliasing.effective` profile (6.5p7), reviving #1070's S3.
- **#1158–#1161, #1163, #1164, #1166, #1169, #1171, #1173, #1174**:
  follow-ups filed from today's reviews.
- **#1167** (not staffed): commons Handoff lemmas, above.
- **#1170**: the value-fits-type invariant, a varargs follow-up.
- **#999** (DOC findings): open.

## Open decisions for Kim

Per the coordinator:

- Ledger 188: the guarantee digest, blocks D–H. #1030 waits on 188 F.
- Ledger 189: approving #1119's statement text (Q7 PR 3, common symbols).
