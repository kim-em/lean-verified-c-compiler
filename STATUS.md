# Status of lean-verified-c-compiler

As of 2026-12-22 about 07:50 AEDT, main at `748882979` (#1209, batch 8,
merged 07:47). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168, batch 7), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `c992de6c`. lean-c-frontend's main is at `b93fd1e9`, 4
commits past `d4fe3bf7`.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 26–28 Dec (unchanged; batches 7 and 8 landed on plan) |
| 5 | Driver for real builds | in progress | 27 Dec – 3 Jan (unchanged; pin bump 4 landed) |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 23–24 Dec, at risk (no #645 PR yet) |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan (unchanged) |
| 9 | Further language slices | in progress | 3–10 Jan (unchanged) |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan (unchanged) |
| 11 | Hardening and debug information | in progress | 3–10 Jan (unchanged) |
| 12 | Real code at scale | in progress | 14–24 Jan (unchanged; the musl design #1047 landed) |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan (unchanged; assumes staffing by about 24 Dec) |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan (unchanged) |

What each one rests on:

- **4.** On main since the last snapshot: fn-ptr F3a, function pointers in
  the intake (#752, batch 8; rpn compiles); decision-72 rows and refusals
  for five soundness gaps (#1137); structure assignment of padded
  structures (#1162, nauty aggregates PR 2); definitions without a
  prototype at any linkage (#1172); and varargs 1a-i, both halves (#1175
  and #1183, batch 8). Next: fn-ptr F3b (#782, #1141), the #1121 tests
  (#1149) and varargs 1a-ii (local; no PR on origin).
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. Pin bump 4 (#1168) has landed; #1204 starts retiring the GNU fold
  guards it made stale (#1135).
- **6.** At risk: #645 is open, and no #645 PR is open on origin. Without
  one by about 12:00 on 22 Dec, the estimate moves by a day.
- **8.** No VLA PR is open on origin.
- **9.** Volatile c-2a-i (#1079) and c-2a-iii iii-1 (#1146) have landed.
  Open: iii-0 (#1190), the c-2a-ii chain (local; no PR on origin), the
  subobject pointer design (#1037), and d72-unions U1 (#1086, held for
  Kim).
- **10.** Waits on milestone 9's atomics (A1 merged; no A2 or A3 PR on
  origin).
- **11.** No change.
- **12.** No musl test counts as evidence until a correctness theorem covers
  attributed (weak-alias) links (`WF.noFunAttrs`). The musl profile design
  (#1047) has landed; its scope and trust choices are Kim's ledger 190.
- **13.** Not staffed.
- **14.** The views at the last handoffs (#872, #699) and the digits
  tracker theorem (#1185) have landed. Next: tracker theorems libraries PR
  2 (#1165) and PR 2b (#1196, draft). #238 PR 3a has no PR on origin.
  `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads from gh at about 07:50. "Draft" is marked;
every other PR is ready for review. Review rounds and gate states are the
coordinator's report; they are not recorded on most PRs, so they are not
verified here.

**Merge process.** PRs merge in gated batches. Batch 8 (#1209) has landed.
#1149 lands next. #1030 (`4f5476952`, choice oracle C2b, TRUSTED) waits for
Kim's ledger 188 F; #1043 (`7addcf906`, draft, Quake Q5 C1a-ii) resumes
after #1030.

**Milestone 4: function pointers.**

- #782 (`44c19a781`, draft): fn-ptr F3b-i (TRUSTED). Merging batch 8.
- #1141 (`8498d2873`, draft): fn-ptr F3b-ii, pointers to structures and
  unions in function-pointer types (TRUSTED). Merging batch 8.
- #1149 (`fa6397ede`): regression tests for #1121's null-pointer-constant
  conditional. Since pin bump 4 fixes the frontend, the PR is tests only.
  Lands next.

**Milestone 4: other unblockers.**

- Varargs 1a-ii: local, no PR on origin. The bridge's variadic entry is
  proved; Mx and Select are next. Follow-up issue #1170.

**Milestone 5.**

- #1204 (`42ea75562`): retires `driver.stmt-expr-decl` (#1135 PR 1,
  TRUSTED). Stop round done; merging main. #1135 PR 2 (the other four
  families) follows.

**Milestone 9: volatile.**

- #1190 (`f4eec2466`): volatile c-2a-iii iii-0, the `vol` flag of `Typed`
  (TRUSTED). Stop round done; merging main.
- The c-2a-ii chain: local, no PR on origin. A new typing invariant,
  `PathTyped`, is in progress.

**Milestone 9: subobjects and unions.**

- #1037 (`07bbbcb5f`): design, pointers that carry the subobject they
  designate (decision 52:b). Follow-ups #1066, #1067, #1093, #1094, #1095.
- #1086 (`707649c9b`): d72-unions U1, held for Kim.
- #1201 (`ce506d50f`, draft): the handovers resolve shared fragments of
  live pointees too (#1132, TRUSTED). Held on Kim's ledger 188 F.

**Milestone 12.**

- Quake Q7 commons: see *Quake* below.

**Milestone 14.**

- #1165 (`2bf1438e4`): tracker theorems libraries PR 2 (#698). Round 6.
- #1196 (`6be74db26`, draft): tracker theorems PR 2b, generated rows;
  stacked on #1165.
- #1187 and #1186: follow-ups from the tracker theorems (the unused
  `Reads` premise; `statement-deps.sh`'s probe file). PRs #1211 and #1210
  opened just after the snapshot, off `748882979`; gates and Codex round 1
  running.
- #238 contract libraries: PR 3a has no PR on origin.

**Benchmarks and infrastructure.**

- #1147 (`3fa9d80ca`): benchmarks, the library workloads, and lean-cc in
  the nightly pinned run. Round 12. Follow-up issue #1163.
- #1005 (`5639fd21f`, draft): `regate_plan.py` and the area-inputs
  manifest (merge-gate S2). Round 31.
- #1199 (`c9ebc1845`): the frontend's `<math.h>` pruned on a real pinned
  run's record (closes #1112). Stop round done; merging main.
- #1171 (issue): driver refusals get no mutants. No PR on origin.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the less-defined gap for unsequenced
accesses through union pointers the environment hands over).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 03:50 snapshot (#1178)**, in merge order:

- #1172 (`a9ae73b04`, 04:10): definitions without a prototype at any
  linkage (functions unblocker, TRUSTED). Scope (b) is #1153.
- #1047 (`e2e8b9507`, 04:26): milestone 12 D3, the musl profile (design).
- #1197 (`e6f1669f1`, 05:58): batch 7, one squash commit of #1137
  (decision-72 rows and refusals), #1146 (volatile c-2a-iii iii-1), #1162
  (padded structure assignment), #1168 (pin bump 4), #1125 (Lake tracks
  test fixture files, closes #1109), #1185 (the digits tracker theorem) and
  #872 (the views at the last handoffs, #699).
- #1198 (`203c3c04a`, 06:40): the frozen intake runs `prunedHiddenRef` and
  `prunedEmittedRef` (closes #1133; #1134's docs, TRUSTED).
- #1205 (`623a3fad5`, 07:34): `headers.py --check`, a missing library
  source is a FAIL line (closes #1203).
- #1209 (`748882979`, 07:47): batch 8, one squash commit of #1189
  (`--check-image` runs the C units' link check, #1177), #1115 (Q7 PR 2,
  the image check's evidence for common symbols), #1183 (varargs 1a-i-L,
  including #1175's 1a-i-P), #1079 (volatile c-2a-i) and #752 (fn-ptr F3a).

The twelve batch members are closed, not merged.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-21T17:37:04Z · revision
874fe575c" (results of 04:37 on 22 Dec, at #1157's commit). It predates
batches 6, 7 and 8, #1172 and #1198.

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
  volatile (316 diagnostics each).

The page shows each unit's first refusing stage only, so lifting a kind can
expose others.

## nauty

The tracker's three nauty rows are refused. Since the page's revision,
aggregates PR 2 (#1162), fn-ptr F3a (#752) and volatile c-2a-i and iii-1
(#1079, #1146) have landed; the page does not show them yet.

The order of blockers: fn-ptr F3b (#782, #1141); the rest of the volatile
c-2 lane (#1190, then the local c-2a-ii chain). Each unit shows only its
first refusing stage, so lifting these can expose more.

Estimates (unchanged): geng compiles 25–27 Dec, after fn-ptr F3b and the
volatile c-2 lane. dreadnaut (sparse and dense together) compiles 26–29
Dec. The long poles are fn-ptr F3b (two drafts) and the c-2a-ii chain (no
PR on origin).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). The design (#1063), PR 1 (#1104)
  and PR 2, the image check (#1115, batch 8; #1068 is still open), are on
  main. Next: PR 3, statement (#1076, PR #1119, `946a2b8ef`, draft, its
  statement text awaiting Kim's ledger 189); then the commons Handoff
  (#1167, PR #1184, `f5af8a74b`, stacked on #1119), the `PieTransfer` for
  `checkFileCommons` (#1179, no PR on origin) and #1142 (`4e5d7f71d`,
  COMMONS.md follow-up, DOC). PR 4, emission (#1077), has no PR; the driver
  is #1055 (`92f89194a`, draft).
- **Q1, enums.** E1a: no PR on origin.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) and
  Q4-1 (#965) are merged. Varargs definitions: 1a-i is on main (#1175,
  #1183); 1a-ii is local.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft), resuming after #1030.
- **Q6, subobject provenance.** 3c (#1008) and 3d (#1048) are on main. The
  subobject pointer redesign is #1037.
- **Q8, small refusals.** Qualified floating types (#1016) are merged.

Estimates (unchanged): Q7 lands, and the row moves past `-fcommon`, 26–29
Dec; this rests on Kim's ledger 189 and PR 4, which has no PR yet. Quake
compiling (linked, not run) follows Q1, Q5 and Q6: 30 Dec – 6 Jan.

## Issues of interest

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last comment on the issue: 19
  Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is `d4fe3bf7` (pin bump 4, #1168, batch 7).
- **#1181** (from lean-c-ffi-proofs, filed 03:57 on 22 Dec): open. Asks
  for `CImplementsFrom.topLevel_entry`, moving a binding proved for one
  admitted symbol to a longer admitted list. No PR on origin.
- **#1071** (from lean-c-ffi-proofs): closed.
- **#1072** (from lean-c-ffi-proofs): closed by #1122 (batch 6).
- **#933** (from lean-c-ffi-proofs): closed by #942.
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. Its exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.
- **#238** (contract libraries): open. PR A (#1157) is merged; PR 3a has
  no PR on origin. Follow-ups in #1158.

Other open issues:

- **#375**: legacy per-placement UB rules, existential for exhaustion.
  Blocks the tracker's arena theorem.
- **#980**: the three GNU folds; the driver refusal #982 is merged. #1135
  retires the stale guards (#1204 is its PR 1).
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
  its direct call. #752, which fixes it, landed in batch 8; the issue is
  still open.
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
- **#1112**: the frontend-header pruning test on a real pinned run's
  record. #1199 closes it.
- **#1114, #1116**: system-header leniency keyed by presumed name;
  flexible-member structures and zero-length arrays at the link boundary.
- **#1121**: the frontend treats `(void *)(void *)0` as a null pointer
  constant. Pin bump 4 (#1168) fixes it upstream; #1149 adds the tests.
- **#1132**: a byte of a live pointer copied into shared memory. #1201
  (draft, held on ledger 188 F).
- **#1134**: frozen units' producers are not bound to the frontend pin.
  #1198 fixed its docs; the issue is still open.
- **#1145**: an `Aliasing.effective` profile (6.5p7), reviving #1070's S3.
- **#1153**: calls through `T f();` declarations without a definition in
  the unit (functions unblocker, scope b).
- **#1170**: the value-fits-type invariant, a varargs follow-up.
- **#1177**: `--check-image` with `--unit` skips the C link check for its
  `--c-unit` units. #1189 (batch 8) addresses it; the issue is still open.
- **#1179**: `PieTransfer` for `checkFileCommons`, above.
- **#1158–#1161, #1163, #1164, #1166, #1169, #1171, #1173, #1174, #1180,
  #1182, #1186–#1188, #1191–#1195, #1200, #1202, #1206–#1208**: follow-ups
  filed from reviews.
- **#999** (DOC findings): open.

## Open decisions for Kim

From `.decisions/`:

- Ledger 188: the revised guarantee digest, blocks D–H. #1030 and #1201
  wait on 188 F.
- Ledger 189: approving #1119's commons statement text (Q7 PR 3).
- Ledger 190: four scope and trust choices for building musl and libc-test
  with lean-cc (milestone 12, `docs/design/MUSL.md`).
- Ledger 191: acknowledging or overturning six scope and behaviour rulings
  made on 22 Dec.
