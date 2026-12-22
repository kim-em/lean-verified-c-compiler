# Status of lean-verified-c-compiler

As of 2026-12-22 about 10:50 AEDT, main at `92236f54e` (#1232, the last of
batch 9, merged 10:23). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168, batch 7), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `c992de6c`. lean-c-frontend's main is at `b506aece`, 6
commits past `d4fe3bf7`.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 26–28 Dec (unchanged; fn-ptr F3b landed on plan) |
| 5 | Driver for real builds | in progress | 27 Dec – 3 Jan (unchanged) |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 23–24 Dec, at risk (no #645 PR yet) |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan (unchanged) |
| 9 | Further language slices | in progress | 3–10 Jan (unchanged; the volatile lane is longer, see below) |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan (unchanged) |
| 11 | Hardening and debug information | in progress | 3–10 Jan (unchanged) |
| 12 | Real code at scale | in progress | 14–24 Jan for the static musl profile (unchanged); the shared `libc.so` (#1223) is not in this range until Kim's ledger 195 |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan (unchanged; assumes staffing by about 24 Dec) |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan (unchanged) |

What each one rests on:

- **4.** On main since the last snapshot: fn-ptr F3b, both halves (#782,
  F3b-i, and #1232, F3b-ii), and the #1121 regression tests (#1149). Next:
  varargs 1a-ii (#1241; 1b is #1242), native enums E1a (no PR on origin
  yet; the design, `docs/design/ENUMS.md`, is #1219), and `extern T a[]`
  PR 1 (#1238, for #1207).
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. The driver's source refusals now get mutants (#1214, closes
  #1171). #1204 retires the first stale GNU fold guard (#1135).
- **6.** At risk: #645 is open, and no #645 PR is open on origin. Without
  one by about 12:00 on 22 Dec, the estimate moves by a day.
- **8.** No VLA PR is open on origin.
- **9.** Volatile c-2a-iii-0, the `vol` flag of `Typed` (#1190), and
  C-SEMANTICS rows c17-1037-1 and c17-1062-1 (#1218) have landed. The
  volatile lane gained a PR: iii-2a, which threads `vol` through the
  untrusted lowering typing, was split out of c-2c and is estimated at
  about 6 days. c-2a-ii, iii-2a and iii-2 are local (no PR on origin);
  c-2c, the flip of `vol := true`, waits for all three. Also open: the
  subobject pointer design (#1037) and union admission A1 (#1228, the
  checked replacement for d72-unions U1, #1086). The milestone's range
  holds; nauty's moves (see *nauty*).
- **10.** Waits on milestone 9's atomics (A1 merged; no A2 or A3 PR on
  origin).
- **11.** No change.
- **12.** No musl test counts as evidence until a correctness theorem covers
  attributed (weak-alias) links (`WF.noFunAttrs`). The shared `libc.so`
  design (`docs/design/MUSL-SHARED.md`, #1223 and #1226) has landed. Its
  build comes after the static profile's last PR (MUSL-7), and who builds
  musl's loader, and what the statement says about it, is Kim's ledger
  195; until then the range covers the static profile only. Ledger 190's
  last open question (Q6, aliases of `static` symbols) also bears on it.
- **13.** Not staffed.
- **14.** The unused `Reads` premise is gone (#1211, closes #1187) and
  `statement-deps.sh`'s probe runs outside the checkout (#1230, closes
  #1186; replaces #1210). Next: tracker theorems libraries PR 2 (#1165) and
  PR 2b (#1196, draft), then tracker stdio PR 3 and 4 (no PR on origin;
  stacked on #1165). #238 PR 3a has no PR on origin.
  `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads from gh at about 10:50. "Draft" is marked;
every other PR is ready for review. Review rounds and gate states are the
coordinator's report; they are not recorded on most PRs, so they are not
verified here.

**Merge process.** Batch 9 landed as twelve separate merges, 08:01–10:23
(below). #1141's squash landed on its stacked base by mistake; #1232
brought the same commit to main. #1030, #1201 and the #1132 (ii)/(iii) PR
are to land as one batch, in that order (see *Milestone 9: subobjects and
unions*). #1043 (`7addcf906`, draft, Quake Q5 C1a-ii) resumes after #1030.

**Milestone 4: unblockers.**

- #1241 (`d9b322f7d`): varargs 1a-ii, variadic definitions admitted and
  their entry simulated through Emit (TRUSTED intake delta). Opened 10:43.
  `va_start`, `va_arg`, `va_copy`, `va_end` and `va_list` parameters stay
  refused; they are 1b (#1242, issue). Follow-up issue #1170.
- Native enums E1a (mechanical threading of the enum table): no PR on
  origin. ENUMS.md plans it to land right after F3b, which is now on main.
- #1238 (`7ee629478`): `extern T a[]` takes its extent from another C
  unit's definition (#1207 PR 1, TRUSTED). Opened 10:39. PR 2 (a foreign
  definition) needs a statement-text change, Kim's ledger 193; PR 3 is
  volatile arrays. Follow-ups #1220, #1221, #1233, #1234.

**Milestone 5.**

- #1204 (`5d5bb9cc8`): retires `driver.stmt-expr-decl` (#1135 PR 1,
  TRUSTED). Merged main at 10:28. #1135 PR 2 (the other four families)
  follows.

**Milestone 9: volatile.**

- c-2a-ii, iii-2a and iii-2: local, no PR on origin. iii-2 started at 09:30
  from `088b5e548`; it adds the entry and initialisation events routed to
  it from #781. #1225 tracks the volatile accesses that stay refused
  (bit-fields, `va_list`, compound-literal stores).

**Milestone 9: subobjects and unions.**

- #1037 (`c520629b3`): design, pointers that carry the subobject they
  designate (decision 52:b). Phase 2, round 40. Its rounds found two cases
  main already defines that no C-SEMANTICS row names: Kim's ledgers 194
  and 197. Follow-ups #1066, #1067, #1093, #1094, #1095, #1227.
- #1228 (`eb31b265d`): union admission A1, the `slice.union-unseq` pair
  classifier and its coverage proof; admission is unchanged (ledger 188 H
  a, TRUSTED). At its stop round (round 3). A2, A3 and B follow; #1086
  (`707649c9b`, U1) stays open until B. Follow-ups #1235, #1239, #1240.
- #1030 (`4f5476952`): choice oracle C2b, the handovers resolve shared
  dead fragments (TRUSTED). No longer held: Kim answered ledger 188 F.
- #1201 (`ce506d50f`, draft): the handovers resolve shared fragments of
  live pointees too (#1132, TRUSTED), stacked on #1030's branch.
- #1132 (ii)/(iii): plan approved, a third PR stacked on #1201; no PR on
  origin. The asm entry and environment placement fallbacks are out of
  its scope (#1236, #1237).

**Milestone 12.**

- Quake Q7 commons: see *Quake* below.

**Milestone 14.**

- #1165 (`34b142711`): tracker theorems libraries PR 2 (#698). Round 7
  done; round 8 next.
- #1196 (`6be74db26`, draft): tracker theorems PR 2b, generated rows;
  stacked on #1165.
- Tracker stdio PR 3 and 4, and the hello pilot: no PR on origin; stacked
  on #1165.
- #238 contract libraries: PR 3a has no PR on origin.

**Benchmarks and infrastructure.**

- #1147 (`ff272501c`): benchmarks, the library workloads, and lean-cc in
  the nightly pinned run. Round 18. Follow-up issue #1163.
- #1005 (`019dc4ca5`, draft): `regate_plan.py` and the area-inputs
  manifest (merge-gate S2). Round 34 was its stop round. Deferred P3s are
  #1229.
- Hosted CI on main has not passed since the tracker run on `e2e8b9507`
  (started 04:32): the difftest init-guard pattern fails on c-testsuite
  `00174.c` under gcc too. That keeps the tracker page stale (see
  *Tracker*). A fix is being
  written, as a small PR before tracker stdio PR 3; no PR on origin yet.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own); #1097 (the less-defined gap for unsequenced
accesses through union pointers the environment hands over).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 07:50 snapshot (#1212)**, in merge order:

- #1199 (`96c021fc7`, 08:01): the frontend's `<math.h>` pruned on a real
  pinned run's record (closes #1112).
- #1149 (`038b469b1`, 08:15): regression tests for the null-pointer-constant
  conditional (closes #1121).
- #1211 (`41d45639e`, 08:31): the unused `Reads` premise of
  `reach_putchar` and `reach_ready1_internal` dropped (closes #1187).
- #1214 (`1e20bec02`, 08:57): the driver is trusted for mutation checks;
  15 mutations of its source refusals (closes #1171).
- #1218 (`84704246f`, 09:21): C-SEMANTICS rows c17-1037-1 and c17-1062-1
  (ledger 188 G a; TRUSTED, docs).
- #1190 (`088b5e548`, 09:27): volatile c-2a-iii-0, the `vol` flag of
  `Typed`, with the refusals of `_Bool` reads of a `volatile _Bool`
  (TRUSTED).
- #1223 (`27255753b`, 09:35): milestone 12, a shared musl `libc.so`
  (design; ledger 190 Q5 c).
- #1226 (`fe20145cc`, 09:41): MUSL-SHARED cites Theorem 2 (refinement), not
  Theorem 1, in 4.2 and 4.3.
- #782 (`85359aa6b`, 09:54): fn-ptr F3b-i, function-pointer parameters,
  results, members, variadic arguments, conversions and `&f` (TRUSTED).
- #1219 (`3b5d332c0`, 10:12): design, native enumerated types
  (`docs/design/ENUMS.md`; ledger 188 D a).
- #1230 (`ac872f12e`, 10:18): `statement-deps.sh`'s self-test probe in the
  run's own directory (closes #1186; replaces #1210, which is closed).
- #1232 (`92236f54e`, 10:23): fn-ptr F3b-ii, pointers to structures and
  unions in function-pointer types, with `slice.fnptr-twin` (TRUSTED;
  replaces #1141).

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-21T17:37:04Z · revision
874fe575c" (results of 04:37 on 22 Dec, at #1157's commit), as at the last
snapshot. Every tracker run on main since 04:32 was skipped, because
hosted CI fails (see *Benchmarks and infrastructure*). The page predates
batches 6 to 9, #1172 and #1198.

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
aggregates PR 2 (#1162), fn-ptr F3a and F3b (#752, #782, #1232) and
volatile c-2a-i, iii-1 and iii-0 (#1079, #1146, #1190) have landed; the
page does not show them yet.

What is left of the known blockers is the volatile c-2 lane: c-2a-ii,
iii-2a and iii-2 (all local), then c-2c, the flip of `vol := true`. Each
unit shows only its first refusing stage, so lifting these can expose
more.

Estimates (changed): geng compiles 29 Dec – 1 Jan, after the volatile c-2
lane; dreadnaut (sparse and dense together) compiles 30 Dec – 2 Jan. They
were 25–27 Dec and 26–29 Dec. fn-ptr F3b landed on plan; the move is
iii-2a, split out of c-2c at 10:02 and estimated at about 6 days, which
c-2c now waits for. The long pole is that lane (no PR on origin).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). The design (#1063), PR 1 (#1104)
  and PR 2, the image check (#1115; #1068 is still open), are on main.
  Next: PR 3, statement (#1076, PR #1119, `a87d24bdb`, draft). Kim
  approved its statement text (ledger 189 a), and round 5 was its stop
  round. Then the commons Handoff (#1167, PR #1184, `8ad407749`, stacked
  on #1119), its half at a load bias (#1179, PR #1231, `ec542e2c9`,
  stacked on #1184) and #1142 (`4e5d7f71d`, COMMONS.md follow-up, DOC).
  PR 4, emission (#1077), has no PR; the driver is #1055 (`92f89194a`,
  draft).
- **Q1, enums.** The design (ENUMS.md, #1219) has landed. E1a: no PR on
  origin. Most of Quake's enum refusals are enumerated members, which is
  E4; ENUMS.md estimates E1a through E4 at nine to ten days.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) and
  Q4-1 (#965) are merged. Varargs definitions: 1a-i is on main (#1175,
  #1183); 1a-ii is #1241.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft), resuming after #1030.
- **Q6, subobject provenance.** 3c (#1008) and 3d (#1048) are on main. The
  subobject pointer redesign is #1037.
- **Q8, small refusals.** Qualified floating types (#1016) are merged.

Estimates (unchanged): Q7 lands, and the row moves past `-fcommon`, 26–29
Dec; ledger 189 is answered, so this now rests on PR 4, which has no PR
yet. Quake compiling (linked, not run) follows Q1, Q5 and Q6: 30 Dec – 6
Jan. ENUMS.md's estimate puts E4 at about 1–2 Jan, inside that range.

## Issues of interest

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Nothing that landed since the
  last snapshot changes this or its estimate (milestone 14, 3–10 Jan).
  Last comment on the issue: 19 Dec 00:42.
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
- **#781**: pre-existing findings from reviews; it also records how the
  volatile lane's deferred items are routed (to iii-2, iii-2a and c-2c).
- **#980**: the three GNU folds; the driver refusal #982 is merged. #1135
  retires the stale guards (#1204 is its PR 1).
- **#986**: pre-existing difftest and bench test gaps.
- **#987**: an environment object declared only with an enumerated type has
  an unconstrained block size (c17-168). GitHub closed it when #1219
  merged, because #1219's description says it fixes it. #1219 is the
  design only; the fix is E1b, not yet on main.
- **#989**: `Slice.prune` drops a system-header definition named only by a
  retained typed initialiser.
- **#990**: debug-section read-back refuses compressed debug sections.
- **#992**: weak resolution reads the frontend's merged weak, which GCC's
  binding can contradict.
- **#997**: frontend GNU folds that differ from GCC beyond #980.
- **#1044**: gnu-ext PR 1 follow-ups.
- **#1060**: `slice.call-order`, a nested assignment counts its own access
  key twice at the 64-access cap (#1042).
- **#1061**: hypothetical element of an empty flexible array member.
- **#1062**: `litZeroAgg` omits bit-field coordinates.
- **#1064**: an SSA value lemma for mixed links whose skipped units are not
  in SSA form.
- **#1065**: `tracker_test` should check each MANIFEST record's used-by
  against `programs.toml`.
- **#1066, #1067, #1093, #1094, #1095, #1227**: split from #1037, above.
- **#1097** (not staffed): the union-pointer less-defined gap, above.
- **#1114, #1116**: system-header leniency keyed by presumed name;
  flexible-member structures and zero-length arrays at the link boundary.
- **#1132**: a byte of a live pointer copied into shared memory. #1201
  (draft), then the (ii)/(iii) PR; #1236 and #1237 hold the parts out of
  its scope.
- **#1145**: an `Aliasing.effective` profile (6.5p7), reviving #1070's S3.
- **#1153**: calls through `T f();` declarations without a definition in
  the unit (functions unblocker, scope b).
- **#1170**: the value-fits-type invariant, a varargs follow-up.
- **#1179**: `PieTransfer` for `checkFileCommons`; #1231 closes it.
- **#1207**: `extern T a[]` across units (the MMIO idiom); PR 1 is #1238.
- **#1242**: varargs 1b, `va_start`, `va_arg`, `va_copy`, `va_end` and
  `va_list` parameters.
- **#1158–#1161, #1163, #1164, #1166, #1169, #1173, #1174, #1180, #1182,
  #1188, #1191–#1195, #1200, #1202, #1206, #1208, #1213, #1215–#1217,
  #1220–#1222, #1224, #1225, #1229, #1233–#1235, #1239, #1240**: follow-ups
  filed from reviews.
- **#999** (DOC findings): open.

Closed since the last snapshot: #1112 (#1199), #1121 (#1149), #1171
(#1214), #1186 (#1230), #1187 (#1211), and #1021, #1134 and #1177, whose
fixes were already on main.

## Open decisions for Kim

From `.decisions/`:

- Ledger 190: Q6, how lean-cc models GNU aliases of `static` functions
  and objects (musl; Q4, Q5 and Q7 are answered).
- Ledger 193: one "effective extent" for every foreign-defined object's
  startup block, a new `ImageMem` conjunct in Correctness.lean (#1207 PR
  2).
- Ledger 194: naming main's definition of forming a pointer before a
  member array's start, or past a scalar member: widen c17-14 or a new row.
- Ledger 195: the shared musl `libc.so`: who builds the loader, whether
  milestone 12 owes a composed theorem, allocator interposition, and four
  trusted changes.
- Ledger 196: whether lean-cc admits multi-byte enum reads that carry the
  indeterminate-read gap of row c17-147.
- Ledger 197: which row names main's definition of a member designation
  through a pointer to no object of the base type (`&(s.a + 2)->x`).
