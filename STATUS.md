# Status of lean-verified-c-compiler

As of 2026-12-22 about 13:15 AEDT, main at `0f410447e` (#1265, merged
13:10). All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `d4fe3bf7` (Lake package `LeanCFrontend`, pin bump 4,
#1168), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat
`c992de6c`. lean-c-frontend's main is at `29b6e437`.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimated completion (AEDT) |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | 26–28 Dec (unchanged) |
| 5 | Driver for real builds | in progress | 27 Dec – 3 Jan (unchanged) |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done) | 24–25 Dec, at risk (was 23–24 Dec; still no #645 PR) |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress | 27 Dec – 3 Jan (unchanged) |
| 9 | Further language slices | in progress | 3–10 Jan (unchanged) |
| 10 | Concurrency | in progress (stdio design merged, #430) | 10–17 Jan (unchanged) |
| 11 | Hardening and debug information | in progress | 3–10 Jan (unchanged) |
| 12 | Real code at scale | in progress | 14–24 Jan for the static musl profile (unchanged); the shared `libc.so` about 24 Jan – 7 Feb (new, low confidence) |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan (unchanged; assumes staffing by about 24 Dec) |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan (unchanged) |

What each one rests on:

- **4.** Varargs 1a-ii (#1241), native enums E1a (#1280) and `extern T
  a[]` PR 1 (#1238), then varargs 1b (#1242) and #1207 PR 2.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. #1204 (retiring `driver.stmt-expr-decl`, #1135 PR 1) is on main;
  #1135 PR 2 (the other four families) follows.
- **6.** #645 (PIC D4) is open and no #645 PR is open on origin, so the
  range moved by a day. It moves again if there is none by about 12:00 on
  23 Dec.
- **8.** No VLA PR is open on origin.
- **9.** The volatile lane: c-2a-ii is on main (#1271); iii-2a is #1256;
  iii-2 is local; c-2c, the flip of `vol := true`, waits for both. Union
  admission: A1 is on main (#1228); A2 is #1262 and #1269, estimated at
  about two weeks with A3 and B. Also #1037 (subobject pointers), #574
  (indeterminate multi-byte reads, about 3–4 agent-days) and the #1132
  batch. The range holds.
- **10.** Waits on milestone 9's atomics (A1 merged; no A2 or A3 PR on
  origin).
- **11.** No change.
- **12.** No musl test counts as evidence until a correctness theorem covers
  attributed (weak-alias) links (`WF.noFunAttrs`). Kim answered ledgers 190
  and 195: gcc builds musl's loader, outside the guarantee; one new theorem
  in Correctness.lean covers the program and `libc.so` together for
  programs without `dlopen`; a program's own `malloc` replaces musl's as it
  really does. Items A (#1268) and C (#1270) are in review; item B, the
  Theorem 2D draft, comes to Kim next. The shared range is a first guess:
  it follows the static profile's last PR (MUSL-7) and the Theorem 2D
  statement.
- **13.** Not staffed.
- **14.** Tracker theorems PR 2 is on main (#1165). Next: PR 2b (#1196,
  draft) and stdio PR 3 (local, in review rounds), then PR 4. #238 PR 3a
  has no PR on origin. `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads from gh at about 13:15. "Draft" is marked;
every other PR is ready for review. Review rounds and gate states are the
coordinator's report.

**Milestone 4: unblockers.**

- #1241 (`63d76bcc2`): varargs 1a-ii, variadic definitions admitted and
  their entry simulated through Emit (TRUSTED intake delta). Stop round
  done; final gate. 1b is #1242 (issue).
- #1280 (`147435aaa`): native enums E1a, the per-unit enum table threaded
  through the semantics and proofs, behaviour unchanged (TRUSTED). Review
  rounds starting.
- #1238 (`541b29c11`): `extern T a[]` takes its extent from another C
  unit's definition (#1207 PR 1, TRUSTED). Gate passed; re-gate after
  merging main (#1271). Then #1207 PR 2, a foreign definition's effective
  extent: its Correctness.lean conjunct is approved by Kim (ledgers 193 and
  202).

**Milestone 9: volatile.**

- #1256 (`e50722f2f`): volatile c-2a-iii-2a, the `vol` flag through the
  lowering typing (untrusted). Stop round done; rebasing on #1271.
- iii-2: local, no PR on origin.

**Milestone 9: subobjects, unions and indeterminate values.**

- #1037 (`d6578a08a`): design, pointers that carry the subobject they
  designate (decision 52:b). Review rounds (round 48). A ledger item on
  K1f is being drafted for Kim.
- #1262 (`372c274c9`): every access rule's touch kind from `touchKind`
  (union A2, TRUSTED). Stop round done; gate.
- #1269 (`b863b1611`): union admission A2, the b1 proof. Stop round done;
  gate.
- #574 (issue): indeterminate multi-byte reads pick, as character reads do
  (Kim, ledger 196). No PR on origin; its trusted diff is under review.
  Enums E3 waits on it.
- #1132 batch: #1030 (`22d63da4c`, C2b), #1201 (`b0ae1a742`, draft,
  stacked on #1030) and the (ii)/(iii) PR (no PR on origin) land together,
  in that order. #1043 (`7addcf906`, draft, Quake Q5 C1a-ii) resumes after
  #1030.
- #1086 (`707649c9b`, U1) stays open until union PR B.

**Milestone 12.**

- #1268 (`2a09a3ce8`): musl shared item A, binding across images and
  interposition (TRUSTED, ledger 195 SQ3 a). Stop round (round 3).
- #1270 (`57bfd125b`): musl shared item C (first part), the shared
  inventory and the pre-handoff binding check. Review rounds (round 3).
- Item B: the Theorem 2D draft, coming to Kim (ledger 195 SQ2 b, T a).
- Quake Q7 commons: see *Quake*.

**Milestone 14.**

- Tracker stdio PR 3: local, in review rounds (round 3 done); no PR on
  origin.
- #1196 (`6be74db26`, draft): tracker theorems PR 2b, generated rows. Its
  base is #1165's branch, which has merged.

**Benchmarks and infrastructure.**

- #1147 (`508a521e1`): benchmark coverage, rescoped by Kim's ledger 198 to
  a broad one-off run with re-run tooling; no workflow changes. The run
  comes first, then #1266 (size parameters for 23 sub-millisecond
  classics).
- #1005 (`bf1b3fd0b`, draft): `regate_plan.py` and the area-inputs
  manifest (merge-gate S2). Re-gate on merge with main.

**Merge process.** Hosted CI on main runs only the essentials since #1265
(ledger 200): the build, the dependency pins, the witness modules, the
audit, axioms, statement-deps and a smoke subset of tests/run.sh. The full
suite runs nightly (`nightly.yml`, `long`) and in the local gate before
each merge. Hosted CI on main has not yet run green with #1265: at 13:13,
`gh run list --workflow ci.yml --branch main` shows the run on
`0f410447e` pending, behind a run on `c7a30c39e` (#1259, started 12:24,
the old full suite) still in its test step; the runs on `14749dc88` and
`a9400d0e6` were cancelled as superseded while pending. No CI run on main
has passed since the tracker run on `e2e8b9507` (04:32).

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign
startup pointer with a block of its own); #1097 (the less-defined gap for
unsequenced accesses through union pointers the environment hands over).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-21T17:37:04Z · revision
874fe575c" (04:37 on 22 Dec), as at the last two snapshots. The newest
Pages deployment (05:36, `e2e8b9507`, success) carries those results.
Every tracker run on main since then was skipped, because no CI run on
main has completed green (see *Merge process*). The page predates batches
6 to 9 and everything merged today.

On that page, 55 of 118 programs compile and 63 are refused; 44 programs
have a single blocker. Unblockers with only-blocker programs: atomics 4
(lean-binarytrees, lean-deriv, lean-rbmap, refcount); fn-ptr 3 (inih,
qsort, rpn); gnu-ext 3 (halfsiphash, kadane, siphash); vla 3
(bg-fannkuchredux, bg-spectralnorm, pascal); aggregates 2
(embench-depthconv, inssort); common 2 (quake, tentative); and one each
for floats, abi-domain, varargs-defs, functions, jumps, volatile,
builtins, enums-abi, attributes, pragma, names, driver, provenance,
d72-unions, d72-sequencing, pic, codegen-settings, tls, asm, complex,
hardening-debug, unsupported, computed-goto, flexible-init,
math-builtins, return-void-expr and frontend.

Per-program blockers of the rows followed here:

- **quake**: common (`driver.option`, `-fcommon`).
- **nauty-geng**: fn-ptr, volatile.
- **nauty-dreadnaut** and **nauty-dreadnaut-dense**: fn-ptr, aggregates,
  volatile.

The page shows each unit's first refusing stage only, so lifting a kind can
expose others.

## nauty

The three nauty rows are refused. fn-ptr F3b and aggregates PR 2 are on
main but not yet on the page. What is left of the known blockers is the
volatile c-2 lane: iii-2a (#1256) and iii-2 (local), then c-2c. Lifting
these can expose more.

Estimates (unchanged): geng compiles 29 Dec – 1 Jan; dreadnaut (sparse and
dense together) 30 Dec – 2 Jan. The long pole is c-2c, which waits for
iii-2a and iii-2.

## Quake

The `quake` row is refused at the driver: lean-cc refuses `-fcommon`, and
WinQuake links only with it. What still blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). Next: PR 3, statement (#1119,
  `a87d24bdb`, draft; Kim approved its text, ledger 189), then the commons
  Handoff (#1184, `8ad407749`, stacked on #1119), its half at a load bias
  (#1231, `ec542e2c9`, stacked on #1184) and #1142 (`4e5d7f71d`, COMMONS.md
  follow-up, DOC). PR 4, emission (#1077), has no PR; the driver is #1055
  (`92f89194a`, draft).
- **Q1, enums.** E1a is #1280. Most of Quake's enum refusals are
  enumerated members, which is E4.
- **Q4, variadic definitions.** 1a-ii is #1241.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft), resuming after #1030.
- **Q6, subobject provenance.** The redesign is #1037.

Estimates (unchanged): the row moves past `-fcommon` 26–29 Dec, resting on
PR 4, which has no PR yet. Quake compiling (linked, not run) 30 Dec – 6
Jan, after Q1, Q5 and Q6.

## Issues of interest

- **#290** (priority; from verified_extern): open. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Nothing merged since the last
  snapshot changes this or its estimate (milestone 14, 3–10 Jan). Last
  comment on the issue: 19 Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend pin.**
  Main's lean-c-frontend pin is `d4fe3bf7` (pin bump 4, #1168).
- **#1181** (from lean-c-ffi-proofs): open, no PR on origin. Asks for
  `CImplementsFrom.topLevel_entry`.
- **#243** (lean-cc as Lake's C compiler): open; comes after milestone 9
  (atomics), since it needs `lean.h`.
- **#245** (symbol visibility): open; the shared-object variant comes with
  the `-shared` slice.
- **#238** (contract libraries): open. PR 3a has no PR on origin.
- **#987**: an environment object declared only with an enumerated type has
  an unconstrained block size. The fix is E1b, not yet on main.
- **#1207**: `extern T a[]` across units (the MMIO idiom); PR 1 is #1238.
- **#1242**: varargs 1b.
- **#999** (DOC findings): open.

Filed since the last snapshot, as review follow-ups: #1245–#1255, #1257,
#1260, #1261, #1266, #1267, #1272, #1274–#1279. Closed: #1264 (its run
predates #1244's fix).

## Open decisions for Kim

None open in `.decisions/`: ledgers 190 to 202 are answered. Coming: the
musl Theorem 2D draft (ledger 195 follow-up) and a #1037 item on K1f.
