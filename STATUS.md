# Status of lean-verified-c-compiler

As of 2026-12-21 about 19:30 AEDT, main at `9528bad46` (#955, merged 19:04).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2` (#955). Pins (`lake-manifest.json`):
lean-c-frontend `a467f1b8` (Lake package `LeanCFrontend`), lean-verified-asm
`4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`. lean-c-frontend's
main is at `650ee909`, 18 commits past `a467f1b8`; the pin bump #1096 moves
the pin to it.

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
| 12 | Real code at scale | in progress | 14–24 Jan (was 10–17 Jan) |
| 13 | AArch64 | in progress; not staffed | 17–31 Jan |
| 14 | C function specifications and Lean-toolchain interop | in progress | 3–10 Jan |

One estimate moved since the 15:30 snapshot: milestone 12. What each one
rests on:

- **4.** fn-ptr F3a (#752) waits for the pin bump (#1096), then merges main
  and runs its next review round; F3b-i (#782, draft) is stacked on it.
  Qualified and general floats (#1090, for #1034) is in review.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. Next: the pin bump to `650ee909` (#1096).
- **6.** The estimate holds if the remaining #645 PRs go through in one or
  two review rounds each.
- **8.** The VLA lane, below; all of it is in review.
- **9.** The subobject pointer design (#1037), member representation C1
  (#1057) and volatile c-2a-i (#1079) are in review. d72-unions U1 (#1086)
  is held for Kim (ledger 185).
- **10.** Waits on milestone 9's atomics (A1 merged; A2 and A3 not yet on
  origin).
- **11.** No change since 15:30.
- **12.** Moved: no musl test counts as evidence until a correctness
  theorem covers attributed (weak-alias) links (`WF.noFunAttrs`). The musl
  profile design (#1047) and the commons design (#1063) are in review.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 is in the next batch. `CImplements.toImage` (#240) is the
  long pole.

## Work in flight

Heads are the live PR heads at about 19:30. "Draft" is marked; every other
PR is ready for review.

**Merge process.** PRs merge in gated batches. Batch 4 is landing: #955
merged; #1096 merges after its full suite. The next batch follows. gate.sh
fix3 is live: it prints `head=` and runs AREAS in a fixed environment.

**Batch 4.**

- #955 (merged as `9528bad46`): toolchain to `v4.38.0-rc2`, hardwarefloat
  to `v4.38.0-rc2-patch1`.
- #1096 (`12906c622`, draft): lean-c-frontend pin `a467f1b8` → `650ee909`,
  with lean-c-frontend #477's builtin-name rules and #899's alignof refusal
  lifted (TRUSTED).

**Next batch.**

- #1081 (`091bd9826`): VLA 4a-i, the flat dynamic pointer rules.
- #1085 (`dba51f136`): VLA 4a-ii-a, the flat activation's stack pointer is
  a field.
- #1082 (`b33b93622`): pre-7b-4a, the intake's checks reach the VLA
  statements' operands (TRUSTED).
- #1084 (`7a6bc5e2b`): pre-7b-3, the checks of lean-c-frontend #219's
  evaluated `sizeof *p` (TRUSTED).
- #1083 (`0cf2485e2`): tracker, isqrt and crc32 (#698).
- #1070 (`e999c9b16`): d72-sequencing S3, the effective type rule in
  `slice.call-order` (TRUSTED).
- #1030 (`62e60c44e`): choice oracle C2b, the handovers resolve shared dead
  fragments (TRUSTED).
- #942 (`7bb4f4477`): `Slice.intake`'s top-level loops over `toList`
  (#933, TRUSTED).
- #1008 (`0bf06db03`): c17-profile PR 3c, writability per bit (TRUSTED).
- #1025 (`691996936`): GNU statement expressions at statement position
  (TRUSTED). Follow-ups in #1044.
- #885 (`1007d4543`): a decay of an array type with no run-time length asks
  no bytes (TRUSTED).
- #872 (`5bd440bf8`): the views at the last handoffs (#699, TRUSTED).
- #1015 (`2df240446`): typed static initialisers' references are used
  symbols (#922, TRUSTED).

Excluded: #1054 and #1055 (both draft), superseded by #1063's design
(ledger 183 d). Held: #1086 (`2e03f108e`, d72-unions U1), for Kim's ledger
185.

**VLA lane, in review.**

- PR 1d, split: #1080 (`60e12d328`, 1d-i), #1087 (`a48a07be6`, 1d-ii),
  #1088 (`2139f2a57`, 1d-iii).
- #1092 (`1217736f2`): 4a-ii-b, the frame layout's outgoing area and the
  dynamic header.
- #1098 (`f51ab06f0`): 4a-ii-c, the flat dynamic state, stacked on #1092.
- #1091 (`3eab3dceb`): 7c-1, alloca re-specified to lean-c-frontend #365's
  node (TRUSTED).
- pre-7b-4b: not yet on origin.

**Other PRs in review.**

- #1037 (`1ad38d238`): design, pointers that carry the subobject they
  designate (decision 52:b), narrowed. Follow-ups: issues #1066, #1067,
  #1093, #1094, #1095. Ledger 185 asks Kim whether to re-confirm its scope.
- #1057 (`9a3b7db67`): member accesses through a converted pointer carry
  `C.MemberRepr` (#599 class C, C1, TRUSTED).
- #1079 (`805a67a4f`): volatile c-2a-i, the lowering proof's ordinary
  accesses use an access-level volatile fact.
- #752 (`bebc2339e`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Waits for #1096.
- #1090 (`f9dccdefc`): floats credited only for a refused floating type
  (#1034, TRUSTED).
- #1047 (`3c576484c`): milestone 12 D3, the musl profile (design).
- #1063 (`174a534c9`, draft): design, common symbols as real `.comm`
  (ledger 183). Its test issues are #1068, #1075, #1076, #1077.
- #1005 (`bea85a8d1`, draft): `regate_plan.py` and the area-inputs
  manifest (merge-gate S2).

**Open, not in a batch.** #782 (`f273eb450`, draft, fn-ptr F3b-i,
stacked on #752); #1043 (`7addcf906`, draft, Quake Q5 C1a-ii); #1048
(`edf4b1112`, draft, c17-profile PR 3d); #1056 (`a5feb9ea5`, the driver
refuses a `__builtin_expect` hint the frontend drops).

**Not yet on origin.** pre-7b-4b; atomics A2 and A3.

**Other workstreams.** Docs follow-up #999 (DOC findings) has its own
agent. Tracker sample theorems (#698): isqrt and crc32 (#1083) are in the
next batch.

**Quake workstream.** See *Quake* below.

**Not staffed.** Milestone 13 (AArch64); #818 (a foreign startup pointer
with a block of its own, c17-154); #1097 (the less-defined gap for
unsequenced accesses through union pointers the environment hands over,
type-classed `Touch.Same`).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 15:30 snapshot.**

- Batch 3c, 16:53–16:58: #1026 (`8ba7cac58`), #848 (`d9e7b238e`), #1016
  (`6130f1994`), #1052 (`8d0a4ee7b`), #1028 (`a7b444a22`), #1020
  (`41bd64187`), #1059 (`6a4656d53`), #966 (`61f9d5b36`), #1058
  (`8fda95f30`), #1042 (`9b2fbba85`), #1029 (`f23e022ae`), #965
  (`60b3318a0`), #1045 (`73730c865`), #1039 (`8ea07fd3c`), #938
  (`a7e224e02`).
- Batch 4, 19:04: #955 (`9528bad46`).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). The design for real `.comm` is
  #1063 (in review); its PRs are tracked as #1075 (link and object model),
  #1068 (image check), #1076 (statement) and #1077 (emission). #1054 and
  #1055 are superseded by that design.
- **Q1, enums.** E1a: not yet on origin.
- **Q4, floating trailing arguments of variadic calls.** Q4-0 (#946) and
  Q4-1 (#965) are merged.
- **Q5, structure assignment with `float` and `double` members.** C1a-ii
  is #1043 (draft).
- **Q6, subobject provenance.** 3c (#1008) is in the next batch; 3d is
  #1048 (draft). The subobject pointer redesign is #1037.
- **Q8, small refusals.** Qualified floating types (#1016) are merged.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last comment on the issue: 19
  Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is `a467f1b8` (#978). The next bump, to
  `650ee909`, is #1096 in batch 4.
- **#1071** (from lean-c-ffi-proofs): open. Asks for a lean-c-frontend pin
  at `6a46f80a` or later; `650ee909` (#1096) contains it.
- **#1072** (from lean-c-ffi-proofs): open. `EnvSpec.topLevel` cannot name
  the called function.
- **#933** (from lean-c-ffi-proofs): open. PR #942 is in the next batch.
- **#728, #913, #731, #729** (from lean-ffi-proofs): all closed.
- **#243** (lean-cc as Lake's C compiler): open. Its exit, a pinned
  third-party Lake package, needs `lean.h` and so comes after milestone 9
  (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.

Other issues, state as of 19:30:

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

## Open decisions for Kim

- Ledger 185: the 21 Dec guarantee digest (blocks C–H).
