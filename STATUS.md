# Status of lean-verified-c-compiler

As of 2026-12-21 about 07:30 AEDT, main at `a0c0a22e3` (#865, merged 07:16).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1` (#955 moves it to rc2). Pins
(`lake-manifest.json`): lean-c-frontend `9d5795b4` (Lake package
`LeanCFrontend`), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `cc7213ac`. #978 re-pins lean-c-frontend to `a467f1b8`;
lean-c-frontend's main is at `949a8f99`, 7 commits further on.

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

No estimate moves since the 03:30 snapshot. What each one rests on:

- **4.** The functions unblocker's PR A (#865) and incomplete composites
  (#964) are merged. Left in flight: fn-ptr F3a (#752) and F3b-i (#782),
  and the functions unblocker's PR B (#907). F3a and F3b-i are still the
  long pole.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. The frontend bump to `a467f1b8` (#978) is in review, with the
  driver refusals for the frontend's wrong folds (#982, for #980) stacked
  on it. The interim driver refusals (#938) are in the merge queue.
- **6.** The estimate holds if the remaining #645 PRs go through in one or
  two review rounds each.
- **8.** The pass framework (#713) and 2a, B1 (#895) are merged. The rest
  of the pass schedule is ahead.
- **9.** M9 PRs 1a (#957) and 1b (#969), and volatile c-1c-i (#943) and
  c-1c-ii-a (#970), are merged. M9 PR 1c (#981) and volatile c-1c-ii-b
  (#991) are in review. VLA 7b waits on the frontend bump (#978); that is
  what holds the range.
- **10.** Waits on milestone 9's atomics; no PR in flight.
- **11.** D1b3a (#939) is merged. D1b3b-i (#983) is in review; D1b3b-ii
  opens stacked on it.
- **12.** RC-1b (#848) has its merge-queue turn now. The milestone 12 plan
  is being written. The estimate follows the tracker unblockers.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** #872 is at its stop round. `CImplements.toImage` (#240) is the
  long pole.

## Work in flight

Heads are the live PR heads at about 07:30. "Draft" is marked; every other
PR is ready for review.

**Merge queue.** Serialised, because the PRs share `Slice.lean`, `run.sh`,
the goldens, C-SEMANTICS.md and TRUST.md. In order:

1. #848 (`6bf4cee32`): milestone 12 RC-1b, integer members of static
   aggregates (#807). Its turn now; one more review round after the merge
   from main.
2. #968 (`41e97fd90`, draft): identity pointer casts of object pointers
   (Q8 PR B, part of #808, TRUSTED). Gated; waits for its turn.
3. #938 (`4ae766c18`): driver refusals of the known frontend miscompiles,
   and TRUST.md's known-defects list (ledger 173 F, TRUSTED).
4. #942 (`b82d297df`, draft): `Slice.intake`'s top-level loops over
   `toList`, linear in the kernel (#933, TRUSTED).
5. #946 (`32f46758e`, draft): floating trailing arguments of variadic
   calls (Q4-0, #868, TRUSTED).
6. #965 (`d16d57eca`, draft): the SSE class in the variadic layout (Q4-1,
   TRUSTED).
7. #955 (`c51e780c0`): toolchain to `v4.38.0-rc2`, hardwarefloat to
   `v4.38.0-rc2-patch1`.

**In review.**

- #978 (`5ceadd753`): re-pin lean-c-frontend to `a467f1b8` (TRUSTED).
  Codex round 4.
- #982 (`0924224c5`, draft): the driver refuses three GNU folds the pinned
  frontend gets wrong (#980). Stacked on #978.
- #752 (`00bac82c8`): fn-ptr F3a, function pointers in the intake
  (TRUSTED).
- #782 (`544e6384a`, draft): fn-ptr F3b-i, stacked on #752 (TRUSTED).
- #950 (`2ed1b4216`, draft): common symbols in the linked semantics (Q7
  PR B, TRUSTED).
- #966 (`876f04361`, draft): a dead pointer's fragment reads as its
  address byte (choice oracle C2a, TRUSTED).
- #973 (`29c7ed8f8`, draft): a structure result returned in memory at the
  environment boundary (Q5 PR C1a-i, TRUSTED).
- #907 (`12484c32e`): static functions without a prototype (functions
  unblocker PR B, TRUSTED).
- #981 (`32099d25a`): M9 PR 1c, `Cfg.prune`, the `Cfg.Ok` declaration
  facts and the `Cfg.DynOk` checker.
- #983 (`72a07f4d2`): prefix maps and the compilation directory (M11
  D1b3b-i, TRUSTED).
- #991 (`bfafb6469`, draft): volatile c-1c-ii-b, `FlatLayout.vols`; Flat
  and Mx ordinary accesses refuse volatile bytes.

**At the stop round, waiting to merge.**

- #872 (`3828b3b69`): milestone 14, the views at the last handoffs (#699,
  TRUSTED).
- #885 (`af36a7bf3`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #904 (`10873ef24`): tests, sub-harnesses that ran nothing or stopped
  early fail (#773).

**Quake workstream.** See *Quake* below.

**Not yet on origin.** M11 D1b3b-ii (stacked on #983); Q6 PR 3b, typed
blocks (TRUSTED); tracker sample theorems group A PR 4 (lcg proved, roman
in progress, arena blocked by #375); Q1 E1a (waits for #978); the
milestone 12 plan (no PR yet).

**Not staffed.** Milestone 13 (AArch64); #922 (`C.usedSyms` ignores typed
static initialisers, so `InitExprsOK` can pass vacuously); #818 (a foreign
startup pointer with a block of its own, c17-154).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 03:30 snapshot.** #962 (`3fc53ec54`), #969
(`b63bf76b6`), #939 (`dcba18733`), #971 (`cf26aa24d`), #964
(`b1cb33956`), #970 (`79057ed36`), #954 (`4b87c9093`), #985
(`8154ffb83`), #865 (`a0c0a22e3`).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). PR A, the lean-c-frontend option
  (lean-c-frontend #434), is in `a467f1b8`, which #978 pins. PR B, #950:
  in review. Then PR C (`.comm` emission, the object model, the image
  check, lifting the intake refusal) and PR D (the driver's `-fcommon`).
- **Q1, enums.** E1a is approved and waits for #978, which carries
  lean-c-frontend's enum erasure (`Program.eraseEnums`, its #381).
- **Q4, floating trailing arguments of variadic calls.** Q4-0, #946
  (closes #868), and Q4-1, #965 (the SSE class), both in the merge queue.
- **Q5, structure assignment with `float` and `double` members.** PR A
  (#949) is merged. PR C1a-i, #973 (structure results returned in
  memory), is in review. The `trace_t`, `sizebuf_t` and `model_t` copies
  wait for Q1 and for PR C.
- **Q6, subobject provenance.** PR 3a, the `Layout` move (#954), is
  merged. PR 3b, typed blocks, is about to open (TRUSTED).
- **Q8, small refusals.** PR A (#952, `goto` back) is merged. PR B, #968
  (identity pointer casts, part of #808): gated, in the merge queue. #870
  (qualified floating types) is open.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last status comment on the
  issue: 19 Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  Main's lean-c-frontend pin is `9d5795b4`. #978, the bump to `a467f1b8`,
  is in review; lean-c-ffi-proofs waits on it. `a467f1b8` includes the
  enum erasure (#381), the `__builtin_constant_p` folds (its issue #382),
  the kernel-cheap checker functions (#427, #437) and `-fcommon` (#434).
- **#933** (from lean-c-ffi-proofs): open. `Slice.intake`'s top-level
  loops over `toList`; PR #942 (draft, in the merge queue).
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
  gets wrong; #982 does it.
- **#986**: pre-existing difftest and bench test gaps (from #985's review).
- **#987**: an environment object declared only with an enumerated type
  has an unconstrained block size (c17-168).
- **#989**: `Slice.prune` drops a system-header definition named only by a
  retained typed initialiser.
- **#990**: debug-section read-back refuses compressed debug sections (a
  trusted inflate would lift it).
- **#992**: weak resolution reads the frontend's merged weak, which GCC's
  binding can contradict (asm-label alternate names).
