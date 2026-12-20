# Status of lean-verified-c-compiler

As of 2026-12-21 about 03:30 AEDT, main at `16bdb3434` (#887, merged 03:09).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1` (#955 moves it to rc2). Pins
(`lake-manifest.json`): lean-c-frontend `9d5795b4` (Lake package
`LeanCFrontend`), lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`,
hardwarefloat `cc7213ac`. The next frontend bump targets lean-c-frontend
`a467f1b8` (merged 02:05), 26 commits after `9d5795b4`; lean-c-frontend's
main is at `18fef6fe`, 2 commits further on.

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

No estimate moves since the 23:30 snapshot. What each one rests on:

- **4.** Left in flight: fn-ptr F3a (#752) and F3b-i (#782), the functions
  unblocker's PRs A and B (#865, #907), incomplete composites (#964). F3a
  and F3b-i are still the long pole.
- **5.** Follows the tracker unblockers, so it trails milestone 4 by a few
  days. #887 (the lean-c-frontend pin to `9d5795b4`) is merged; the next
  bump, to `a467f1b8`, has started. The interim driver refusals (#938) are
  in the merge queue.
- **6.** The estimate holds if the remaining #645 PRs go through in one or
  two review rounds each.
- **8.** The pass framework (#713) and 2a, B1 (#895) are merged. The rest
  of the pass schedule is ahead.
- **9.** M9 PR 1a (#957) and volatile c-1c-i (#943) are merged; M9 PR 1b
  (#969) is at its final gate and volatile c-1c-ii-a (#970) is in review.
  VLA 7b waits on the next frontend bump; that is what holds the range.
- **10.** Waits on milestone 9's atomics; no PR in flight.
- **11.** D1b3a (#939) is in the merge queue.
- **12.** RC-1b (#848) is in review; the milestone 12 plan is being
  written. The estimate follows the tracker unblockers.
- **13.** Not staffed. The estimate assumes it is staffed by about 24 Dec.
- **14.** The frozen system files (#853, closing #731) and link
  monotonicity (#951, closing #913) are merged; #872 is at its stop round.
  `CImplements.toImage` (#240) is the long pole.

## Work in flight

Heads are the live PR heads at about 03:30. "Draft" is marked; every other
PR is ready for review.

**Merge queue.** Serialised, because the PRs share `Slice.lean`, `run.sh`,
the goldens, C-SEMANTICS.md and TRUST.md. In order:

1. #962 (`65466c489`, draft): `volTable`'s fuel-out base is `[]` (cyclic
   tables only; TRUSTED). Re-gating.
2. #939 (`d591cff47`, draft): `-g` in the driver, records and replay
   (milestone 11 D1b3a, TRUSTED).
3. #964 (`4e341f003`, draft): the intake refuses an incomplete composite
   entry that lists members (TRUSTED).
4. #954 (`7d67a3b08`, draft): the layout definitions move to
   `VerifiedCCSpec/C/Layout.lean` (Q6, c17-profile PR 3a, #597, TRUSTED).
5. #865 (`36f8cf72b`): `_Noreturn` functions in the intake (functions
   unblocker PR A, TRUSTED).
6. #968 (`41e97fd90`, draft): identity pointer casts of object pointers
   (Q8 PR B, part of #808, TRUSTED). Green.
7. #938 (`4ae766c18`): driver refusals of the known frontend miscompiles,
   and TRUST.md's known-defects list (ledger 173 F, TRUSTED).
8. #942 (`b82d297df`, draft): `Slice.intake`'s top-level loops over
   `toList`, linear in the kernel (#933, TRUSTED).
9. #946 (`32f46758e`, draft): floating trailing arguments of variadic
   calls (Q4-0, #868, TRUSTED).
10. #965 (`184badfad`, draft): the SSE class in the variadic layout (Q4-1,
    TRUSTED). Codex round 6.
11. The next frontend bump, to lean-c-frontend `a467f1b8`: just started,
    no PR yet; ETA about 21 Dec midday.
12. Q1 E1a, enums: approved; waits for that bump. No PR yet.
13. #955 (`c51e780c0`): toolchain to `v4.38.0-rc2`, hardwarefloat to
    `v4.38.0-rc2-patch1`.

**In review.**

- #752 (`a804133b2`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Codex round 17.
- #782 (`cee9f2c83`, draft): fn-ptr F3b-i, stacked on #752 (TRUSTED).
- #950 (`05858bcb6`, draft): common symbols in the linked semantics (Q7
  PR B, TRUSTED). Codex round 8.
- #970 (`23b93bd05`, draft): volatile c-1c-ii-a, IR ordinary accesses
  undefined on volatile bytes. Codex round 1.
- #969 (`f0c0671b0`): M9 PR 1b, the dynamic IR forms and their Lc and Cfg
  semantics, refused downstream. Final gate.
- #971 (`8287972c2`, draft): tracker sample theorems group A PR 3, cells,
  words and records proved (#698). Codex round 3.
- #848 (`2d3134bd7`): milestone 12 RC-1b, integer members of static
  aggregates (#807).
- #973 (`3c82a948f`, draft): a structure result returned in memory at the
  environment boundary (Q5 PR C1a-i, TRUSTED). Being opened.
- #966 (`1dc0a8f8b`, draft): a dead pointer's fragment reads as its
  address byte (choice oracle C2a, #610 series, TRUSTED). Gate.
- #907 (`12484c32e`): static functions without a prototype (functions
  unblocker PR B, TRUSTED).

**At the stop round, waiting to merge.**

- #872 (`3828b3b69`): milestone 14, the views at the last handoffs (#699,
  TRUSTED).
- #885 (`af36a7bf3`): a decay of an array type with no run-time length asks
  no bytes (c17-153, #783, TRUSTED).
- #904 (`10873ef24`): tests, sub-harnesses that ran nothing or stopped
  early fail (#773).

**Quake workstream.** See *Quake* below.

**Not yet on origin.** The milestone 12 plan; the next frontend bump; Q1
E1a.

**Not staffed.** Milestone 13 (AArch64); #922 (`C.usedSyms` ignores typed
static initialisers, so `InitExprsOK` can pass vacuously); #818 (a foreign
startup pointer with a block of its own, c17-154).

**Plans (draft).** #709 (`592a36476`): aggregates plan. #712
(`ac5b62d62`): fn-ptr plan.

**Merged since the 23:30 snapshot.** #900 (`396fbd12f`), #927
(`b5e45a81e`), #943 (`409f2a051`), #951 (`d0c0f0253`), #853
(`d71c34ab5`), #957 (`37feb7a7f`), #949 (`97cafb65b`), #952
(`4aab12ddf`), #887 (`16bdb3434`).

## Quake

The tracker's `quake` row is refused at the driver: lean-cc refuses
`-fcommon` (`driver.option`), and WinQuake links only with it. Behind that
refusal, the intake's refusals are being lifted item by item. What still
blocks Quake compiling:

- **Q7, `-fcommon`** (the row's blocker). PR A, the lean-c-frontend option
  (lean-c-frontend #434, closing its #419), is merged and is in
  `a467f1b8`. PR B, #950: Codex round 8. Then PR C (`.comm` emission, the
  object model, the image check, lifting the intake refusal) and PR D (the
  driver's `-fcommon`).
- **Q1, enums.** E1a is approved and waits for the bump to `a467f1b8`,
  which carries lean-c-frontend's enum erasure (`Program.eraseEnums`, its
  #381).
- **Q4, floating trailing arguments of variadic calls.** Q4-0, #946
  (closes #868), and Q4-1, #965 (the SSE class), both in the merge queue.
- **Q5, structure assignment with `float` and `double` members.** PR A
  (#949) is merged. PR C1a-i, #973 (structure results returned in
  memory), is being opened. The `trace_t`, `sizebuf_t` and `model_t`
  copies wait for Q1 and for PR C.
- **Q6, subobject provenance.** PR 3a, the `Layout` move, #954: in the
  merge queue.
- **Q8, small refusals.** PR A (#952, `goto` back) is merged. PR B, #968
  (identity pointer casts, part of #808): green, in the merge queue. #870
  (qualified floating types) is open.

## Issues other sessions asked about

- **#290** (priority; from verified_extern): open. Item 1 (`lvcc-compile`,
  #483), item 2's foreign `PT_TLS` (#532), PIE linking with Lake and lld,
  and both parts of the AST-only image check (#648, #662) are merged. Left:
  `CImplements.toImage` (#240), which waits on #36 (environment activity
  between top-level calls). Both are open. Last status comment on the
  issue: 19 Dec 00:42.
- **For lean-c-ffi-proofs and verified-extern-29: the frontend bumps.**
  #887 is merged (`16bdb3434`, 03:09); main's lean-c-frontend pin is
  `9d5795b4`. The next bump, to `a467f1b8`, has just started (no PR yet,
  ETA about 21 Dec midday); lean-c-ffi-proofs waits on it. `a467f1b8`
  includes the enum erasure (#381), the `__builtin_constant_p` folds (its
  issue #382), the kernel-cheap checker functions (#427, #437) and
  `-fcommon` (#434).
- **#933** (from lean-c-ffi-proofs): open. `Slice.intake`'s top-level
  loops over `toList`; PR #942 (draft, in the merge queue).
- **#728** (from lean-ffi-proofs): closed (20 Dec 23:30). Main's
  lean-c-frontend pin is after `85c8b066`.
- **#913** (from lean-ffi-proofs): closed by #951 (link monotonicity).
- **#731** (from lean-ffi-proofs): closed by #853. **#729** is closed by
  #884.
- **#243** (lean-cc as Lake's C compiler): open. The issue's exit, a
  pinned third-party Lake package, needs `lean.h` and so comes after
  milestone 9 (atomics).
- **#245** (symbol visibility): open. Executables are done (#469, #677);
  the shared-object variant comes with the `-shared` slice.
