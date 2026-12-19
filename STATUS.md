# Status of lean-verified-c-compiler

As of 2026-12-20 07:30 AEDT, main at `ac4eba005` (#761, merged 07:13).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`), lean-verified-asm
`d905d0e3`, Kraken `35c1bf14`, hardwarefloat `030807f8`. #749 (draft) moves
all four.

## Hosted CI and the tracker page

- CI on main last passed at `976db064a` (#816, finished 06:47). The runs
  at `370275578`, `91fd577db`, `ed9d15a88` and `93eff4f7f` were cancelled
  by later pushes; `ab5f37694` (#860) is in progress and `ac4eba005`
  (#761) is pending.
- The live page is generated from results of 06:49, at revision
  `976db064a` (#816): 27 compile, 78 refused, 105 programs.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress (aggregates A #718, floats S2b2b #800 and S3a #856, bounds PRs 2–3 #843 and #860 merged) | about a week |
| 5 | Driver for real builds | in progress | 1–2 weeks; follows the tracker unblockers |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; #645 PR C1 #816 and PR D #806 merged) | about 2 days |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress (1b-ii-b #802, 1b-ii-c #858 merged) | 1–2 weeks |
| 9 | Further language slices | in progress (semantics; VLA design #873 open) | 2–3 weeks |
| 10 | Concurrency | in progress (stdio design merged, #430) | 3–4 weeks |
| 11 | Hardening and debug information | in progress (plan #758 and S1b2 #854 merged) | 2–3 weeks |
| 12 | Real code at scale | in progress (plan #777 merged; RC-1 #795 open) | 3–4 weeks |
| 13 | AArch64 | in progress (plan #757 and R2 #823 merged) | 4–6 weeks |
| 14 | C function specifications and Lean-toolchain interop | in progress (#820 merged, #239 closed; #872 open) | 2–3 weeks |

- **4.** Floats S3b is next, 1–2 days. Aggregates B/C (#771, #778) are
  re-gating. Fn-ptr F3a/F3b (#752, #782) are in review, 2–3 days. Bounds
  is done (#755 closed).
- **6.** #645 PR C2a (#835) is queued to merge; C2b follows.
- **8.** 1c, constant folding (#863), is in review.
- **9.** The VLA and alloca design (#873, `docs/design/VLA.md`) and PR 7a,
  and volatile c-1a, are in progress.
- **11.** P2a, the canary slot (#866), is in review.
- **12.** RC-1 (#795) is queued to merge; RC-1b (#848) is in review. The
  plan's D1–D4 wait on Kim (ledger 165).
- **13.** The plan's Q1–Q5 wait on Kim (ledger 163).
- **14.** #699's second view (#872, TRUSTED) is in review.

## Work in flight

Heads are the live PR heads at 07:30.

**Merge queue.** Lean merges wait for #785. The order is #785, #853, #795,
#778, #835.

- #785 (`bda751d2b`): an initialiser list's values are evaluated in any
  order, C17 6.7.9p23 (c17-148, TRUSTED).
- #853 (`6bf8a7088`): the frozen unit's system files in `VerifiedCCSpec`
  (#731, TRUSTED).
- #795 (`aab630a6e`): RC-1, BoolInit's integer scanner (milestone 12).
- #778 (`2a1a0a1cb`): aggregates PR C, arrays of arrays and pointers to
  arrays (TRUSTED).
- #835 (`dda0a6325`, draft): #645 PR C2a, the stack the units' calls hold
  (TRUSTED).

**In review or gating.**

- #863 (`d0b898b3c`): milestone 8 PR 1c, constant folding (M1).
- #836 (`7747097db`): docs, pre-existing items from #781, #804 and #819.
- #821 (`235a53284`): tracker and CI report fixes (#766).
- #771 (`bd984b7c5`, draft): aggregates PR B, structure assignment
  (TRUSTED).
- #752 (`2cc873a24`): fn-ptr F3a, function pointers in the intake
  (TRUSTED).
- #782 (`83f2cad2d`, draft): fn-ptr F3b-i, function-pointer parameters,
  results, members and conversions (TRUSTED).
- #865 (`e440924ee`): `_Noreturn` functions in the intake, except on
  `main` (functions unblocker PR A, TRUSTED).
- #866 (`6b5e21317`): milestone 11 P2a, the canary slot.
- #872 (`a6807b9eb`): milestone 14, the views at the last handoffs (#699,
  TRUSTED).
- #848 (`589ecc81f`): milestone 12 RC-1b, integer members of static
  aggregates (#807).
- #873 (`6ea5153b9`): milestone 9, the VLA and alloca design.

**No PR yet.** Floats S3b; volatile c-1a; milestone 9 VLA PR 7a; the
harness defects batch (#779, #773).

**Other.**

- #784 (`fbcb0f250`): PLAN.md, four stale passages. Waits on Kim (ledger
  162).
- #749 (`a2dc94585`, draft): port to lean-hardware-float's value-type API
  and adopt lean-c-frontend decision 56 (new pins for all four
  dependencies).
- #709 (`592a36476`, draft): aggregates plan. #712 (`ac5b62d62`, draft):
  fn-ptr plan.
- lean-c-frontend #365 (`__builtin_alloca`, open), then #374
  (`Program.eraseEnums`, open), which unblocks enums (#416 here).

## Merged since the last snapshot (#847)

| PR | Merge commit | Time | What |
|---|---|---|---|
| #757 | `3d2df9e4f` | 03:43 | Milestone 13: plan |
| #802 | `b60b054fd` | 03:45 | M8 PR 1b-ii-b: model-only classification, `Opt.BSim`/`MxBSim`, `Opt.TEq`, witness plan, cap calculator |
| #777 | `cf7086eb8` | 03:47 | Milestone 12: plan |
| #806 | `d45ad122e` | 03:50 | Tests: the stack-buffer run fixtures of CODE-MODELS section 10 (#645 PR D) |
| #800 | `3035eea33` | 04:07 | Floats S2b2b, xmm emission: SSE parameters, arguments and results (#692, TRUSTED) |
| #851 | `0f928e26b` | 04:25 | Docs: M8 follow-up |
| #823 | `1fe0f2a00` | 04:30 | The lifting leaves `Target/X64/` (milestone 13 R2, TRUSTED) |
| #758 | `1bbacae44` | 04:45 | Milestone 11: plan |
| #843 | `9a0a1385d` | 04:47 | `Slice.checkBackCast` admits a narrowing-size scalar pointer conversion (bounds PR 2 of #755, TRUSTED) |
| #816 | `976db064a` | 05:06 | The call in's stack-bottom witness and the heap-aware free stack (#645 PR C1, TRUSTED) |
| #820 | `c33e0dc85` | 05:40 | Per-return snapshot masks (#699, TRUSTED) |
| #858 | `5539ba73a` | 05:50 | M8 PR 1b-ii-c: totality generic in the pass schedule (#770) |
| #762 | `a7cc7cf14` | 05:53 | Documentation queue (TRUSTED, docstrings only) |
| #833 | `370275578` | 06:08 | Docs: pre-existing defects from the #762, #767, #792 and #794 reviews (batch B) |
| #856 | `91fd577db` | 06:09 | `Select.correct` with floats: drop `funcFltFree` (#692, S3a) |
| #718 | `ed9d15a88` | 06:18 | Aggregates PR A: admit automatic structures without an initialiser |
| #860 | `ab5f37694` | 06:46 | `Slice.checkCompCast` removed (bounds PR 3 of #755, TRUSTED) |
| #854 | `93eff4f7f` | 06:57 | The stack-clash guarantee; the dated exception ends (S1b2, TRUSTED) |
| #761 | `ac4eba005` | 07:13 | Tests: harness fixes from #748, #717 and #649 |

All on 20 Dec.

## Issues of interest

All open unless marked.

- **#290** (downstream verification project): the pieces it needs. Left:
  the fixture instantiating `CImplements.toImage`, which waits on #36 and
  #240 (open); #239 closed 05:43. Last status comment 19 Dec 00:42.
- **#729** (from lean-ffi-proofs): a call-in bridge. Answered 03:31: open
  it as a PR here, in `VerifiedCCLogic`.
- **#731** (from lean-ffi-proofs): occurrence-keyed `systemFiles` in
  `VerifiedCCSpec`. Accepted; PR #853.
- **#243**: lean-cc as Lake's C compiler. After milestone 9 (atomics).
- **Milestone 14:** #240 (`CImplements.toImage`), #699 (the parts #237
  deferred; #820 merged, #872 open). #239 closed.
- **#698**: tracker sample theorems.
- **#829, #837, #844**: frontend miscompiles. lean-c-frontend #342, #344,
  #347 and #350–#352 are closed there; the fixes reach here with the pin
  bump after #749.
- **#748**: pre-existing test-harness defects. Still open after #761.
- **#719**: `Red.memcpy` picks `.undef` bytes at the copy (c17-149).
- **#514**: pointer-fragment copies (c17-143, c17-144); #771 adds a
  further route to both.
- **#861**: #645 PR C2a follow-ups from #835's review.
- **#867**: the intake accepts `inline main` (C17 6.7.4p4).
- **#868**: floats, floating trailing arguments of variadic calls.
- **#869**: floats, arrays of `float`/`double` and pointers to them.
- **#870**: floats, qualified floating types.
- **#871**: floats, `#pragma STDC FENV_ROUND FE_DYNAMIC` in `<math.h>`'s
  classification macros.
- **#874**: the intake accepts `sizeof` of a function designator (C17
  6.5.3.4p1).
- **#875**: noreturn by symbol (`Linked.NoreturnFn`, `noInlineMain` over
  `sharedFunctions`).

## Waiting for Kim

- 162: #784 (PLAN.md stale passages).
- 163: #757's Q1–Q5 (`docs/design/AARCH64.md` section 8).
- 164: #758's open questions (`docs/design/HARDENING.md` section 9).
- 165: #777's D1–D4 (`docs/design/REAL-CODE.md` section 5.3).
