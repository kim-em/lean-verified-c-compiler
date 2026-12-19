# Status of lean-verified-c-compiler

As of 2026-12-20 03:30 AEDT, main at `8492fc072` (#793, merged 03:18).
All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc1`. Pins (`lake-manifest.json`):
lean-c-frontend `92db4912` (Lake package `LeanCFrontend`), lean-verified-asm
`d905d0e3`, Kraken `35c1bf14`, hardwarefloat `030807f8`. #749 (draft) moves
all four.

## Hosted CI and the tracker page

- CI on main last passed at `85cbe5d00` (#769, 01:59). The runs at
  `308d8233b`, `846ab347b` and `5e18548b3` were cancelled by later pushes;
  `92c88697b` (#834) is in progress and `8492fc072` (#793) is queued.
- The live page is generated from results of 02:09, at revision
  `5fef22da6` (#792): 25 compile, 78 refused, 103 programs.

## Milestones

Milestones as in PLAN.md, *Milestones*. All estimates are estimates; they
assume the current pace on main holds and rest on the work in flight below.

| # | Milestone | State | Estimate |
|---|---|---|---|
| 1 | Skeleton and boundaries | done | |
| 2 | The memory-bridge spike | done | |
| 3 | First slice | done | |
| 4 | Language slices | in progress | about a week |
| 5 | Driver for real builds | in progress | 1–2 weeks; follows the tracker unblockers |
| 6 | Code-model slices (PIE, then PIC) | in progress (PIE done; #645 PR B merged, #751) | about 2 days |
| 7 | SSA and the proved allocator | done (#306) | |
| 8 | Optimisation slices | in progress (1b-i #713, 1b-ii-a #793 merged) | 1–2 weeks |
| 9 | Further language slices | in progress (semantics) | 2–3 weeks |
| 10 | Concurrency | in progress (stdio design merged, #430) | 3–4 weeks |
| 11 | Hardening and debug information | in progress (S1a #792, S1b1 #834 merged; plan #758 open) | 2–3 weeks after #758 merges |
| 12 | Real code at scale | plan in review (#777); RC-1 is #795 | 3–4 weeks |
| 13 | AArch64 | in progress (R1 #760 merged); plan #757 waits on Kim's answer to Q1–Q5 | 4–6 weeks |
| 14 | C function specifications and Lean-toolchain interop | in progress (#756 merged; #820 open) | 2–3 weeks |

- **4.** Floats: S2b2b (#800) is at its gate, then S3; about 1–2 days.
  Aggregates A/B/C (#718, #771, #778), fn-ptr F3a/F3b (#752, #782) and
  bounds PRs 2–3 (#843, then the next; PR 1 is #776, merged): 2–4 days.
- **6.** #645's PR C1 (#816), C2a (#835), C2b (no PR yet) and D (#806) are
  in flight.
- **8.** 1b-ii-b (#802) is re-gating.

## Work in flight

Heads are the live PR heads at 03:30.

- #800 (`e87e50bf9`): floats S2b2b, xmm emission (TRUSTED). At its gate.
- #752 (`d5c563d4f`): fn-ptr F3a, function pointers in the intake
  (TRUSTED). Codex round 5.
- #782 (`8067374f6`, draft): fn-ptr F3b-i, function-pointer parameters,
  results, members and conversions (TRUSTED). Codex round 4.
- #718 (`b2e7efc30`): aggregates PR A, automatic structures without an
  initialiser. Codex round 17.
- #771 (`0afbd6cd6`, draft): aggregates PR B, structure assignment
  (TRUSTED). Codex round 5.
- #778 (`1d1076cf7`): aggregates PR C, arrays of arrays and pointers to
  arrays (TRUSTED). Final checks.
- #843 (`bc6fc38c8`): bounds PR 2, narrowing-size scalar pointer
  conversions (TRUSTED). At its stop round, gating.
- #802 (`3862c6f54`, draft): milestone 8 PR 1b-ii-b. Re-gating.
- #758 (`d37e0f87f`): milestone 11 plan. Codex round 19.
- #777 (`bc85f4c54`): milestone 12 plan. Gating.
- #757 (`198aa75e1`): milestone 13 plan. Codex round 23.
- #795 (`87eacf84f`): RC-1, BoolInit's integer scanner (milestone 12).
  Astra round 7.
- #823 (`b63e4d901`): milestone 13 R2, the lifting leaves `Target/X64/`
  (TRUSTED). Gate 4.
- #806 (`875ce1bf8`, draft): #645 PR D, the stack-buffer run fixtures.
  Re-gating.
- #816 (`28cc0e9f3`): #645 PR C1, the call in's stack-bottom witness and
  the heap-aware free stack (TRUSTED). Gating.
- #835 (`e70112449`, draft): #645 PR C2a, the stack the units' calls hold
  (TRUSTED). Codex round 4.
- #762 (`a1ef2fe53`): documentation queue (TRUSTED, docstrings only).
  Gating.
- #836 (`3e3e6e9f6`): docs PR A, pre-existing items from #781, #804 and
  #819.
- #821 (`1f48fe18d`): tracker and CI report fixes (#766). Codex round 4.
- #761 (`f73533000`): test-harness fixes (#748, #717, #649). Codex
  round 7.
- #785 (`325b2a8b5`): an initialiser list's values in any order, C17
  6.7.9p23 (c17-148, TRUSTED). Codex round 6.
- #820 (`92950ff81`): milestone 14, per-return snapshot masks (#699)
  (TRUSTED). Its round 2 was the stop round.
- #784 (`fbcb0f250`): PLAN.md, four stale passages. Waits on Kim
  (ledger 162).
- #749 (`35365fa9a`, draft): port to lean-hardware-float's value-type API
  and adopt lean-c-frontend decision 56 (new pins for all four
  dependencies).
- #709 (`592a36476`, draft): aggregates plan. #712 (`ac5b62d62`, draft):
  fn-ptr plan.

**Frontend pin queue.** On lean-c-frontend main and serialised behind
the pin bump after #749: #338 (closes #330), #341, #343 and #346
(nullToPointer, closes #327), all merged there. Open there: #342, #344,
#347 and #350–#352. Three live frontend miscompiles are tracked here:
#829 (lean-c-frontend #342), #837 (#344) and #844 (the #837 family).

## Merged since the last snapshot (#684)

| PR | Merge commit | Time | What |
|---|---|---|---|
| #706 | `33330ef68` | 19 Dec 22:38 | Pointer subtraction through the intake (ptr-diff, TRUSTED) |
| #714 | `1792f7cb0` | 19 Dec 23:19 | Tracker sample theorems: fib's C theorem and machine-code corollary (#698) |
| #756 | `c67487508` | 19 Dec 23:54 | CallSpec and CallEntry see the shared view (#239, TRUSTED) |
| #713 | `ed5d0b660` | 00:05 | Milestone 8 PR 1b-i: the pass framework, with an empty pass list |
| #767 | `fc6b9d373` | 00:42 | Docs: COMPLETENESS and COMPILER-ARCH pre-existing defects (#764) |
| #751 | `36631ba94` | 00:45 | The layout witness on the boundary events (#645 PR B, TRUSTED) |
| #759 | `c66ab0614` | 00:56 | CI: authenticated, backed-off tracker fetches; the daily run uses its own copy (#675) |
| #792 | `5fef22da6` | 01:08 | Stack clash S1a: `StackProbed`, proved of every emitted code section |
| #760 | `8a032f8bb` | 01:27 | Milestone 13 R1: the back end owns its selection premise (`Backend.ready`) |
| #794 | `308d8233b` | 01:55 | Docs: foreign startup pointers and announcements (restrictions 7 and 8, #746) |
| #769 | `85cbe5d00` | 01:59 | Tracker sample theorems: hanoi's first number printed, in C and machine code (#698) |
| #776 | `846ab347b` | 02:29 | Stack parameters: `Bounds.maxParams` is 22 (bounds PR 1 of #755, TRUSTED) |
| #825 | `5e18548b3` | 02:55 | Foreign startup pointers keep only their rebuilt provenance (#805 item 2, c17-154, TRUSTED) |
| #834 | `92c88697b` | 03:09 | Stack clash S1b1: the register classifier against Kraken, and how `%rsp` moves |
| #793 | `8492fc072` | 03:18 | M8 PR 1b-ii-a: the slot discipline, and the Theorem 2 chain over any schedule |

Times are 20 Dec unless marked.

## Issues of interest

All open.

- **#290** (verified_extern): the pieces a downstream verification project
  needs. Done: frozen-AST compile API (#483), foreign `PT_TLS` (#532), PIE
  linking (#244), the AST-only image check (#648, #662), the `LinkedFrom`
  handoff (#680), consistent placement of the pinned startup memory
  (#735). Left: the fixture instantiating `CImplements.toImage`, which
  waits on #36, #239 and #240 (all open).
  Last status comment 19 Dec 00:42.
- **#729** (from lean-ffi-proofs): a call-in bridge, `CImplements` from
  `VerifiedCCLogic`'s `Exec` for scalar parameters. lean-ffi-proofs has a
  working version against `00d3b2ff` and asks whether to open it as a PR
  here or keep it on its side; no reply yet.
- **#731** (from lean-ffi-proofs): occurrence-keyed `systemFiles` in
  `VerifiedCCSpec`, kernel-reducible. No reply yet.
- **#243** (verified_extern): lean-cc as Lake's C compiler. The in-repo
  Lake fixture passes; the issue closes when a pinned third-party Lake
  package's `extern_lib` C builds, links and passes its tests under an
  unmodified Lake. Needs `lean.h`, so after milestone 9 (atomics).
- **Milestone 14:** #239 (`CallInTotal`, `CImplements`, `ImageGuarantee`;
  #756 merged), #240 (`CImplements.toImage`), #699 (the parts #237
  deferred; #820 open).
- **#698**: tracker sample theorems. fib (#714) and hanoi (#769) are
  merged.
- **#829, #837, #844**: frontend miscompiles. Fixes are in progress on the
  lean-c-frontend side (#342, #344, #347, #350–#352) and land here with the pin bump after
  #749.
- **#748**: pre-existing test-harness defects; #761 fixes them.
- **#719**: `Red.memcpy` picks `.undef` bytes at the copy (c17-149).
- **#514**: pointer-fragment copies (c17-143, c17-144); #771 adds
  structure assignment as a further route to both.

## Waiting for Kim

- #784 (PLAN.md stale passages, ledger 162).
- #757's Q1–Q5 (milestone 13 plan, ledger 163).
