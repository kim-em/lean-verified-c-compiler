# Status of lean-verified-c-compiler

As of 24 Dec about 19:30 AEDT, main at `a1c3d9871` (#1490, merged 19:04
on 24 Dec), after merge train 12. All times are AEDT.

Toolchain `leanprover/lean4:v4.38.0-rc2`. Pins (`lake-manifest.json`):
lean-c-frontend `3e8cb26e` (Lake package `LeanCFrontend`, #1521),
lean-verified-asm `4bd7a3c3`, Kraken `ced3a53d`, hardwarefloat `c992de6c`.
lean-c-frontend's main is at `cf35ea8b`; no re-pin PR is open.

## Where the project stands

Train 12 merged four PRs between 19:00 and 19:04 on 24 Dec: volatile
iii-2d-1b, volatile parameters' entry (#1527); UA2′, union member
addresses from declared objects (#1524); Quake Q5 PR 4a, which admits
definitions whose structure result is returned in memory, called from
outside (#1526); and `va_arg` in variadic definitions, end to end
(#1490). Milestone 4's remaining language work is now enums E3-i and E4,
volatile iii-2d-2, `va_copy` and the internal structure-return calls
(C2-int). Milestone 9 has atomics A2, A3 and A5 and VLA lowering in
progress, and milestone 8 has its second optimisation (B3) in its gate.
The nauty statements are close to landing. Milestones 6 (its exit
record), 11 and 13 have no one on them.

## Milestones and targets

Milestone numbers are PLAN.md's (*Milestones*). Every date is an
estimate: it assumes the current pace on main (a merge train every few
hours) and rests on the work in flight below.

| Item | State | Estimated completion (AEDT) |
|---|---|---|
| M4 language slices, and the `quake` row compiling | in progress; Q5 PR 4a on main (#1526), C2-int local | about 3 Jan, low confidence |
| nauty tracker theorem (statements on main) | N1 #1481 in train 13; N2 in final review; start-up fn-ptr PR ready to gate | about 27 Dec |
| M9 atomics | A2 and A3-i gating; A3-ii and A5-1 in progress | about 8 Jan |
| M9 VLA | 2a and 4a-iii gating | about 5 Jan |
| M8 optimisation | B3 gating; only constant folding (#863) on main | about 10 Jan |
| M4 volatile iii-2d | iii-2d-1 and 1b on main (#1508, #1527); 2a in review | about 29 Dec |
| M4 enums E3-i and E4 | E3-i in train 13; E4 waits for it | about 27 Dec |
| M6 PIC, the exit record | #645, its last listed item, closed by #1334; exit not recorded | not staffed |
| M11 hardening and debug information | `-g` series on main; no PR | not staffed |
| M13 AArch64 | no PR | not staffed |

Notes on the estimates:

- **Quake.** On the tracker page the `quake` row is refused by six
  kinds: abi-domain, fn-ptr, aggregates, enums-abi, provenance
  (`slice.pun`) and d72-unions (`slice.union-addr`). The page predates
  #1526 and #1524, which address the first and the last, and #1086 follows
  UA2′. The page shows only each unit's first refusing stage, so lifting
  one kind can expose others; hence the low confidence.
- **nauty.** The date is for the statements (N1, N2) and the start-up
  function-pointer initialisers they need being on main. The proofs live
  in another repository (ledger 209 a) and are dated separately.
- **Milestones not in the table.** M1, M2, M3 and M7 are done. M5
  trails M4 by a few days. M10 waits on M9's atomics. M12 (musl; shared
  `libc.so` statement on main, unproved) and M14 (the tracker theorems
  and C function specifications) are unchanged since the last snapshot.

## Tracker

The live page (https://kim-em.github.io/lean-verified-c-compiler/) is
stamped "Generated from results of 2026-12-24T03:36:50Z · revision
93747f1bc", that is 14:36 on 24 Dec, on main as of #1519 (train 10). It
shows none of trains 11 and 12. The run on `9aa4ebf54` (#1493) was
superseded; a run on `a1c3d9871` started at 19:36.

On that page, 71 of 129 programs compile, 57 are refused and one fails
to link.

## Work in flight

Open PRs, with heads at about 19:45:

- **Train 13, forming:**
  - #1481 (`7652e25c0`), nauty N1, graphs, relabelling, isomorphism and
    nauty's packed bytes;
  - #1491 (issue), the any-reading rule for `va_arg`, local;
  - #1502 (`cd458f4ca`), `va_copy`, closes #975;
  - #1086 (`651438aad`), d72-unions U1 and UA4′;
  - #1532 (`0dd43bc44`), anchor rename;
  - Enums E3-i, enum types in the frontend intake, local.
- **Local, in review or gating (no PR yet):**
  - C2-int, Quake structure results for calls inside the program;
  - N2, the nauty canonical-labelling theorem statements;
  - start-up function-pointer initialisers (TRUSTED), pointers to
    external functions in external objects' initialisers;
  - volatile iii-2d-2a;
  - atomics A2, A3-i and A5-1 (A3-ii in progress);
  - VLA 2a and 4a-iii;
  - optimisation B3;
  - a `va_list` initialiser refusal: a fabricated `va_list` initialiser
    made `va_arg` defined, a gap that predates #1490. The fix PR is
    starting.
- **Also open:** #1238 (`b84931bd4`) and #1315 (`2460ae84c`), #1207's
  `extern T a[]` across units; #1142 (`4e5d7f71d`, DOC); drafts #1196
  (`6be74db26`), #1316 (`e061e2459`), #1325 (`76bdc18e3`) and #1055
  (`92f89194a`); plan drafts #709 and #712.

**Hosted CI.** Main runs only the essentials (#1265); CI on `a1c3d9871`
is running. The full suite runs in the local gate before each merge.

## Issues of interest

- **#290** (from verified_extern): closed on 23 Dec. `CImplements.toImage`
  (#240) is proved on main.
- **The frontend pin** (for lean-c-ffi-proofs and verified-extern-29):
  main pins lean-c-frontend `3e8cb26e` (#1521); its main is at
  `cf35ea8b`, and no re-pin PR is open.
- **#1181** (from lean-c-ffi-proofs, `CImplementsFrom.topLevel_entry`):
  open, no PR.
- **#243** (lean-cc as Lake's C compiler): open; comes after M9's
  atomics, for `lean.h`.
- **#245** (symbol visibility): open; the shared-object variant comes
  with the `-shared` slice.
- **#975** (`va_copy` of a list whose `gp_offset` is indeterminate):
  open; #1502 closes it.
- **#1242** (varargs 1b): open; `va_arg` is on main (#1490), `va_copy`
  is #1502.
- **#1491** (`va_arg`'s undefined reading should need every reading to
  fail): open; in train 13.
- **#1207** (`extern T a[]` across units): open; #1238 and #1315.
- **#1370** (completeness limits of the first volatile flip) and
  **#1004** (volatile `float` and `double`): open.
- **#999** (DOC findings): open.
- **Filed since the last snapshot,** all open: #1525 (UA2′ follow-up,
  the asm opacity conflict test), #1528 (UA1′ test, a shared/unshared
  byte boundary), #1529 (`free` in `Glibc.lib` stricter than C17
  7.22.3.3p2 for `calloc` and foreign blocks) and #1530 (unconfirmed:
  `free` of an ambiguous pointer does not commit its candidate).

## Open decisions for Kim

- 219: the daily guarantee digest of 24 Dec, six blocks (A to F).
