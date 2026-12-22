# Volatile: milestones and the flip conditions

The compiler accepts no `volatile` object today. The checker `Typed` has a `vol` flag (#1190), but `Typed.check`, and with it every top-level statement, sets it to `false`. This file lists the steps that lead to turning it on (c-2c), and the conditions that must hold before that is done. It is a plan, not part of the trusted base.

## Landed
- c-1c-ii-a, c-1c-ii-b and c-1c-iii (#970, #991, #1000): ordinary IR accesses to volatile bytes are undefined; `Emit.layout` takes the link's volatile ranges.
- #998 A, B and C (#1023, #1031, #1039): label avoidance, and calls, entry and cleanup.
- c-2b-i (#1136): `vols_in` and `vols_correspond` for any volatile objects.
- c-2a-i (#1079, in #1209): the `VolAccAt`/`OrdAccess` premise at ordinary access sites.
- c-2a-iii-1 (#1146, in #1197): the lowering emits volatile loads, stores and read-modify-writes.
- c-2a-iii-0 (#1190, TRUSTED): the `vol` flag in `Typed` and `Slice` (`sliceV?`).
- c-2a-ii (#1271, TRUSTED): `VolAccAt` from the designation invariant. `InvAt.novol` is deleted. `VolTouchAgg` and `Block.VolAggAt` count arrays of volatile elements (C17 6.7.3p7).
- c-2a-iii-2a (#1256): `vol` threaded through the lowering typing. Sites still fixed at `vol := false` carry the comment `-- vol := false: generalised by c-2a-iii-2 M3`.
- c-2a-iii-2b-0 (#1298): the operand shape of volatile nodes in `GR` (`VolOK`, `IsLv`, `VolKids`). `Progress/Static.lean` still discharges it at `NodeOK` nodes with `nodeOK_not_volOK`, which iii-2b replaces.

## Planned
- c-2a-iii-2b: `NodeOK`/`GR` admit volatile scalar loads and assignments (`VolOK`) at every flag; progress through `Step.vol`/`volUB`; the `Step.vol` cases of preservation made real (Pres, Jumps, and the memory facts of the lowering invariant); the fixed sites made generic where they can be; progress at a concrete volatile load redex, with the progress invariant proved (the load progress part of the cstep test). The static facts (`Progress/Static.lean`), `src_ok`, `SInvGR.step` and `SInvAt.step` stay at `vol := false` for iii-2b-1, since `Typed` at `vol := true` admits volatile read-modify-writes that `NodeOK` does not admit yet.
- c-2a-iii-2b-1: `GR` admits volatile read-modify-writes, with their operand shapes (`VolRMWRedex`); progress through `Step.volRMW`/`volRMWUB`; the `volRMW` cases of preservation made real (Pres, Jumps, and the memory facts of the lowering invariant); the read-modify-write progress part of the cstep test; every pin naming iii-2b-1 removed.
- c-2a-iii-2c: fully generic preservation, and volatile load and store simulation (the `OwnAt.vload`/`vstore` heads), replacing every load/store dismissal. Includes the load simulation part of the cstep test.
- c-2a-iii-2d: a volatile scalar automatic initialisation lowers to `vstore`; volatile parameters get their entry writes. A `const volatile` initialisation is refused.
- c-2a-iii-3: volatile read-modify-write lowering simulation. Includes the read-modify-write simulation part of the cstep test.
- c-2b-ii: `Main.volsCovered` proved for volatile globals rather than from `global_noVol`.
- c-2c: set `vol := true` in `Typed.check` and admit volatile objects in `Slice.checkLocal` and the global gate, for volatile integer and pointer-object scalars and arrays of them. This one is TRUSTED.

## D1
No proof dismisses a volatile load, store or read-modify-write site by `vol := false` typing, and no "no volatile read-modify-write" premise is ever added, not even a temporary one. A site that cannot be generalised yet is pinned at `vol := false`, with a comment naming the slice that removes the pin: `-- vol := false: generalised by c-2a-iii-2 M3`, `c-2a-iii-2b-1` or `c-2a-iii-2c`.

## Before c-2c sets `vol := true`
1. No site is fixed at the flag off: `git grep -n 'generalised by c-2a-iii-' -- '*.lean'` finds nothing.
2. No volatile case of `TInvAt.cstep` is vacuous. Tests on main cover four parts, each with the progress premise `hsi` proved, not assumed: progress at a volatile load (iii-2b), progress at a volatile read-modify-write (iii-2b-1), `TInvAt.cstep` and the lowering simulation at a volatile load step (iii-2c), and at a volatile read-modify-write step (iii-3).
3. Pointers to volatile, including pointers to volatile structures and unions, stay refused, even though `sliceV?` admits them at `vol := true` (#1190 (a)).
4. `Slice.compInitStep`'s `.store` exemption is replaced (#1190 (b)).

## Known limits
- Bit-fields, `va_list` and compound literals: `Typed` refuses them at every flag, so they are refused when volatile too. Extending the access coverage to them is #1225.
- `extern volatile T a[];` (an array of unknown size): refused until its size can be taken from the linked definition (#1207).
- Thread-local volatile objects: #1213.
