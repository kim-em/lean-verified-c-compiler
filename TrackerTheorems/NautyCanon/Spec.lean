/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanon.Program
import TrackerTheorems.NautyCanon.World
import TrackerTheorems.Statements

/-!
# nauty-canon16: nauty tells the rook's graph from the Shrikhande graph, in C and in machine code

The tracker's `nauty-canon16` (docs/TRACKER.md, *Packages*) runs on its units'
target, x86-64 Linux. Its units, in link order (`theoremrows.units_recipe`):
- nauty 2.9.3's `nauty.c`, `nautil.c`, `naugraph.c` and `schreier.c`
  (`nauty`, `nautil`, `naugraph`, `schreier`);
- our `scripts/tracker/packages/nauty/rngstub.c` (`rngstub`), in place of nauty's
  `naurng.c`: its one function these units refer to, `ran_nextran` (the random
  numbers `schreier.c` draws), aborts, so the theorem covers nauty with the
  random-number generator unreachable;
- our driver `scripts/tracker/packages/nauty/canon16.c` (`canon16`).

All are built with `-DWORDSIZE=64 -DHAVE_HWLZCNT=0 -DHAVE_HWPOPCNT=0` and no
`MAXN` (so `MAXN` is 0): nauty allocates its arrays with `malloc`, sized at run
time, a `setword` is an `unsigned long`, a row is `⌈n/64⌉` of them, and bit
counts use nauty's tables. `TrackerTheorems/NautyCanon/Program.lean` records them.

The driver computes nauty's dense canonical labelling (`densenauty`, with getcanon
and otherwise default options) of two graphs, both strongly regular with
parameters (16, 6, 2, 2):
- the 4 × 4 rook's graph;
- the Shrikhande graph.

It compares the two canonical graphs word by word. It prints, with `putchar`,
`identical` or `different` and a newline, and returns 0 (1, printing nothing, if
nauty reports an error: `stats.errstatus` nonzero).

Its sample theorems state one fact about the bytes it writes to `stdout`
(`Common.written`): **line 0 is `different`**. The two graphs are not isomorphic:
the rook's graph has a 4-clique (a row), and the Shrikhande graph has none. Every
canonical graph nauty returns is its input relabelled by the labelling it returns,
so non-isomorphic graphs get different canonical graphs.

The world is `world` (`TrackerTheorems/NautyCanon/World.lean`): `putchar` and
`malloc`, no `stdin`, `stdout` modelled, started at `main` under the plain hosted
start-up (`Common.Startup.plain`: no store to the program's objects before it).

* **The C theorem** (`CSpec`): for every option record of the units under the C17
  profile (`Common.UnitOpts`), the link is well formed, the world fits it, and the
  fact is not vacuous (`Common.Realizable`). For every image area, and from every
  initial state of the open semantics with `main` at its address, no execution has
  undefined behaviour, every library call is one of the world's, and every
  behaviour `Says` that line 0 is `different` (`Common.Piece`).
* **The machine-code corollary** (`MachineSpec`): for every link of the objects
  `Compile.compileObj` makes of the units, from every loaded state, some initial
  state of the source matches the image and calls only the world's functions, and
  through the boundary relation every behaviour of the machine is one of:
  - a source behaviour with that property;
  - an extension of a prefix after which the environment broke its contract;
  - a stack-exhaustion fault after a prefix of one.
-/

namespace TrackerTheorems.NautyCanon

/-- **The C theorem's statement**: the link of nauty's units and the driver is well
formed, the world `world` fits it, and some execution returns with no failed call.
From every initial state the program has no undefined behaviour, calls only the
world's functions, and line 0 of the bytes it writes is `different`, as far as the
program gets (`Common.Says`). -/
def CSpec : Prop :=
  Common.CSpecOf [nauty, nautil, naugraph, schreier, rngstub, canon16] world
    (Common.Says world (Common.Piece '\n' 0 "different"))

/-- **The machine-code corollary's statement**: for every link of the units compiled
under the C17 profile, from a loaded state and with an image area covering its
footprint, some initial state of the source matches the image and calls only the
world's functions, and each behaviour of the machine is a source behaviour that
`Common.Says` line 0 is `different`, an extension of a prefix of one after which the
environment broke its contract, or a stack-exhaustion fault after a prefix of one
(`Common.MachineSpecOf`). -/
def MachineSpec : Prop :=
  Common.MachineSpecOf [nauty, nautil, naugraph, schreier, rngstub, canon16] world
    (Common.Says world (Common.Piece '\n' 0 "different"))

end TrackerTheorems.NautyCanon
