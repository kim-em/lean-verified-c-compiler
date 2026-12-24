/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.Graphs
import TrackerTheorems.Statements

/-!
# nauty's canonical labelling decides isomorphism (TRUSTED; not proved)

**The subject.** The units of the tracker's `nauty-canonio` row, in link order:
- nauty 2.9.3's `nauty.c`, `nautil.c`, `naugraph.c` and `schreier.c`;
- our `scripts/tracker/packages/nauty/lvccrng.c` (`lvccrng`), the random numbers
  `schreier.c` draws, in place of nauty's `naurng.c`;
- our driver `scripts/tracker/packages/nauty/canonio.c` (`canonio`).

All are built with `-DWORDSIZE=64 -DHAVE_HWLZCNT=0 -DHAVE_HWPOPCNT=0` and no `MAXN`
(so `MAXN` is 0: nauty allocates its arrays with `malloc`, `DYNALLOC1`, for any
`n`), a `setword` an `unsigned long` and a row `m = ⌈n/64⌉` of them (`words n`).
nauty refines with `refine1` when `m = 1` (n ≤ 64) and with `refine` otherwise
(its dispatch), so both are the subject.

The driver's `main` reads a graph from `stdin` with `getchar`: its number of
vertices `n`, 4 bytes low byte first, then the graph packed as nauty packs it
(`Graph.bytes`). It calls `densenauty` with `DEFAULTOPTIONS_GRAPH` and getcanon set
(no vertex invariant, `schreier` off, `tc_level` 100: the path dreadnaut's dense
mode `An` takes, except that dreadnaut turns `schreier` on), then writes with
`putchar` the canonical labelling (`Perm.bytes`) and the canonical graph
(`Graph.bytes`), frees its arrays and returns 0.

**The bound.** nauty itself takes `n ≤ NAUTY_INFINITY - 2` (2·10^9). `densenauty`
passes `2*500*m` as an `int` work size, which overflows (undefined behaviour) once
`m > ⌊(2^31 - 1)/1000⌋ = 2147483`. So the statement covers `1 ≤ n ≤ nMax`, with
`nMax = 64 · 2147483 = 137438912`; the driver returns 1 for any other `n`.

At such sizes the arrays are far larger than any real machine's memory: at
`n = nMax` the graph alone is `8 · n · words n` bytes, about 2.4·10^15, beyond
x86-64's 2^47-byte address space. The theorem's realizability (`Common.Realizable`,
a conjunct of the C theorem) rests there on the model, whose placements range over
64-bit addresses, and on `malloc`'s contract, which has memory enough
(`Libc.malloc`: a request of a positive size returns a block). So for large `n` the
statement says what nauty computes with memory enough, not that a real run gets it.

**The world** (`worldOf G`): `putchar`, `getchar` reading `stdinOf G`, and `malloc`
and `free`, with their contracts (`Common.LibFn.contract?`). `malloc`'s contract
has memory enough: a request of a positive size returns a block (`Libc.malloc`), so
the theorem reads "with memory enough". nauty's `alloc_error` (`fprintf` to
`stderr`, then `exit`) follows only a null `malloc` result, so no execution reaches
it, and `Common.CallsOK` covers only the calls an execution makes.

**The statement.** Some function `canon` from graphs to graphs, and some function
`labOf` from graphs to permutations, satisfy three things:
- equal canonical graphs means isomorphic graphs: `canon G = canon H ↔ Iso G H`;
- each canonical graph is its graph relabelled by its labelling:
  `canon G = G.relabel (labOf G)`;
- for every graph `G` of 1 to `nMax` vertices, the C theorem of the program run on
  `stdinOf G` holds, with the fact that the bytes it writes are `labOf G` and then
  `canon G` (`outOf`).

The C theorem (`Common.CSpecOf`) includes that some execution returns with no
failed call (`Common.Realizable`), and every behaviour `Says` the fact, which for a
returned execution is the whole output. So `canon` and `labOf` are forced to be
what the C computes, and the `∃` is not vacuous. The first conjunct is Kim's:
nauty's canonical graphs are equal exactly for isomorphic graphs. The second is the
"possibly also": the labelling nauty returns takes the graph to its canonical
graph, which the first alone does not give.
-/

namespace TrackerTheorems.NautyCanonIO

open TrackerTheorems.Graphs

/-- The largest number of vertices the statement covers: `64 · ⌊(2^31 - 1)/1000⌋`,
the last `n` whose `densenauty` work size `2*500*m` fits an `int`. -/
def nMax : Nat := 64 * 2147483

/-- **The input of the run on `G`**: `n` as 4 bytes, low byte first, then `G`
packed as nauty packs it. -/
def stdinOf {n : Nat} (G : Graph n) : List (BitVec 8) :=
  le32 (BitVec.ofNat 32 n) ++ G.bytes

/-- **The world of the run on `G`**: `putchar`, `getchar` reading `stdinOf G`,
`malloc` and `free`; started at `int main(void)`. -/
def worldOf {n : Nat} (G : Graph n) : Common.World :=
  { libc := [.putchar, .getchar, .malloc, .free], stdin := some (stdinOf G) }

/-- **The output for the labelling `σ` and the canonical graph `C`**: `σ`'s bytes
and then `C`'s, as the characters `Common.written` reads off the trace. -/
def outOf {n : Nat} (σ : Perm n) (C : Graph n) : List Char :=
  (σ.bytes ++ C.bytes).map fun b => Char.ofNat b.toNat

/-- The units, in link order (the general row's `NAMESPACE.General.units`). -/
def General.units : List LeanCFrontend.Ast.Program := [nauty, nautil, naugraph, schreier, lvccrng, canonio]

/-- **nauty's canonical labelling decides isomorphism** (C theorem, unproved).
Some `canon` and `labOf` satisfy three things:
- isomorphic graphs, and only isomorphic graphs, have equal canonical graphs;
- the canonical graph of `G` is `G` relabelled by `labOf G`;
- for every graph `G` of 1 to `nMax` vertices, the C theorem of the program run on
  `stdinOf G` holds, with the fact that it writes `labOf G` and then `canon G`. -/
def CanonStatement : Prop :=
  ∃ (canon : (n : Nat) → Graph n → Graph n) (labOf : (n : Nat) → Graph n → Perm n),
    (∀ (n : Nat) (G H : Graph n), canon n G = canon n H ↔ Iso G H) ∧
    (∀ (n : Nat) (G : Graph n), canon n G = G.relabel (labOf n G)) ∧
    ∀ (n : Nat), 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      Common.CSpecOf General.units (worldOf G) (Common.Says (worldOf G) (· = outOf (labOf n G) (canon n G)))

/-- **The machine-code corollary** (unproved): `CanonStatement` with
`Common.MachineSpecOf` beside `Common.CSpecOf`, under the same `canon` and `labOf`,
so the C and the machine code write the same canonical form. -/
def CanonMachineStatement : Prop :=
  ∃ (canon : (n : Nat) → Graph n → Graph n) (labOf : (n : Nat) → Graph n → Perm n),
    (∀ (n : Nat) (G H : Graph n), canon n G = canon n H ↔ Iso G H) ∧
    (∀ (n : Nat) (G : Graph n), canon n G = G.relabel (labOf n G)) ∧
    ∀ (n : Nat), 1 ≤ n → n ≤ nMax → ∀ G : Graph n,
      Common.CSpecOf General.units (worldOf G) (Common.Says (worldOf G) (· = outOf (labOf n G) (canon n G))) ∧
        Common.MachineSpecOf General.units (worldOf G) (Common.Says (worldOf G) (· = outOf (labOf n G) (canon n G)))

end TrackerTheorems.NautyCanonIO
