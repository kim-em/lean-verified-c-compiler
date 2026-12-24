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
- our `scripts/tracker/packages/nauty/rngstub.c` (`rngstub`), in place of nauty's
  `naurng.c`: its one function these units refer to, `ran_nextran` (the random
  numbers `schreier.c` draws), aborts, so the theorem covers nauty with the
  random-number generator unreachable;
- our driver `scripts/tracker/packages/nauty/canonio.c` (`canonio`).

All are built with `-DWORDSIZE=64 -DHAVE_HWLZCNT=0 -DHAVE_HWPOPCNT=0` and no `MAXN`
(so `MAXN` is 0: nauty allocates its arrays with `malloc`, `DYNALLOC1`, sized at
run time), a `setword` an `unsigned long` and a row `m = ⌈n/64⌉` of them (`words n`).
nauty refines with `refine1` when `m = 1` (n ≤ 64) and with `refine` otherwise
(its dispatch), so both are the subject.

The driver's `main` reads a graph from `stdin` with `getchar`: its number of
vertices `n`, 4 bytes low byte first, then the graph packed as nauty packs it
(`Graph.bytes`). It calls `densenauty` with `DEFAULTOPTIONS_GRAPH` and getcanon set
(no vertex invariant, `schreier` off, `tc_level` 100: the path dreadnaut's dense
mode `An` takes, except that dreadnaut turns `schreier` on), then writes with
`putchar` the canonical labelling (`Perm.bytes`) and the canonical graph
(`Graph.bytes`), frees its arrays and returns 0. It returns 1 when nauty reports an
error (`stats.errstatus` nonzero) and, writing nothing more, when a `putchar`
returns `EOF`.

**The bound.** The statement covers `1 ≤ n ≤ nMax`, with `nMax = 2^23 = 8388608`
(`words nMax = 2^17`); the driver returns 1, writing nothing, for any other `n`. It
is a bound under which a budget of the storage of one run fits below the model's
`Mem.addrBound = 2^47` (every placed block ends at or below it, `Mem.ValidAddr`), so
that the run the C theorem asks for (`Common.Realizable`) can be placed: an upper
bound for a witness that places the blocks packed, each 16-aligned, not a claim
about every placement or that a larger `n` has none. With `m = words n`, the budget
counts, each block rounded up to `malloc`'s alignment 16:
- the driver: `g` and `h`, `8·n·m` bytes each, and `lab`, `ptn`, `orbits`, `4·n` each;
- `nauty.c`'s arrays (nauty.c:355-363): `16·m + 8·m + 8·m + 3·4·n + 2·2·(n+2) + 4·(n+2)`;
- `naugraph.c`'s (`workperm`, `workset`, `bucket`, `dnwork`):
  `4·n + 8·m + 4·(n+2) + 8·1000·m`;
- `nautil.c`'s `workperm` and, as an upper bound though `schreier` is off,
  `schreier.c`'s four `int` and three `set` arrays: `5·4·n + 3·8·m`;
- at each level of the search, at most `n` of them, a `tcnode` (16 bytes) and a
  `set` of `m` words (nauty.c's `firstpathnode`, `ALLOCS(alloc_m, sizeof(set))`).

At `n = 2^23` that is 26,389,973,565,504 bytes, about `3.0002·2^43`, in 16,777,242
blocks. With the static storage at its largest `StartupClass` admits (fewer than
`2^26` objects, each in a `startStride = 2^20` slot: `2^46`) and 1 KiB of automatic
storage per search level (`2^10·(n+1)`, generous for the activations of
`firstpathnode`, `othernode` and their callees live at one level), the total is
96,767,307,678,784 bytes, about `0.69·2^47`. At `2^24` the heap budget alone is
105,556,505,264,192 bytes, about `12·2^43`, and the budget exceeds
`2^47`, which is why the bound is not larger (it does not show that no placement
exists there). The budget includes the seven `schreier.c` arrays, which no run
allocates, and bounds static storage by `StartupClass`'s limit, not this link's.
(nauty's own limits are wider: `n ≤ NAUTY_INFINITY - 2`, and `densenauty`'s `int`
work size `2*500*m`, which overflows once `m > 2147483`.)

**The world** (`worldOf G`): `putchar`, `getchar` reading `stdinOf G`, and `malloc`
and `free`, with their contracts (`Common.LibFn.contract?`); the object `stdout` is
modelled memory (`stdoutModelled`), and the start-up is the plain hosted one
(`Common.Startup.plain`): its call of `main` performs no store.
- `malloc`'s contract has memory enough: a request of a positive size returns a
  block 16-aligned, placed where the environment may place one (`Libc.malloc`,
  `Mem.EnvOps.alloc`), so the theorem reads "with memory enough". nauty's
  `alloc_error` (`fprintf` to `stderr`, then `exit`) follows only a null `malloc`
  result, and its other diagnostics (`nauty`'s checks of `m`, `n` and the dispatch
  vector, `densenauty`'s of the options) only arguments this driver never passes, so
  no execution reaches them, and `Common.CallsOK` covers only the calls an execution
  makes.
- `nauty` reads glibc's `stdout` (nauty.c:393, its fallback for a null `outfile`),
  so `stdout` is a block of the startup memory: `putchar` gets the contract that
  admits reads of it (`Libc.putcharS`), and the startup writes none of its bytes
  (`Libc.hostedTopS`). `getchar`'s contract (`Libc.getcharFrom`) asks `stdin` to be
  fully buffered, readable and to deliver `stdinOf G`'s bytes unchanged.
- The plain hosted start-up (`Common.Startup.plain`): the startup's call of `main`
  performs no store at all, not even of a byte's own
  value (`Libc.noEntryWrite`; the loader's relocations, which make the startup
  bytes, are not such stores): nauty's external objects (`dispatch_graph`, the tables
  `bit`, `bytecount` and `leftbit`, `nauty_kill_request`, `labelorg`, `multcount`,
  `filtercount`) hold their initial values when `main` starts.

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

/-- The largest number of vertices the statement covers, `2^23`: a budget of one
run's storage, an upper bound for a packed witness placement, at most `0.69·2^47`
bytes with the static storage at its largest, fits under `Mem.addrBound` (the
module docstring's *The bound*). -/
def nMax : Nat := 2 ^ 23

/-- **The input of the run on `G`**: `n` as 4 bytes, low byte first, then `G`
packed as nauty packs it. -/
def stdinOf {n : Nat} (G : Graph n) : List (BitVec 8) :=
  le32 (BitVec.ofNat 32 n) ++ G.bytes

/-- **The world of the run on `G`**: `putchar`, `getchar` reading `stdinOf G`,
`malloc` and `free`; `stdout` modelled; started at `int main(void)` under the
plain hosted start-up (`Common.Startup.plain`: no store to the program's objects
before it). -/
def worldOf {n : Nat} (G : Graph n) : Common.World :=
  { libc := [.putchar, .getchar, .malloc, .free], stdin := some (stdinOf G), stdoutModelled := true,
    startup := .plain }

/-- **The output for the labelling `σ` and the canonical graph `C`**: `σ`'s bytes
and then `C`'s, as the characters `Common.written` reads off the trace. -/
def outOf {n : Nat} (σ : Perm n) (C : Graph n) : List Char :=
  (σ.bytes ++ C.bytes).map fun b => Char.ofNat b.toNat

/-- The units, in link order (the general row's `NAMESPACE.General.units`). -/
def General.units : List LeanCFrontend.Ast.Program := [nauty, nautil, naugraph, schreier, rngstub, canonio]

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
