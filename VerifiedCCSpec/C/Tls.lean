/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Thread storage duration (C11 6.2.4p4)

An object declared with `_Thread_local` (C23 `thread_local`, GNU
`__thread`) has thread storage duration: "Its lifetime is the entire
execution of the thread for which it is created, and its stored value is
initialized when the thread is started. There is a distinct object per
thread, and use of the declared name in an expression refers to the
object associated with the thread evaluating the expression" (6.2.4p4).

The semantics is single-threaded for now (the concurrency milestone adds
threads): every step is the main thread's, the thread that runs `main`
and every call into the units. This file fixes what a thread-local object
is in a way a multi-threaded semantics extends without changing it:

* each thread has its own instance of every thread-local object
  (`TlsMap`), a block of the memory;
* the main thread's instances are the symbols' startup blocks
  (`Linked.mainTls`): the main thread starts at program startup, so its
  instances are initialised as the static objects are, before any code
  runs (5.1.2p1, 6.7.9p10), by `InitMem`, and they are instances in the sense below
  (SemTestsTls `main_instances`);
* a thread started later gets fresh instances (`TlsInstance`,
  `Mem.threadStart`): new blocks, alive from the thread's start, each a copy of the object's
  startup block as it was at startup (the object's one definition: its
  layout and its initialiser, the image of `.tdata` and `.tbss`, not the
  current value of another thread's instance);
* a name designates the instance of the thread evaluating it
  (`Linked.resolveIn`): with the main thread's instances it is the
  symbol's block, as `Red.globalVar` resolves it (`Linked.resolveIn_main`),
  so the existing rule already gives the main thread's instance (the
  concurrency PR, milestone 10, adds the map to `Act` and makes
  `Red.globalVar` resolve with `Linked.resolveIn`, by the coordinator's
  decision on this PR; docs/C-SEMANTICS.md, *Thread-local storage*);
* an instance's lifetime ends when its thread ends (`TlsExit`, for the
  thread `Mem.threadStart` started at a time). The main
  thread ends only with the process (`exit`, or returning from `main`,
  which is calling `exit`, 5.1.2.2.3), so its instances, like the static
  objects, never die, and stay alive while the `atexit` handlers run.

The environment may not start a thread (`EnvOp.threadStart`, a contract
violation, `Mem.EnvBadOps.threadStart`). docs/C-SEMANTICS.md,
*Thread-local storage*.
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-- Symbol `s` names a thread-local object: some declaration of it is
thread-local (by `Linked.WF.tlsAgree`, then every one is). -/
def Linked.IsTls (L : Linked) (s : Sym) : Prop := ∃ d ∈ L.objDecls s, d.2.threadLocal = true

/-- Block `b` of the startup memory is that of a thread-local symbol. -/
def Linked.tlsBlock (L : Linked) (b : BlockId) : Bool :=
  match L.syms[b]? with
  | some s => (L.objDecls s).any (·.2.threadLocal)
  | none => false

/-- A thread's instances of the thread-local objects: for the startup
block `b` of a thread-local symbol, the block of this thread's instance
of it. -/
abbrev TlsMap := BlockId → Option BlockId

/-- The main thread's instances: the startup blocks themselves. -/
def Linked.mainTls (_ : Linked) : TlsMap := some

/-- The block that the global `name` designates in unit `u`, evaluated by
a thread whose instances are `inst` (6.2.4p4: "the object associated
with the thread evaluating the expression"): the instance, for a
thread-local symbol; the symbol's block, for any other. -/
def Linked.resolveIn (L : Linked) (inst : TlsMap) (u : Nat) (name : String) : Option BlockId :=
  (L.resolve u name).bind fun b => if L.tlsBlock b then inst b else some b

/-- **The main thread's instance is the symbol's block**: resolving a
name for the main thread is `Linked.resolve`, which `Red.globalVar`
uses. So in the single-threaded semantics `x` and `&x`, for a
thread-local `x`, designate the main thread's instance. -/
theorem Linked.resolveIn_main (L : Linked) (u : Nat) (name : String) :
    L.resolveIn L.mainTls u name = L.resolve u name := by
  unfold Linked.resolveIn
  cases L.resolve u name <;> simp [Linked.mainTls]

/-- `blk` is an instance, for a thread started at logical time `t`, of
the thread-local object whose startup block is `b` in the startup memory
`m₀` (6.2.4p4): a copy of that block as it was at startup, so of the
object's one definition (C17 6.9p5), whoever defines it: its size,
alignment, writability, owner and volatile bytes (`Block.volatile`), and its initial bytes (for an object a
unit defines, its initialiser or zeros, `InitBlock`, 6.7.9p10; for an
object of the environment, the bytes its definition gives, which every
thread's instance has, and the size the environment chose once for an
array declared without a length), alive from `t` on. Whether it is
shared with the environment, exposed or revealed is the starting
thread's business, as for any block; the main thread's are fixed by
`InitMem`. -/
structure TlsInstance (L : Linked) (m₀ : Mem) (b : BlockId) (t : Nat) (blk : Block) : Prop where
  tls : L.tlsBlock b = true
  image : ∃ blk₀, m₀.blocks b = some blk₀ ∧ blk.size = blk₀.size ∧ blk.align = blk₀.align ∧
    blk.kind = blk₀.kind ∧ blk.owner = blk₀.owner ∧ blk.contents = blk₀.contents ∧ blk.volatile = blk₀.volatile
  alive : blk.alive = true
  born : blk.born = t
  died : blk.died = none

/-- **A fresh instance's block** of the thread-local object `s` that a
unit defines, for a thread started at logical time `t`: as its startup
block (`InitBlock.objUnit`), of the object's size, alignment and
writability, with the volatile bytes of its definition's type
(`volRanges`, as `InitBlock.objUnit`), holding its initialiser (`initBytes`: the initial value in
every thread, 6.2.4p4, 6.7.9p10), alive from `t`, not yet revealed,
exposed or shared. `none` for a symbol that is not thread-local, and for
an object the units do not define: the environment allocates its own
objects' instances (`TlsInstance`, with the bytes it chose). -/
def Linked.tlsBlockOf (L : Linked) (s : Sym) (t : Nat) : Option Block :=
  if !(L.objDecls s).any (·.2.threadLocal) then none else
  match L.objDefs s with
  | [(u, g)] => match objSize L.target (L.comps u) g.type.ty with
    | some n => (initBytes L u g n).map fun bs =>
        { size := n, align := g.align, contents := fun i => bs.getD i .undef, alive := true, addr := none,
          exposed := false, born := t, died := none, kind := objKind g.type, owner := .unit,
          volatile := volRanges L.target (L.comps u) n g.type }
    | none => none
  | _ => none

/-- **Allocate a thread's instance** of the thread-local object `s`, as
`Mem.alloc` allocates a block (the next block), with the contents of
`Linked.tlsBlockOf`, born now (`m.clock`, never later). The clock does
not advance: a thread's start allocates all its instances in one tick
and then advances it once (`Mem.threadStart`), so every instance of one
thread is born at the thread's start, and no other block is. The main
thread's instances are the startup blocks, which `InitMem` describes by
the same `InitBlock` (SemTestsTls `main_instances`,
`allocTls_instance`). -/
def Mem.allocTls (L : Linked) (m : Mem) (s : Sym) : Option (Mem × BlockId) :=
  (L.tlsBlockOf s m.clock).map fun blk =>
    ({ (m.update m.next blk) with next := m.next + 1 }, m.next)

/-- The thread-local symbols with their startup blocks, in `L.syms`
order (`L.syms` built once, not once per symbol as `Linked.tlsBlock`
would). -/
def Linked.tlsSyms (L : Linked) : List (BlockId × Sym) :=
  L.syms.zipIdx.filterMap fun (s, b) => if (L.objDecls s).any (·.2.threadLocal) then some (b, s) else none

/-- Allocate an instance of each of the thread-local objects `bs` (each
a startup block and its symbol) that the units define
(`Mem.allocTls`), and map each startup block to its instance. An object
the environment defines gets none here: the environment allocates its
instances. -/
def Mem.startTls (L : Linked) : Mem → List (BlockId × Sym) → Mem × TlsMap
  | m, [] => (m, fun _ => none)
  | m, (b₀, s) :: bs =>
    match m.allocTls L s with
    | some (m₁, b) =>
      let r := Mem.startTls L m₁ bs
      (r.1, fun x => if x = b₀ then some b else r.2 x)
    | none => Mem.startTls L m bs

/-- **A thread's start** (6.2.4p4: "initialized when the thread is
started"), at time `t = m.clock`: the memory with its instances of the
units' thread-local objects, all born at `t` (`Mem.startTls`), the clock
then advanced once; its start time `t`, which identifies it at its end
(`TlsExit`); and its instances (`TlsMap`, for `Linked.resolveIn`). The
function a multi-threaded semantics calls at each thread's start; the
main thread starts at time 0, with the startup blocks. It covers the
units' own thread-local objects only: one the environment defines gets
no instance and no map entry here (its instances are the environment's,
in its own TLS blocks), and the concurrency milestone must add those to
the environment's contract, both at the start (the map) and at the end
(their lifetime), before the environment may start a thread. -/
def Mem.threadStart (L : Linked) (m : Mem) : Mem × Nat × TlsMap :=
  let r := Mem.startTls L m L.tlsSyms
  ({ r.1 with clock := m.clock + 1 }, m.clock, r.2)

/-- **A thread's start that the memory can hold**: `Mem.threadStart`,
when some placement of the memory with the new instances is consistent
(`Mem.Consistent`), from a memory in which no block is born at the
current time (every allocation but `Mem.allocTls` advances the clock, so
this holds unless an instance was allocated outside a thread's start). Not at time zero, the main thread's start (`InitMem` starts the clock
at one): a thread started then could not end (`TlsExit` refuses time
zero). Nor below the startup blocks (the symbols' and the string
literals', `InitMem.next`): the instances are allocated at `m.next` and
after, so none is a startup block, which `TlsExit` never ends. Nor over
a block: no block is at `m.next` or after (as `InitMem.noOther` and every
allocation keep), so `Mem.allocTls` replaces none.
The tick `m.clock` is then the new thread's alone: the blocks born at it
are exactly its instances, which is what `TlsExit` ends. Instances that
no placement can hold are an explicit restriction of the supported
domain, as for automatic objects (`AllocLocals`, "object too large to
place"): the start is not a step. As they are unrevealed, an instance
that does not fit the address space on its own (`Block.Fits`, issue
#309) is one such case. The relation a multi-threaded
semantics uses at a thread's start (giving the memory, the start time
and the instance map); `Mem.threadStart` is the computation.

The new instances are unshared and unrevealed, also for an object with
external linkage: foreign code on the new thread may name such an
object by its symbol (its instance, through the thread pointer), but
`Mem.EnvOps` reaches only shared blocks. The main thread's instances are
shared at startup (`InitMem`, `ExportReach.sym`); before the concurrency
milestone lets the environment start a thread, it must share a new
thread's instances of the exported objects the same way, at its start,
as part of the environment's contract for threads. -/
inductive ThreadStart (L : Linked) (m : Mem) : Mem → Nat → TlsMap → Prop
  | mk : 0 < m.clock → L.syms.length + L.strs.length ≤ m.next →
      (∀ b, m.next ≤ b → m.blocks b = none) →
      (∀ b blk, m.blocks b = some blk → blk.born < m.clock) →
      (∃ pl, Mem.Consistent (m.threadStart L).1 pl) →
      ThreadStart L m (m.threadStart L).1 (m.threadStart L).2.1 (m.threadStart L).2.2

/-- **The instances of an ending thread die, all at time `d`**: each of
`bs` must be alive, and is marked dead with the one death time `d`, so
the order of `bs` does not matter. -/
inductive TlsKill (d : Nat) : Mem → List BlockId → Mem → Prop
  | nil {m} : TlsKill d m [] m
  | cons {m b blk bs m'} : m.blocks b = some blk → blk.alive = true →
      TlsKill d (m.update b { blk with alive := false, died := some d }) bs m' →
      TlsKill d m (b :: bs) m'

/-- **The end of the thread started at time `t`** (6.2.4p4: an
instance's lifetime is its thread's execution; `Mem.threadStart`):
exactly its instances die. They are the units' blocks born at `t` after
startup (`L.syms.length ≤ b`, born `t`, owned by the units): a thread's
start allocates them in one tick, at `t`, and nothing else is born then,
since every other allocation advances the clock (`Mem.alloc`), so `bs`
lists them, and no other block, in any order. They die all at the one
moment the thread ends, the current time `m.clock`, and then the clock
advances once (as `Mem.free` frees one block). So a later access through
a pointer to one is undefined (6.2.4p2), every block born afterwards is
born after all of them died (`Mem.lifetimesOverlap`), and the static
objects, the environment's blocks and other threads' instances live on.
Not for the main thread (time 0), which ends only with the process.

This is a memory helper, not a thread rule: the memory does not record
which times were thread starts, so the caller (the multi-threaded
semantics, which records each thread) must apply it only to a live
thread, one that `ThreadStart` started at `t` (so that the tick `t` was
the thread's alone) and that has not ended:
at any other time it would kill whatever the units allocated then, and a
thread with no instances could end repeatedly. Instances of
thread-local objects the environment defines are not the units' blocks
(`Mem.threadStart`) and are not covered. Not used by the
single-threaded semantics. -/
inductive TlsExit (L : Linked) (t : Nat) : Mem → Mem → Prop
  | mk {m bs m'} : 0 < t →
      (∀ b, b ∈ bs ↔ L.syms.length ≤ b ∧ ∃ blk, m.blocks b = some blk ∧ blk.born = t ∧ blk.owner = .unit) →
      TlsKill m.clock m bs m' → TlsExit L t m { m' with clock := m.clock + 1 }

end VerifiedCC.C
