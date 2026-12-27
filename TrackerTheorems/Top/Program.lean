/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Plan
import TrackerTheorems.Top.StartMem
import TrackerTheorems.Top.Startup
import TrackerTheorems.Top.Transfer
import Main.PinConsistent
import VerifiedCC.C.RevealSharedFacts

/-!
# The full description of a whole program, from its facts

For a whole program whose units are `units`, started at `int main(void)`
in a world `W`, with a plan of its run `R` (`Plan W`,
`TrackerTheorems/Top/Plan.lean`), the full descriptions
`c_run : CSpecOf units W R.Tgt` and `machine_run : MachineSpecOf units W
R.Tgt` (`TrackerTheorems/Top/World.lean`) follow from the program's
facts (`GFacts`), for every choice of options (`UnitOpts`):
* its link: the world fits it (`WorldFits`, which gives `main`'s
  signature), `main`'s definition in unit `mainUnit` and its symbol's
  (`mainDef`, `mainDefs`), `main` not `_Noreturn` and its parameters not
  volatile, the startup defined (`StartupOK`), the link well formed
  (`C.Linked.WF`), and the number of startup blocks of its symbols and
  string literals; the world's library calls need nothing more of their
  call sites (`clauses`: `callClause` is `True` for the world's
  functions, as for `putchar`, `getchar`, `malloc` and `free`);
* its startup memory: a startup memory with recorded comparisons that
  name only those blocks is one the proofs start from
  (`GBase.memOK_start`), and the environment's operations before the
  call in, which read nothing, store nothing to `stdout`'s bytes in a
  world that has them (`NoStdoutWrite`, as `Libc.hostedTopS` asks) and,
  under the plain hosted start-up, `Startup.plain`, store nothing, leave a memory with `main`'s
  precondition (`GBase.start`), given the world's symbols at their
  addresses (`SymsAt`); for a program that may expose a block
  (`Common.Exposes`), `GBase.start` also has the startup's `Headroom`
  and an entry that allocates nothing (`Libc.NoAllocs`), and the machine
  proof gets the headroom by counting (`imageStart_headroom`);
* `main`'s proof, in the derivations' environment `E` (the world's
  contracts, with the top-level caller `Libc.hostedTop`, `E_eq`): from its
  entry after the call in, with that precondition, every execution
  reaches its return of a value with the plan's `Body` at the value's
  status, through states whose traces have the plan's `Mid` and whose
  memories keep `stdout`'s bytes (`SkOf`), or waits as
  the program allows (`Wt`, pending in a call of a function of
  `W.libc`, `CallW`);
* one execution, with the symbols at their grid addresses (`gridSyms`)
  and an image area that excludes no address, from `main`'s entry on
  `startMem` to a return of `main`, with no failed output call
  (`GFacts.exec`, `ExecOK`). These are the facts `GBase` and `exec`;
  `GBase.exec_of_respond` (`TrackerTheorems/Top/Realize.lean`) builds
  `exec` from `main`'s derivation and a response at each of its waiting
  states along a path the row chooses (a path property `Z` kept by
  every program step).

With the environment in control and nothing pending, its only steps
(`step_top`) break its contract, call in at `main`'s address (`syms
"main"`, which `SymsAt` ties to `main`'s block: the callee is `main`'s
definition, `callIn_target`, since no other live block has that address
in a consistent placement), or, once `main` has returned, respond with
`.exit` carrying `main`'s value. `main`'s derivation does not wait at the
top level, so it is one in the world's environment too (`Reach.tl`). So
every execution from a startup memory calls `main`, which runs as the
plan says, returns a status to the environment (`reach_ret`), and ends
with the `.exit` response of that status (`reach_returned`), unless the environment breaks its
contract, stops at the top level, or idles in a pending call
(`reach_init`); the behaviours are classified by `Plan.beh`. The plan's
invariant names only calls of the world's functions, and the states keep
`stdout`'s bytes, so every external call an execution reaches is the
world's, and every step meets `StepClause` (`callsOK_of_reach`). One
execution calls `main` in and returns with no failed output call
(`realizable`, `TrackerTheorems/Top/Realize.lean`). `machine_run` is from
`Main.compile_safe` and `reach_init` from the image's start, whose
memory places each symbol's block at the link's address of its label
(`symsAt_of_imageStart`).

The `putchar` rows' facts (`Facts`, `TrackerTheorems/Top/Full.lean`) are
the world `{}`'s, with the plan `Plan.writes`.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-- Options for one unit are one option record of the C17 profile. -/
theorem unitOpts_one {os : List Compile.Opts} {p : Ast.Program} (h : UnitOpts os [p]) :
    ∃ o, os = [o] ∧ o.profile = C.Profile.ofStd .c17 := by
  obtain ⟨hl, hp, -⟩ := h
  match os, hl with
  | [o], _ => exact ⟨o, rfl, hp o (by simp)⟩

theorem unitOpts_single (o : Compile.Opts) (p : Ast.Program) (ho : o.profile = C.Profile.ofStd .c17) :
    UnitOpts [o] [p] :=
  ⟨rfl, by simpa using ho, by simp⟩

/-- **A fact of a single-unit row, for every choice of options**: from
one stated for each option record of the C17 profile. A row's `Facts`
fields over `os` are this of its facts over `linkOf [p] [o]`. -/
theorem forOne {p : Ast.Program} {P : List Compile.Opts → Prop} (h : ∀ o, o.profile = C.Profile.ofStd .c17 → P [o]) :
    ∀ os, UnitOpts os [p] → P os := fun _ ho => by
  obtain ⟨o, rfl, hp⟩ := unitOpts_one ho
  exact h o hp

/-! ### `stdout`'s bytes -/

/-- **`stdout`'s bytes as at startup**: every block of `m` at the address
`so` is a block of the startup memory `ms` at `so`, and every block of
`ms` at `so` is below `m`'s next block id and keeps, in `m`, its first
eight bytes (a `FILE *`). -/
def StdoutSame (so : Nat) (ms m : Mem) : Prop :=
  (∀ b blk, m.blocks b = some blk → blk.addr = some so → ∃ blk₀, ms.blocks b = some blk₀ ∧ blk₀.addr = some so) ∧
  (∀ b blk₀ blk, ms.blocks b = some blk₀ → blk₀.addr = some so → m.blocks b = some blk →
    ∀ i, i < 8 → blk.contents i = blk₀.contents i) ∧
  ∀ b blk₀, ms.blocks b = some blk₀ → blk₀.addr = some so → b < m.next

/-- **The states' condition for `StepClause`**: in a world with `fputs`
or with `stdout` modelled, the state's memory keeps `stdout`'s bytes as
in the startup memory `ms` (`StdoutSame`, at `syms "stdout"`). -/
def SkOf (W : World) (syms : String → Nat) (ms : Mem) (s : State) : Prop :=
  (LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true) → ∀ m, stateMem s = some m → StdoutSame (syms "stdout") ms m

/-- In a world with neither `fputs` nor `stdout` modelled, every state
has `SkOf`. -/
theorem skOf_of_not {W : World} (h : ¬ (LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true)) (syms : String → Nat)
    (ms : Mem) (s : State) : SkOf W syms ms s := fun h' => absurd h' h

/-- **A step between two states with `SkOf` meets `StepClause`.** -/
theorem stepClause_of_skOf {W : World} {S : Linked} {syms : String → Nat} {ms : Mem} {c c' : State × List Event}
    {l : Option Event} (h : SkOf W syms ms c.1) (h' : SkOf W syms ms c'.1) : StepClause W S syms c l c' := by
  intro hw m m' hm hm' b blk hb ha blk' hb' i hi
  obtain ⟨h₁, h₂, -⟩ := h hw m hm
  obtain ⟨-, h₂', -⟩ := h' hw m' hm'
  obtain ⟨blk₀, hb₀, ha₀⟩ := h₁ b blk hb ha
  exact .inl ((h₂' b blk₀ blk' hb₀ ha₀ hb' i hi).trans (h₂ b blk₀ blk hb₀ ha₀ hb i hi).symm)

/-- **A memory whose blocks are new and unrevealed, or old with their
addresses, keeps `StdoutSame`** if the blocks of the startup memory at
`so` keep their contents and the next block id does not decrease. -/
theorem stdoutSame_kept {so : Nat} {ms m m' : Mem} (h : StdoutSame so ms m) (hn : m.next ≤ m'.next)
    (hk : ∀ b blk', m'.blocks b = some blk' →
      (blk'.addr = none ∧ ¬ ∃ blk₀, ms.blocks b = some blk₀ ∧ blk₀.addr = some so) ∨
        ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr ∧
          ((∃ blk₀, ms.blocks b = some blk₀ ∧ blk₀.addr = some so) → blk'.contents = blk.contents)) :
    StdoutSame so ms m' := by
  refine ⟨fun b blk' hb' ha' => ?_, fun b blk₀ blk' hb₀ ha₀ hb' i hi => ?_,
    fun b blk₀ hb₀ ha₀ => Nat.lt_of_lt_of_le (h.2.2 b blk₀ hb₀ ha₀) hn⟩
  · rcases hk b blk' hb' with ⟨hn, -⟩ | ⟨blk, hb, hae, -⟩
    · rw [hn] at ha'; cases ha'
    · exact h.1 b blk hb (hae ▸ ha')
  · rcases hk b blk' hb' with ⟨-, hn⟩ | ⟨blk, hb, -, hc⟩
    · exact absurd ⟨blk₀, hb₀, ha₀⟩ hn
    · rw [hc ⟨blk₀, hb₀, ha₀⟩]; exact h.2.1 b blk₀ blk hb₀ ha₀ hb i hi

/-- **A memory keeps `StdoutSame` if the blocks at `so`, and the
startup blocks at `so`, are old blocks with their address and their
first eight bytes** (`hk`), and the next block id does not decrease. It
asks nothing of any other block: one new, revealed, freed or written
elsewhere. -/
theorem stdoutSame_of_stdout {so : Nat} {ms m m' : Mem} (h : StdoutSame so ms m) (hn : m.next ≤ m'.next)
    (hk : ∀ b blk', m'.blocks b = some blk' →
      (blk'.addr = some so ∨ ∃ blk₀, ms.blocks b = some blk₀ ∧ blk₀.addr = some so) →
        ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr ∧ ∀ i, i < 8 → blk'.contents i = blk.contents i) :
    StdoutSame so ms m' := by
  refine ⟨fun b blk' hb' ha' => ?_, fun b blk₀ blk' hb₀ ha₀ hb' i hi => ?_,
    fun b blk₀ hb₀ ha₀ => Nat.lt_of_lt_of_le (h.2.2 b blk₀ hb₀ ha₀) hn⟩
  · obtain ⟨blk, hb, hae, -⟩ := hk b blk' hb' (.inl ha')
    exact h.1 b blk hb (hae ▸ ha')
  · obtain ⟨blk, hb, -, hc⟩ := hk b blk' hb' (.inr ⟨blk₀, hb₀, ha₀⟩)
    rw [hc i hi]; exact h.2.1 b blk₀ blk hb₀ ha₀ hb i hi

/-- **A memory keeps `StdoutSame` if the startup blocks at `so` are as
they were** (`heq`, as a frame that keeps them gives), every block at
`so` was there before (`hat`: a new or newly revealed block is placed
elsewhere), and the next block id does not decrease. -/
theorem stdoutSame_of_eq {so : Nat} {ms m m' : Mem} (h : StdoutSame so ms m) (hn : m.next ≤ m'.next)
    (heq : ∀ b blk₀, ms.blocks b = some blk₀ → blk₀.addr = some so → m'.blocks b = m.blocks b)
    (hat : ∀ b blk', m'.blocks b = some blk' → blk'.addr = some so →
      ∃ blk, m.blocks b = some blk ∧ blk.addr = some so) :
    StdoutSame so ms m' := by
  refine stdoutSame_of_stdout h hn fun b blk' hb' hor => ?_
  have hs : ∃ blk₀, ms.blocks b = some blk₀ ∧ blk₀.addr = some so := by
    rcases hor with ha | hs
    · obtain ⟨blk, hb, ha₁⟩ := hat b blk' hb' ha
      exact h.1 b blk hb ha₁
    · exact hs
  obtain ⟨blk₀, hb₀, ha₀⟩ := hs
  rw [heq b blk₀ hb₀ ha₀] at hb'
  exact ⟨blk', hb', rfl, fun _ _ => rfl⟩

/-- The startup memory, whose blocks are below its next block id, keeps
its own `stdout`'s bytes. -/
theorem stdoutSame_refl (so : Nat) {ms : Mem} (hn : ∀ b blk, ms.blocks b = some blk → b < ms.next) :
    StdoutSame so ms ms :=
  ⟨fun _ blk hb ha => ⟨blk, hb, ha⟩, fun _ _ _ hb₀ _ hb _ _ => by rw [hb₀] at hb; cases hb; rfl,
    fun b blk hb _ => hn b blk hb⟩

theorem free_blocks {m : Mem} {b b' : BlockId} {blk blk' : Block} (h : (m.free b blk).blocks b' = some blk')
    (hb : m.blocks b = some blk) : ∃ blk'', m.blocks b' = some blk'' ∧ blk'.addr = blk''.addr ∧ blk'.contents = blk''.contents := by
  by_cases he : b' = b
  · subst he
    simp only [Mem.free, Mem.update, ↓reduceIte, Option.some.injEq] at h
    exact ⟨blk, hb, by rw [← h], by rw [← h]⟩
  · simp only [Mem.free, Mem.update, he, ↓reduceIte] at h
    exact ⟨blk', h, rfl, rfl⟩

/-- Ending the lifetimes of blocks keeps every block's address and contents. -/
theorem freeAll_blocks : ∀ {m : Mem} {bs : List BlockId} {b : BlockId} {blk' : Block}, (m.freeAll bs).blocks b = some blk' →
    ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr ∧ blk'.contents = blk.contents
  | m, [], _, blk', h => ⟨blk', h, rfl, rfl⟩
  | m, b₀ :: bs, b, blk', h => by
    simp only [Mem.freeAll] at h
    split at h
    · rename_i blk₀ hb₀
      obtain ⟨blk₁, h₁, ha₁, hc₁⟩ := freeAll_blocks h
      obtain ⟨blk₂, h₂, ha₂, hc₂⟩ := free_blocks h₁ hb₀
      exact ⟨blk₂, h₂, ha₁.trans ha₂, hc₁.trans hc₂⟩
    · exact freeAll_blocks h

/-- Ending the lifetimes of blocks keeps the next block id. -/
theorem freeAll_next : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).next = m.next
  | m, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [freeAll_next]; rfl
    · exact freeAll_next m bs

theorem stdoutSame_freeAll {so : Nat} {ms m : Mem} (h : StdoutSame so ms m) (bs : List BlockId) :
    StdoutSame so ms (m.freeAll bs).recordRet :=
  stdoutSame_kept h (by simp [freeAll_next]) fun _ _ hb' => by
    obtain ⟨blk, hb, ha, hc⟩ := freeAll_blocks (m := m) (bs := bs) hb'
    exact .inr ⟨blk, hb, ha, fun _ => hc⟩

/-! ### The property kept along the path of `realizable` -/

/-- An event that is neither a response nor a call out. -/
def Plain (ev : Event) : Prop := (∀ r ops, ev ≠ .extRet r ops) ∧ ∀ f args sp, ev ≠ .extCall f args sp

/-- The pending events of a state (`State.emit`), at every depth, are
plain. -/
def EmitOK : State → Prop
  | .emit evs t => (∀ ev ∈ evs, Plain ev) ∧ EmitOK t
  | _ => True

/-- No output call of the trace failed, and every call out's witness is `0`. -/
def TrOK (tr : List Event) : Prop := ¬ OutFailed tr ∧ ∀ f args sp, Event.extCall f args sp ∈ tr → sp = 0

/-- **The property kept along the path of `realizable`**: no output call
of the trace failed, every call out's witness is `0` (`TrOK`), and the
pending events are plain. -/
def Good (c : State × List Event) : Prop := TrOK c.2 ∧ EmitOK c.1

/-! ### The facts -/

/-- The startup grid address of the symbol `⟨none, s⟩`, if the link has
it (`0` otherwise): the symbol addresses of the execution of
`realizable` (`TrackerTheorems/Top/Realize.lean`). -/
noncomputable def gridSyms (S : Linked) (s : String) : Nat :=
  open Classical in if h : ∃ b : Nat, S.syms[b]? = some ⟨none, s⟩ then gridAddr (Classical.choose h) else 0

/-- The stores of the operations `ops` miss `stdout`'s bytes, in a world
with `fputs` or with `stdout` modelled (as `Libc.hostedTopS` asks of a
call in). -/
def NoStdoutWrite (W : World) (so : Nat) (ops : List EnvOp) : Prop :=
  (LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true) → ∀ a v, EnvOp.write a v ∈ ops → ¬ Libc.StdoutRange so a

/-- **The execution of `realizable`**, in the link `L` of the world `W`
with `main`'s definition `mainDecl`, `mainBody` in unit `mainUnit`: the
symbols at their grid addresses (`gridSyms`), the image area empty;
from `main`'s entry on `startMem` after the call in at `main`'s address
with no operations and the stack bounds `0`, an execution reaches a
return of `main` (an activation of `main`, no result object, a memory
sound once its scopes end) with no failed output call and every call
out's witness `0` (`TrOK`). -/
def ExecOK (L : Linked) (W : World) (mainUnit : Nat) (mainDecl : FunctionDecl) (mainBody : FunctionBody) : Prop :=
  ∃ (evs : List Event) (v : Int) (m : Mem) (k : Cont) (a : Act),
    Star (openLTS L (envOf W L (gridSyms L) fun _ => False))
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start mainUnit mainDecl mainBody) [] (startMem L),
        [.callIn (gridSyms L "main") [] [] 0 0]) evs
      (.ret (.int v) k a [] m, [.callIn (gridSyms L "main") [] [] 0 0] ++ evs) ∧
    a.fn = mainDecl ∧ a.resDest = none ∧ MemOK (m.freeAll k.scopes) ∧
      TrOK ([.callIn (gridSyms L "main") [] [] 0 0] ++ evs)

/-- **The facts of a whole program in the world `W`, with the plan `R`,
but the execution of `realizable`** (module documentation): those the
derivations of every execution read. -/
structure GBase (units : List Ast.Program) (W : World) (R : Plan W) where
  /-- The unit that defines `main`. -/
  mainUnit : Nat
  /-- `main`'s declaration. -/
  mainDecl : FunctionDecl
  /-- `main`'s body. -/
  mainBody : FunctionBody
  /-- The number of the startup blocks of the symbols and string literals. -/
  blocks : Nat
  blocks_eq : ∀ os, UnitOpts os units → (linkOf units os).syms.length + (linkOf units os).strs.length = blocks
  /-- The world fits the link (proved by `decide`). -/
  worldFits : ∀ os, UnitOpts os units → WorldFits (linkOf units os) W
  /-- The world's library calls ask nothing more of their call sites. -/
  clauses : ∀ os, UnitOpts os units → ∀ syms fn, fn ∈ W.libc → ∀ cs, fn.callClause W (linkOf units os) syms cs
  mainDef : ∀ os, UnitOpts os units → (linkOf units os).funDefIn mainUnit "main" = some (mainDecl, mainBody)
  mainDefs : ∀ os, UnitOpts os units → (linkOf units os).funDefs ⟨none, "main"⟩ = [(mainUnit, mainDecl, mainBody)]
  vol : hasVolParam mainBody = false
  noreturn : ∀ os, UnitOpts os units → ¬ (linkOf units os).NoreturnFn mainDecl
  startupOK : ∀ os, UnitOpts os units → ∀ m, StartupOK (linkOf units os) m
  wf : ∀ os, UnitOpts os units → (linkOf units os).WF
  /-- The units have no common definition (proved by `decide`), so the
  source the link resolves (`srcAt`) is `linkOf` for any foreign
  components (`srcAt_eq_srcOf`). -/
  noCommon : ∀ P ∈ units, ∀ g ∈ P.globals.toList, g.isCommonDef = false
  /-- A startup memory, with recorded comparisons `cs` that name only the
  startup blocks of the symbols and string literals and leave a
  placement, is one the proofs start from. -/
  memOK_start : ∀ os, UnitOpts os units → ∀ {m : Mem} {cs : List PlaceCon}, InitMem (linkOf units os) m →
    (∀ c ∈ cs, PtrBelow blocks c.p ∧ PtrBelow blocks c.q) → ConsNoAmb cs →
      (∃ pl, Consistent { m with constraints := cs } pl) → MemOK { m with constraints := cs }
  /-- The environment of the derivations, with the symbol addresses `syms`
  and the image area `A`. -/
  E : List Compile.Opts → (String → Nat) → (Nat → Prop) → EnvSpec
  /-- It has the world's contracts, and the top-level caller `hostedTop`. -/
  E_eq : ∀ os, UnitOpts os units → ∀ syms A, E os syms A =
    envWith (envOf W (linkOf units os) syms A).contract (envOf W (linkOf units os) syms A).asm A Libc.hostedTop
  /-- `main`'s precondition on the memory at its entry, for the startup
  memory `ms`. -/
  Pre : List Compile.Opts → (String → Nat) → (Nat → Prop) → Mem → Mem → Prop
  /-- **The memory at `main`'s entry**: the environment's operations on
  a startup memory, with the world's symbols at `syms`, which read
  nothing, store nothing to `stdout`'s bytes in a world that has them
  (`NoStdoutWrite`), and store nothing at all under the plain hosted
  start-up, leave one with `main`'s precondition. For a program that may expose a block
  (`Exposes`), the startup leaves room for its exposures (`Headroom`) and
  the operations allocate nothing (`Libc.NoAllocs`; section 3.5). -/
  start : ∀ os, UnitOpts os units → ∀ syms A {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem},
    InitMem (linkOf units os) m → SymsAt (linkOf units os) W (.wait [] { m with constraints := cs }, []) syms →
      (Exposes (linkOf units os) = true → Headroom { m with constraints := cs } ∧ Libc.NoAllocs ops) →
      (W.startup = .plain → Libc.NoWrites ops) → NoStdoutWrite W (syms "stdout") ops →
      MemOK { m with constraints := cs } →
      Mem.EnvOps A { m with constraints := cs } ops m₁ → Libc.NoReads ops → Pre os syms A { m with constraints := cs } m₁
  /-- The waiting states of `main`'s derivation. -/
  Wt : List Compile.Opts → (String → Nat) → (Nat → Prop) → State × List Event → Prop
  /-- They are pending in a call of a function of `W.libc`. -/
  wt_callW : ∀ os, UnitOpts os units → ∀ syms A c, Wt os syms A c → CallW W c
  /-- **`main`'s proof**, in the derivations' environment: from its
  entry after the call in (the trace so far), with its precondition,
  every execution reaches its return of some `v` with the plan's `Body`
  at the status `v` has as an `int` (the continuation, with any
  activation of `main`, a memory sound once its scopes end, and
  `stdout`'s bytes kept), through states whose traces have the plan's
  `Mid` (the fourth premise) and that keep `stdout`'s bytes (`SkOf`, for
  the startup memory `ms`), or waits as allowed (`Wt`). -/
  main : ∀ os, UnitOpts os units → ∀ syms A {ms m₀ : Mem} {f : Nat} {ops : List EnvOp} {lo top : Nat}
    {P : List Event → Prop} {Wd Q : State × List Event → Prop},
    Pre os syms A ms m₀ → MemOK m₀ → (∀ c, Wt os syms A c → Wd c) →
    (∀ p, R.Mid p → P (.callIn f [] ops lo top :: p)) →
    (∀ evs (v : Int) m k (a : Act), R.Body evs (BitVec.ofInt 32 v) → a.fn = mainDecl → a.resDest = none →
      MemOK (m.freeAll k.scopes) → SkOf W syms ms (.ret (.int v) k a [] m) →
      Reach (openLTS (linkOf units os) (E os syms A)) (fun c => P c.2 ∧ SkOf W syms ms c.1) Wd Q
        (.ret (.int v) k a [] m, .callIn f [] ops lo top :: evs)) →
    Reach (openLTS (linkOf units os) (E os syms A)) (fun c => P c.2 ∧ SkOf W syms ms c.1) Wd Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start mainUnit mainDecl mainBody) [] m₀,
        [.callIn f [] ops lo top])

/-- **The facts of a whole program in the world `W`, with the plan `R`**
from which its full descriptions follow (module documentation): the
facts of its derivations (`GBase`) and one execution that returns
(`exec`, `ExecOK`; `GBase.exec_of_respond` builds it from responses
along a path, `TrackerTheorems/Top/Realize.lean`). -/
structure GFacts (units : List Ast.Program) (W : World) (R : Plan W) extends GBase units W R where
  /-- The execution of `realizable`. -/
  exec : ∀ os, UnitOpts os units → ExecOK (linkOf units os) W mainUnit mainDecl mainBody

variable {units : List Ast.Program} {W : World} {R : Plan W} (F : GBase units W R)
include F

section
variable {os : List Compile.Opts} (ho : UnitOpts os units) {A : Nat → Prop} {syms : String → Nat}
include ho

/-! ### `main`'s signature, from the world -/

theorem mainFits : MainFits (linkOf units os) := by
  have h := (F.worldFits os ho).2.2.2
  revert h; cases W.start; exact id

theorem main_sig : F.mainDecl.type.ret.ty.nonAtomic = .int .int ∧ F.mainBody.params.toList = [] ∧
    F.mainDecl.linkage = .external ∧ F.mainDecl.type.variadic = false ∧
    DefCovered (linkOf units os).target ((linkOf units os).comps F.mainUnit) ((linkOf units os).enums F.mainUnit)
      F.mainDecl.type F.mainBody = true := by
  obtain ⟨u, d, body, hfil, hdef, hlk, -, hvar, hcov, hret, hpar, -⟩ := mainFits F ho
  have hd := F.mainDef os ho
  have hlt : F.mainUnit < (linkOf units os).units.length := by
    unfold Linked.funDefIn at hd
    split at hd
    · rename_i P hP; exact (List.getElem?_eq_some_iff.1 hP).1
    · cases hd
  -- `main`'s one definition has external linkage: it is a definition of
  -- the external symbol `main`.
  have hext : F.mainDecl.linkage = .external := by
    have hm : (F.mainUnit, F.mainDecl, F.mainBody) ∈ (linkOf units os).funDefs ⟨none, "main"⟩ := by
      rw [F.mainDefs os ho]; simp
    simp only [Linked.funDefs, Linked.funDecls, List.mem_filterMap, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at hm
    obtain ⟨⟨u', f⟩, ⟨⟨u'', P⟩, -, f', ⟨-, hs⟩, hf'⟩, hb⟩ := hm
    cases hf'
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨b, -, hb⟩ := hb
    cases hb
    unfold symOf at hs
    split at hs
    · assumption
    · cases hs
  have hmem : F.mainUnit ∈ (List.range (linkOf units os).units.length).filter
      (fun u => ((linkOf units os).funDefIn u "main").any (·.1.linkage == .external)) := by
    simp only [List.mem_filter, List.mem_range, hlt, hd, hext, Option.any_some, true_and]; rfl
  rw [hfil, List.mem_singleton] at hmem
  subst hmem
  rw [hd] at hdef; cases hdef
  exact ⟨hret, hpar, hlk, hvar, hcov⟩

theorem ret_int : F.mainDecl.type.ret.ty.nonAtomic = .int .int := (main_sig F ho).1
theorem params : F.mainBody.params.toList = [] := (main_sig F ho).2.1

omit F ho in
theorem ofAbiList_nil {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {ts : List CType}
    {vs : List Val} (h : OfAbiList T cs es m ts [] m' vs) : ts = [] ∧ m' = m ∧ vs = [] := by
  cases h; exact ⟨rfl, rfl, rfl⟩

omit F ho in
theorem bindParams_nil {L : Linked} {a a' : Act} {m m' : Mem} {vs : List Val} {bs : List BlockId}
    (h : BindParams L a m [] vs a' m' bs) : vs = [] ∧ a' = a ∧ m' = m ∧ bs = [] := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### The callee of the call in -/

omit F ho in
/-- **The environment's operations that read nothing make no function
block**: a live function block after them was there before. -/
theorem envOps_fn_back {m m' : Mem} {ops : List EnvOp} (he : m.EnvOps A ops m') (hr : Libc.NoReads ops)
    (hw : MInv m) {b : Nat} {blk : Block} (hb : m'.blocks b = some blk) (hal : blk.alive = true)
    {o : Option Nat} {f : String} (hk : blk.kind = .function o f) : m.blocks b = some blk := by
  induction he with
  | nil => exact hb
  | read => exact absurd rfl (hr _ List.mem_cons_self _ _)
  | @write m₀ _ a v ops b₀ blk₀ base hs hwr hrest ih =>
    have h₁ : EnvOps A m₀ [.write a v] (m₀.update b₀ (setBytes blk₀ (a - base) [.int v])) := .write hs hwr .nil
    have hb' := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1 hb
    by_cases hne : b = b₀
    · subst hne
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      have hw : blk₀.isWritable = true := hwr.1.1
      simp only [setBytes] at hk
      simp [Block.isWritable, hk] at hw
    · simpa [Mem.update, hne] using hb'
  | @alloc m₀ _ a n ops blk₀ hn ha hb₀ hv hkb hrest ih =>
    have h₁ : EnvOps A m₀ [.alloc a n] ((m₀.alloc n 1 .unknown (.object true) .envHeap false).1.update m₀.next
        { blk₀ with addr := some a, exposed := true, shared := true }) := .alloc hn ha hb₀ hv hkb .nil
    have hb' := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1 hb
    by_cases hne : b = m₀.next
    · subst hne
      simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb₀ hb'
      subst hb₀ hb'
      cases hk
    · simpa [Mem.alloc, Mem.update, hne] using hb'
  | @free m₀ _ a ops b₀ blk₀ hb₀ hal₀ hown ha hrest ih =>
    have h₁ : EnvOps A m₀ [.free a] (m₀.free b₀ blk₀) := .free hb₀ hal₀ hown ha .nil
    have hb' := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1 hb
    by_cases hne : b = b₀
    · subst hne
      simp only [Mem.free, Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'; simp at hal
    · simpa [Mem.free, Mem.update, hne] using hb'
  | output _ ih => exact ih (fun op hop => hr op (by simp [hop])) hw hb
  | input _ ih => exact ih (fun op hop => hr op (by simp [hop])) hw hb
  | @loaderWrite m₀ _ sy off v ops b₀ blk₀ h0 hb₀ hd hal₀ ho hwr hrest ih =>
    have h₁ : EnvOps A m₀ [.loaderWrite sy off v] (m₀.update b₀ (setBytes blk₀ off [.int v])) :=
      .loaderWrite h0 hb₀ hd hal₀ ho hwr .nil
    have hb' := ih (fun op hop => hr op (by simp [hop])) (VerifiedCC.Proof.CStep.envOps_pres h₁ hw).1 hb
    by_cases hne : b = b₀
    · subst hne
      simp only [Mem.update, ↓reduceIte, Option.some.injEq] at hb'
      subst hb'
      have hw : blk₀.isWritable = true := hwr.1
      simp only [setBytes] at hk
      simp [Block.isWritable, hk] at hw
    · simpa [Mem.update, hne] using hb'
  | handoff _ _ _ ih => exact ih (fun op hop => hr op (by simp [hop])) ⟨hw.bounded, hw.died, hw.consistent⟩ hb

omit F ho in
/-- A function block of a startup memory is a symbol's, of size 1. -/
theorem init_fnKind {L : Linked} {m : Mem} (hm : InitMem L m) {b : Nat} {blk : Block} (hb : m.blocks b = some blk)
    {o : Option Nat} {f : String} (hk : blk.kind = .function o f) : blk.size = 1 := by
  have hlt : b < m.next := Nat.lt_of_not_le fun h => by rw [hm.noOther b h] at hb; cases hb
  by_cases h1 : b < L.syms.length
  · obtain ⟨blk', hb', hi, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem h1)
    rw [hb] at hb'; cases hb'
    cases hi with
    | fnUnit _ _ _ hsz => exact hsz
    | fnEnv _ _ _ _ hsz => exact hsz
    | objUnit _ _ _ _ _ hk' => rw [hk] at hk'; cases hk'
    | objEnv _ _ _ _ _ hk' => rw [hk] at hk'; cases hk'
  by_cases h2 : b < L.syms.length + L.strs.length
  · obtain ⟨blk', hb', hs, -⟩ := hm.strs (b - L.syms.length) _ (List.getElem?_eq_getElem (by omega))
    rw [show L.syms.length + (b - L.syms.length) = b by omega, hb] at hb'; cases hb'
    rw [hs.kind] at hk; cases hk
  · obtain ⟨blk', hb', he⟩ := hm.envStatic b (by omega) hlt
    rw [hb] at hb'; cases hb'
    have := he.1; simp [Block.isObject, hk] at this

/-- **The callee of a call in at `main`'s address is `main`'s definition**:
after the environment's operations (reading nothing) on a startup memory
in which `main`'s block is at `fa`, the only live function block at `fa`
is `main`'s, in a consistent placement. -/
theorem callIn_target {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linkOf units os) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops)
    {b : Nat} {blk : Block} (hb : (linkOf units os).syms[b]? = some ⟨none, "main"⟩) (hblk : m.blocks b = some blk)
    {fa : Nat} (hadr : blk.addr = some fa) {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (ht : CallInTarget (linkOf units os) m₁ fa u d body) :
    u = F.mainUnit ∧ d = F.mainDecl ∧ body = F.mainBody := by
  obtain ⟨b', blk', f, hb', hal', -, had', hk', hdef, -⟩ := ht
  have hmain : (linkOf units os).objDecls ⟨none, "main"⟩ = [] := by
    rcases (F.wf os ho).oneKind _ (List.mem_of_getElem? hb) with h | h
    · exact h
    · have := F.mainDefs os ho; unfold Linked.funDefs at this; rw [h] at this; cases this
  obtain ⟨blk₀, hb₀, hal₀, -, hsz₀, hw₀, hown₀, hk₀⟩ := init_fn hm hb hmain
  rw [hblk] at hb₀; cases hb₀
  have hku : blk.kind = .function (some F.mainUnit) "main" := by
    rcases hk₀ with ⟨u₀, f₀, body₀, hd₀, hk⟩ | ⟨hd₀, -⟩
    · rw [F.mainDefs os ho] at hd₀; cases hd₀; exact hk
    · rw [F.mainDefs os ho] at hd₀; cases hd₀
  have hblk₁ : m₁.blocks b = some blk := keep_after hok hops hr hblk (.inl hw₀) hown₀
  have hok₁ := hok.envOps hops hr
  have hback := envOps_fn_back hops hr hok.minv hb' hal' hk'
  have hsz' : blk'.size = 1 := init_fnKind hm hback hk'
  have heq : b' = b := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨pl, hpl⟩ := hok₁.minv.consistent
    have h₁ := ((hpl.1 b blk hblk₁).2.2.2 fa hadr)
    have h₂ := ((hpl.1 b' blk' hb').2.2.2 fa had')
    have hd : blk.died = none := hok₁.minv.died b blk hblk₁ hal₀
    have hd' : blk'.died = none := hok₁.minv.died b' blk' hb' hal'
    have := hpl.2.1 b' b blk' blk hne hb' hblk₁ (by simp [lifetimesOverlap, hd]) (by simp [lifetimesOverlap, hd'])
    rw [h₁, h₂, hsz', hsz₀] at this; omega
  subst heq
  rw [hblk₁] at hb'; cases hb'
  rw [hku] at hk'; cases hk'
  rw [F.mainDef os ho] at hdef; cases hdef
  exact ⟨rfl, rfl, rfl⟩


omit F ho in
/-- **At most one live block of positive size is at an address** in a
sound memory: two such blocks at the same address overlap, which a
consistent placement forbids. (With every startup block of positive
size, `stdout`'s block is the only block of a startup memory at its
address.) -/
theorem addr_unique {m : Mem} (hok : MemOK m) {b b' : BlockId} {blk blk' : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hb' : m.blocks b' = some blk') (ha : blk.addr = some a) (ha' : blk'.addr = some a)
    (hal : blk.alive = true) (hal' : blk'.alive = true) (hs : 0 < blk.size) (hs' : 0 < blk'.size) : b = b' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨pl, hpl⟩ := hok.minv.consistent
  have h₁ := (hpl.1 b blk hb).2.2.2 a ha
  have h₂ := (hpl.1 b' blk' hb').2.2.2 a ha'
  have hd : blk.died = none := hok.minv.died b blk hb hal
  have hd' : blk'.died = none := hok.minv.died b' blk' hb' hal'
  have := hpl.2.1 b b' blk blk' hne hb hb' (by simp [lifetimesOverlap, hd']) (by simp [lifetimesOverlap, hd])
  rw [h₁, h₂] at this; omega

/-! ### The top level -/

omit F ho in
/-- **The world's top-level caller** admits only what `hostedTopAt` at
`main`'s address admits; of a call in, for a program that may expose a
block, no allocation, no store to `stdout`'s bytes in a world that has
them, and under the plain hosted start-up no store. -/
theorem envOf_topLevel {S : Linked} {log : List Event} {V₀ V : SharedView} {ev : Event}
    (h : (envOf W S syms A).topLevel log V₀ V ev) :
    Libc.hostedTopAt (syms "main") log V₀ V ev ∧ ∀ fa args ops lo top, ev = .callIn fa args ops lo top →
      (Exposes S = true → Libc.NoAllocs ops) ∧ (W.startup = .plain → Libc.NoWrites ops) ∧
        NoStdoutWrite W (syms "stdout") ops := by
  rcases W with ⟨libc, stdin, start, sm, startup⟩
  cases start
  refine ⟨?_, fun fa args ops lo top he => ?_⟩
  · by_cases h₁ : LibFn.fputs ∈ libc ∨ sm = true <;> by_cases h₂ : Exposes S = true <;>
      cases startup <;> simp only [envOf, h₁, h₂, ite_true, ite_false] at h <;> cases ev <;>
      simp_all [Libc.noEntryWrite, Libc.noEntryAlloc, Libc.hostedTopS]
  · subst he
    by_cases h₁ : LibFn.fputs ∈ libc ∨ sm = true <;> by_cases h₂ : Exposes S = true <;>
      cases startup <;> simp only [envOf, h₁, h₂, ite_true, ite_false] at h <;>
      exact ⟨by simp_all [Libc.noEntryWrite, Libc.noEntryAlloc, Libc.hostedTopS],
        by simp_all [Libc.noEntryWrite, Libc.noEntryAlloc, Libc.hostedTopS],
        fun hc => by first | exact absurd hc h₁ | exact h.1.1.2 | exact h.1.2 | exact h.2⟩

omit F ho in
/-- **The world's top-level caller admits a call in at `main`'s address
with no arguments and no operations.** -/
theorem envOf_topLevel_callIn {S : Linked} {V₀ V : SharedView} {lo top : Nat} :
    (envOf W S syms A).topLevel [] V₀ V (.callIn (syms "main") [] [] lo top) := by
  rcases W with ⟨libc, stdin, start, sm, startup⟩
  cases start
  by_cases h₁ : LibFn.fputs ∈ libc ∨ sm = true <;> by_cases h₂ : Exposes S = true <;>
    cases startup <;> simp only [envOf, h₁, h₂, ite_true, ite_false] <;>
    simp [Libc.noEntryWrite, Libc.noEntryAlloc, Libc.hostedTopS, Libc.hostedTopAt, Libc.hostedTop, Libc.NoReads,
      Libc.NoAllocs, Libc.NoWrites]

omit F ho in
/-- A trace whose erased form (`Event.eraseLog`, the witness erasure;
the contracts see it after the projection too, `histViewOf_snoc_retOut`)
ends with a return ends with that return: a return has no witness. -/
theorem eraseLog_eq_snoc_retOut {log pre : List Event} {v : Option AbiVal} {sn : Snapshot}
    (h : Event.eraseLog log = pre ++ [.retOut v sn]) : ∃ pre', log = pre' ++ [.retOut v sn] := by
  rcases List.eq_nil_or_concat log with rfl | ⟨l', x, rfl⟩
  · simp [Event.eraseLog] at h
  · rw [List.concat_eq_append, Event.eraseLog, List.map_append, List.map_singleton] at h
    obtain ⟨-, hx⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at hx
    cases x <;> simp at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, List.concat_eq_append ..⟩

/-- **The steps at the top level** (module documentation), from a
memory `m₀` whose call-in targets at `main`'s address (`htg`) are `main`'s
definition. -/
theorem step_top {log : List Event} {m₀ : Mem} {l : Option Event} {s : State}
    (htg : ∀ ops m₁ u d body, log = [] → Mem.EnvOps A m₀ ops m₁ → Libc.NoReads ops →
      CallInTarget (linkOf units os) m₁ (syms "main") u d body → u = F.mainUnit ∧ d = F.mainDecl ∧ body = F.mainBody)
    (hs : Step (linkOf units os) (envOf W (linkOf units os) syms A) log (.wait [] m₀) l s) :
    (∃ ev, l = some ev ∧ s = .envWrong) ∨
      (log = [] ∧ ∃ f ops lo top m₁, l = some (.callIn f [] ops lo top) ∧ Libc.NoReads ops ∧
        (Exposes (linkOf units os) = true → Libc.NoAllocs ops) ∧ (W.startup = .plain → Libc.NoWrites ops) ∧
        NoStdoutWrite W (syms "stdout") ops ∧ m₀.EnvOps A ops m₁ ∧
        s = .stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) [] m₁) ∨
      ∃ st ops, l = some (.exit st ops) ∧ (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 st)) sn]) ∧ s = .halted := by
  have harea : (envOf W (linkOf units os) syms A).area [] = A :=
    funext fun _ => propext ⟨fun h => h.elim id fun ⟨_, hc, _⟩ => by simp [activeCalls] at hc, .inl⟩
  cases hs with
  | callIn hok ht _ hops hof _ hbind =>
    simp only [ContractOK] at hok
    obtain ⟨h₁, h₂⟩ := envOf_topLevel hok
    obtain ⟨hna, hnw, hns⟩ := h₂ _ _ _ _ _ rfl
    simp only [Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at h₁
    obtain ⟨rfl, hl, rfl, hnr⟩ := h₁
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    rw [harea] at hops
    obtain ⟨rfl, rfl, rfl⟩ := htg _ _ _ _ _ rfl hops hnr ht
    obtain ⟨hof', rfl⟩ := hof.nil
    obtain ⟨-, rfl, rfl⟩ := ofAbiList_nil hof'
    rw [params F ho] at hbind
    obtain ⟨-, rfl, rfl, rfl⟩ := bindParams_nil hbind
    exact .inr (.inl ⟨rfl, _, _, _, _, _, rfl, hnr, hna, hnw, hns, hops, rfl⟩)
  | callInVol hok ht _ hops hof hvol =>
    simp only [ContractOK] at hok
    obtain ⟨h₁, -⟩ := envOf_topLevel hok
    simp only [Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at h₁
    obtain ⟨rfl, hl, rfl, hnr⟩ := h₁
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    rw [harea] at hops
    obtain ⟨rfl, rfl, rfl⟩ := htg _ _ _ _ _ rfl hops hnr ht
    rw [F.vol] at hvol; cases hvol
  | callInUB hok ht _ hops hof hno =>
    simp only [ContractOK] at hok
    obtain ⟨h₁, -⟩ := envOf_topLevel hok
    simp only [Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at h₁
    obtain ⟨rfl, hl, rfl, hnr⟩ := h₁
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    rw [harea] at hops
    obtain ⟨rfl, rfl, rfl⟩ := htg _ _ _ _ _ rfl hops hnr ht
    obtain ⟨hof', rfl⟩ := hof.nil
    obtain ⟨-, rfl, rfl⟩ := ofAbiList_nil hof'
    rw [params F ho] at hno
    exact absurd ⟨_, _, _, .nil⟩ hno
  | exit hok =>
    simp only [ContractOK] at hok
    have h₁ := (envOf_topLevel hok).1
    simp only [Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog] at h₁
    obtain ⟨pre, sn, hl⟩ := h₁.1
    obtain ⟨pre', hl'⟩ := eraseLog_eq_snoc_retOut hl
    exact .inr (.inr ⟨_, _, rfl, VerifiedCC.Proof.CStep.histViewOf_snoc_retOut hl', rfl⟩)
  | abort hok =>
    simp only [ContractOK] at hok
    have h₁ := (envOf_topLevel hok).1
    simp [Libc.hostedTopAt, Libc.hostedTop, Event.erase] at h₁
  | envBad => exact .inl ⟨_, rfl, rfl⟩
  | asmBad => exact .inl ⟨_, rfl, rfl⟩
  | @envPlaceUB _ _ ev ops hro hok _ hpf =>
    simp only [ContractOK] at hok
    replace hok := (envOf_topLevel hok).1
    cases ev <;> simp only [envRespOps, reduceCtorEq, Option.some.injEq] at hro <;> subst hro <;>
      simp only [Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    · exact absurd hpf (not_envPlaceFail hok.2.2.2)
    · exact absurd hpf (not_envPlaceFail hok.2)

omit F ho in
/-- The invariant of the top-level derivation: the plan's, of the trace,
and `stdout`'s bytes kept (`SkOf`, for the startup memory `ms`). -/
abbrev TopI (syms : String → Nat) (ms : Mem) (c : State × List Event) : Prop :=
  R.Inv c.2 ∧ SkOf W syms ms c.1

omit F ho in
theorem skOf_retOut {ms m : Mem} {k : Cont} {a : Act} {v : Val} {stk : List Frame}
    (h : SkOf W syms ms (.ret v k a stk m)) : SkOf W syms ms (.wait [] (m.freeAll k.scopes).recordRet) := by
  intro hw m' hm'
  simp only [stateMem, Option.some.injEq] at hm'
  subst hm'
  exact stdoutSame_freeAll (h hw m rfl) _

/-- **After the top-level call returned the status `st`**: the waiting
state is final (the trace may end there, at the return, with no `exit`:
the environment stopped), and its only other successors record the
`.exit st` response (then `.halted`) or a breach of the environment's
contract. -/
theorem reach_returned {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {st : BitVec 32}
    {sn : Snapshot} {ms m : Mem} (hw : R.Body evs st) (hsk : SkOf W syms ms (.wait [] m)) :
    Reach (openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) (TopI (R := R) syms ms) (WaitG R) (DoneG R)
      (.wait [] m, .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn]) := by
  refine .wait (.inr ⟨⟨m, rfl⟩, .inr ⟨fa, ops, lo, top, evs, st, sn, hw, rfl⟩⟩) ⟨R.inv_ret hw, hsk⟩
    (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top F ho (fun _ _ _ _ _ h => by simp at h) hs with ⟨ev, rfl, rfl⟩ | ⟨hnil, -⟩ |
    ⟨st', ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · simp at hnil
  · rw [show Event.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn] =
      (.callIn fa [] ops lo top :: evs) ++ [.retOut (some (.mk 32 st)) sn] by simp] at hlast
    obtain ⟨-, h₂⟩ := List.append_inj' hlast rfl
    simp only [List.cons.injEq, Event.retOut.injEq, Option.some.injEq, AbiVal.mk.injEq, true_and, and_true] at h₂
    obtain ⟨rfl, -⟩ := h₂
    refine .done ⟨rfl, fa, ops, lo, top, evs, st, sn, ops', hw, ?_⟩
    rw [hlog]; simp

/-- **`main` returns its value's status to the environment**, from any
activation of `main` with no result object (`hd`) whose memory is sound
once its scopes end. -/
theorem reach_ret {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {v : Int} {ms m : Mem} {k : Cont}
    {a : Act} (hw : R.Body evs (BitVec.ofInt 32 v)) (ha : a.fn = F.mainDecl) (hd : a.resDest = none)
    (hok' : MemOK (m.freeAll k.scopes)) (hsk : SkOf W syms ms (.ret (.int v) k a [] m)) :
    Reach (openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) (TopI (R := R) syms ms) (WaitG R) (DoneG R)
      (.ret (.int v) k a [] m, .callIn fa [] ops lo top :: evs) := by
  have hty : a.fn.type.ret.ty.nonAtomic = .int .int := by rw [ha]; exact ret_int F ho
  have hta : ToAbiRet (linkOf units os) ((linkOf units os).comps a.unit) ((linkOf units os).enums a.unit) m
      a.fn.type.ret.ty.nonAtomic (.int v) m (some (.mk 32 (BitVec.ofInt 32 v))) := by
    rw [hty]; exact .val (.int (n := 4) rfl)
  have hxc : (m.freeAll k.scopes).ExposeClosure [.int v] (m.freeAll k.scopes) :=
    .done fun b blk' hr hb' => hok'.envClosed b blk' (reachable_ints hr) hb'
  obtain ⟨sn, hsn⟩ := VerifiedCC.Proof.CStep.snapOK_exists hok'.minv
  refine .step ⟨R.inv_mid (R.mid_body hw), hsk⟩ (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) (by simp [openLTS])
    ⟨_, (_, _), .retOut (fun _ _ _ _ _ h => nomatch h) hd hta hxc (.done hok'.sharedResolved) hsn, rfl⟩ fun l c' hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  subst hlog
  cases hs with
  | @retOut _ _ _ _ _ _ _ _ _ sn' _ _ hta' hxc' hrs _ =>
    rw [hty] at hta'
    cases hta' with
    | val ha =>
      cases ha with
      | int hsz =>
        rw [show scalarSize (linkOf units os).target ((linkOf units os).enums a.unit) (.int .int) = some 4 from rfl] at hsz
        cases hsz
        obtain rfl := exposeClosure_ints (by simp) hok'.envClosed hxc'
        obtain rfl := hrs.eq_of_resolved hok'.sharedResolved
        simpa [recordEv] using reach_returned F ho (fa := fa) (ops := ops) (lo := lo) (top := top) (sn := sn')
          (m := (m.freeAll k.scopes).recordRet) hw (skOf_retOut hsk)
  | retOutRefused _ _ _ _ hno => exact absurd ⟨_, _, _, _, hta, hxc, .done hok'.sharedResolved⟩ hno
  | retOutUB _ _ _ _ hno => exact absurd ⟨_, _, _, hta.withAddrs_none⟩ hno
  | retOutShareUB _ _ _ _ hno => exact absurd ⟨_, _, _, _, hta.withAddrs_none, hxc⟩ hno
  | retOutMem _ h | retOutMemShareUB _ h | retOutMemGone _ h | retOutMemRefused _ h => exact nomatch hd.symm.trans h
  | retNoreturnUB h => exact absurd (ha ▸ h) (F.noreturn os ho)

/-- The states at `main`'s return of `v`, after the trace `log₀ ++ evs`
of the plan's `Body` at `v`'s status. -/
def RetQ (syms : String → Nat) (ms : Mem) (log₀ : List Event) (c : State × List Event) : Prop :=
  ∃ (evs : List Event) (v : Int) (m : Mem) (k : Cont) (a : Act), c = (.ret (.int v) k a [] m, log₀ ++ evs) ∧
    R.Body evs (BitVec.ofInt 32 v) ∧ a.fn = F.mainDecl ∧ a.resDest = none ∧ MemOK (m.freeAll k.scopes) ∧
      SkOf W syms ms (.ret (.int v) k a [] m)

omit F ho in
theorem callW_not_top {c : State × List Event} (h : CallW W c) : ∀ m, c.1 ≠ .wait [] m := by
  intro m hm
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ := h
  rw [h] at hm; cases hm

/-- **`main`'s run, in the world's environment**, from its entry after
the call in, to its return: `GBase.main`'s derivation, which does not
wait at the top level (`Reach.tl`). -/
theorem reach_main {ms m₁ : Mem} {f : Nat} {ops : List EnvOp} {lo top : Nat} (hpre : F.Pre os syms A ms m₁)
    (hok₁ : MemOK m₁) :
    Reach (openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) (TopI (R := R) syms ms) (F.Wt os syms A)
      (RetQ F syms ms [.callIn f [] ops lo top])
      (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) [] m₁,
        [.callIn f [] ops lo top]) := by
  have h := F.main os ho syms A (f := f) (ops := ops) (lo := lo) (top := top) (P := R.Inv) (Wd := F.Wt os syms A)
    (Q := RetQ F syms ms [.callIn f [] ops lo top]) hpre hok₁ (fun _ h => h)
    (fun p hp => R.inv_mid (fa := f) (ops := ops) (lo := lo) (top := top) hp)
    fun evs v m k a hw ha hd hok₂ hsk => .done ⟨evs, v, m, k, a, rfl, hw, ha, hd, hok₂, hsk⟩
  rw [F.E_eq os ho] at h
  exact Reach.tl (fun _ h => callW_not_top (F.wt_callW os ho syms A _ h)) h

/-- **From a startup memory**, every execution calls `main` in, which
runs as the plan says and returns a status, and the trace ends with the
`.exit` response of that status (module documentation), unless the environment stops
it first. The startup memory's recorded comparisons are `cs`, which name
only the startup blocks of the symbols and string literals (`hcs`) and
leave a placement (`hpl`); the world's symbols are at `syms` (`hsy`); for
a program that may expose a block, the memory has `Headroom` (`hhr`). -/
theorem reach_init {m : Mem} (hm : InitMem (linkOf units os) m) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow F.blocks c.p ∧ PtrBelow F.blocks c.q) (hca : ConsNoAmb cs)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl)
    (hsy : SymsAt (linkOf units os) W (.wait [] { m with constraints := cs }, []) syms)
    (hhr : Exposes (linkOf units os) = true → Headroom { m with constraints := cs }) :
    Reach (openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) (TopI (R := R) syms { m with constraints := cs })
      (WaitG R) (DoneG R) (.wait [] { m with constraints := cs }, []) := by
  have hok := F.memOK_start os ho hm hcs hca hpl
  obtain ⟨b, blk, hb, hblk, hadr⟩ := hsy _ rfl "main" (by simp [World.names])
  replace hblk : m.blocks b = some blk := hblk
  refine .wait (.inr ⟨⟨_, rfl⟩, .inl rfl⟩)
    ⟨R.inv_nil, fun _ _ hm' => by
      simp only [stateMem, Option.some.injEq] at hm'
      subst hm'
      exact stdoutSame_refl _ fun b blk hb => Nat.lt_of_not_le fun h' => by
        have : m.blocks b = none := hm.noOther b h'
        rw [this] at hb; cases hb⟩
    (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top F ho (fun ops m₁ u d body _ hops hr ht => callIn_target F ho hm hok hops hr hb hblk hadr ht) hs with
    ⟨ev, rfl, rfl⟩ | ⟨-, f, ops, lo, top, m₁, rfl, hr, hna, hnw, hns, hops, rfl⟩ | ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · subst hlog
    refine ((reach_main F ho (F.start os ho syms A hm hsy (fun h => ⟨hhr h, hna h⟩) hnw hns hok hops hr)
      (hok.envOps hops hr)).weaken (fun _ h => h) (fun c h => .inl (F.wt_callW os ho syms A c h))).bind ?_
    rintro q ⟨evs, v, m₂, k, a, rfl, hw, ha, hd, hok₂, hsk⟩
    exact reach_ret F ho hw ha hd hok₂ hsk
  · simp at hlast

end

/-! ### The library calls -/

omit F in
/-- **The library calls of a top-level derivation are the world's**:
from a state with a top-level derivation of a plan, every external call
an execution reaches is of a function of `W.libc` (the plan's invariant
names no other), meeting its clause (`hcl`), and every step meets
`StepClause` (the states of the derivation keep `stdout`'s bytes,
`SkOf`, and the other states reached have no memory). -/
theorem callsOK_of_reach {L : Linked} {syms : String → Nat} {A : Nat → Prop} {ms : Mem} {c₀ : State × List Event}
    (hcl : ∀ fn ∈ W.libc, ∀ cs, fn.callClause W L syms cs)
    (h : Reach (openLTS L (envOf W L syms A)) (TopI (R := R) syms ms) (WaitG R) (DoneG R) c₀) :
    CallsOK L W syms A c₀ := by
  have hbad : ∀ s₁ l s₂, (openLTS L (envOf W L syms A)).envBad s₁ → ¬ (openLTS L (envOf W L syms A)).step s₁ l s₂ :=
    fun _ _ _ hb => envBad_no_step hb
  have hQ : ∀ q l s', DoneG R q → ¬ (openLTS L (envOf W L syms A)).step q l s' := fun _ _ _ hq => halted_no_step hq.1
  -- Every state an execution reaches is a state of the derivation, with
  -- the invariant, or has no memory.
  have hreach : ∀ tr c, Star (openLTS L (envOf W L syms A)) c₀ tr c →
      TopI (R := R) syms ms c ∨ stateMem c.1 = none := by
    intro tr c hst
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq => exact .inr (by rw [hq.1]; rfl)
      | wait _ hi => exact .inl hi
      | step hi => exact .inl hi
    · rcases c with ⟨s, lg⟩
      cases s <;> simp [openLTS, stateMem] at he ⊢
  have hsk : ∀ tr c, Star (openLTS L (envOf W L syms A)) c₀ tr c → SkOf W syms ms c.1 := fun tr c hst => by
    rcases hreach tr c hst with hi | hn
    · exact hi.2
    · intro _ m hm; rw [hn] at hm; cases hm
  intro tr c hst
  refine ⟨fun cs hcs => ?_, fun l c' hs => stepClause_of_skOf (hsk _ _ hst) (hsk _ _ (hst.trans (Star.single hs)))⟩
  obtain ⟨abis, stk, m, hstep⟩ := Top.ExtCallAt.step hcs
  have hst' := hst.trans (Star.single hstep)
  rcases hreach _ _ hst' with hi | hn
  · obtain ⟨fn, hfn, hname⟩ := R.calls hi.1 (List.mem_append_right _ (List.mem_singleton_self _))
    exact ⟨fn, hfn, hname, hcl fn hfn cs⟩
  · cases hn

end TrackerTheorems.Top
