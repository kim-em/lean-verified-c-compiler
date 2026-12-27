/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.World

/-!
# The full descriptions of the `putchar` rows

The entry point of the rows meant to write `output` with `putchar` from
`int main(void)`, in the world `{}` (`putchar`'s contract, the hosted
caller at `main`'s address): their facts (`Facts`), whose derivations
are in `Common.env A` and wait only in calls of `putchar` (`PutW`), are
the world `{}`'s facts with the plan `Plan.writes output` (`Facts.gen`:
the derivations' environment is `env A`, whose contracts are the
world's, `envOf_eq`; `stdout` is not modelled, so the obligation to keep
its bytes is void, `skOf_of_not`; and the execution of `realizable`
answers every call of `putchar` with its successful response,
`putW_good`, through `GBase.exec_of_respond` with no path property). So
`c_run : CSpecOf units {} (Outcome {} output)` and `machine_run :
MachineSpecOf units {} (Outcome {} output)` are the general ones
(`TrackerTheorems/Top/World.lean`) of `Facts.gen`.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

/-- **The facts of a whole program meant to write `output`** from which
its full descriptions follow (module documentation). -/
structure Facts (units : List Ast.Program) (output : String) where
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
  worldFits : ∀ os, UnitOpts os units → WorldFits (linkOf units os) {}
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
  /-- The output is of bytes. -/
  bytes : Bytes output.toList
  /-- A startup memory, with recorded comparisons `cs` that name only the
  startup blocks of the symbols and string literals and leave a
  placement, is one the proofs start from. -/
  memOK_start : ∀ os, UnitOpts os units → ∀ {m : Mem} {cs : List PlaceCon}, InitMem (linkOf units os) m →
    (∀ c ∈ cs, PtrBelow blocks c.p ∧ PtrBelow blocks c.q) → ConsNoAmb cs →
      (∃ pl, Consistent { m with constraints := cs } pl) → MemOK { m with constraints := cs }
  /-- `main`'s precondition on the memory at its entry, in the
  environment `env A`. -/
  Pre : List Compile.Opts → (Nat → Prop) → Mem → Prop
  /-- **The memory at `main`'s entry**: the environment's operations on
  a startup memory, which read nothing, leave one with `main`'s
  precondition. For a program that may expose a block (`Exposes`), the
  startup leaves room for its exposures (`Headroom`) and the operations
  allocate nothing (`Libc.NoAllocs`; section 3.5). -/
  start : ∀ os, UnitOpts os units → ∀ A {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem},
    InitMem (linkOf units os) m →
      (Exposes (linkOf units os) = true → Headroom { m with constraints := cs } ∧ Libc.NoAllocs ops) →
      MemOK { m with constraints := cs } →
      Mem.EnvOps A { m with constraints := cs } ops m₁ → Libc.NoReads ops → Pre os A m₁
  /-- **`main`'s proof**, in the derivations' environment `env A`: from
  its entry, with its precondition, every execution reaches its
  `return 0` having made the calls of `putchar` for `output` (the
  continuation, with any activation of `main` and a memory sound once its
  scopes end), through states whose traces are the calls made so far
  (`hP`), or waits as allowed (`PutW`). -/
  main : ∀ os, UnitOpts os units → ∀ A {m₀ : Mem} (log₀ : List Event) {P : List Event → Prop}
    {W Q : State × List Event → Prop},
    Pre os A m₀ → MemOK m₀ → (∀ c, PutW c → W c) → (∀ p, WritesPre output.toList p → P (log₀ ++ p)) →
    (∀ evs m k (a : Act), Writes output.toList evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS (linkOf units os) (env A)) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
    Reach (openLTS (linkOf units os) (env A)) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start mainUnit mainDecl mainBody) [] m₀, log₀)

variable {units : List Ast.Program} {output : String}

/-- **The facts of a `putchar` row's derivations are the world `{}`'s,
with the plan `Plan.writes output`** (module documentation). -/
def Facts.base (F : Facts units output) : GBase units {} (Plan.writes F.bytes) where
  mainUnit := F.mainUnit
  mainDecl := F.mainDecl
  mainBody := F.mainBody
  blocks := F.blocks
  blocks_eq := F.blocks_eq
  worldFits := F.worldFits
  clauses _ _ _ fn h _ := by simp only [List.mem_singleton] at h; subst h; trivial
  mainDef := F.mainDef
  mainDefs := F.mainDefs
  vol := F.vol
  noreturn := F.noreturn
  startupOK := F.startupOK
  wf := F.wf
  noCommon := F.noCommon
  memOK_start := F.memOK_start
  E _ _ A := env A
  E_eq os _ syms A := by rw [envOf_eq]; rfl
  Pre os _ A _ m := F.Pre os A m
  start os ho _ A _ _ _ _ hm _ hhr _ _ hok hops hr := F.start os ho A hm hhr hok hops hr
  Wt _ _ _ := PutW
  wt_callW _ _ _ _ _ h := putW_callW (by simp) h
  main os ho syms A ms _ f ops lo top P Wd Q hpre hok hW hP hk := by
    have hsk : ∀ s, SkOf {} syms ms s := skOf_of_not (W := {}) (by simp) syms ms
    exact (F.main os ho A [.callIn f [] ops lo top] (P := P) (W := Wd) (Q := Q) hpre hok hW hP
      fun evs m k a hw ha hd hok' =>
        (hk evs 0 m k a ⟨hw, rfl⟩ ha hd hok' (hsk _)).weaken (fun _ h => h.1) fun _ h => h).weaken
        (fun c h => ⟨h, hsk _⟩) fun _ h => h

/-- **A `putchar` row's facts are the world `{}`'s, with the plan
`Plan.writes output`** (module documentation): its derivations' facts,
and the execution along which each call of `putchar` takes its
successful response (`putW_good`, at every waiting state). -/
def Facts.gen (F : Facts units output) : GFacts units {} (Plan.writes F.bytes) where
  toGBase := F.base
  exec os ho := F.base.exec_of_respond os ho (fun _ => True) trivial
    (fun _ hw hg _ =>
      let ⟨l, c', hs, hn, he, hg'⟩ := putW_good (.inl (by rw [envOf_contract]; rfl)) (fun _ => rfl) hw hg
      ⟨l, c', hs, hn, he, hg', trivial⟩)
    fun _ _ _ _ _ _ => trivial

variable (F : Facts units output)
include F

/-- **The full description**: the link is well formed, the world `{}`
fits, the fact is not vacuous (`realizable`), no undefined behaviour,
the library calls are the world's, and every behaviour is the run
attempting every character of `output`, in order (each call answered as
the contract allows, `EOF` included), or one of the environment's stops,
breaches and idles after a prefix of it (`Common.Outcome`), from every
startup the statement admits (for a program that may expose a block,
one with `StartHeadroom`). -/
theorem c_run : CSpecOf units {} (Outcome {} output) := GFacts.c_run F.gen

open VerifiedCC.Target in
/-- **The full description, for the machine code**: as `MachineSpecOf`,
with the outcome `Common.Outcome {} output` for the fact. -/
theorem machine_run : MachineSpecOf units {} (Outcome {} output) := GFacts.machine_run F.gen

end TrackerTheorems.Top
