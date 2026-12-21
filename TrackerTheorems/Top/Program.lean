/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Outcome
import TrackerTheorems.Top.Startup
import TrackerTheorems.Top.Transfer
import TrackerTheorems.Says
import Main.PinConsistent

/-!
# The full description of a whole program, from its facts

For a whole program whose units are `units`, meant to write `output`
with `putchar` from `int main(void)`, in the world `{}` (`putchar`'s
contract, the hosted caller at `main`'s address), the full descriptions
of the sample theorems, `c_run : CSpecOf units {} (Outcome {} output)`
and `machine_run : MachineSpecOf units {} (Outcome {} output)`, follow
from the program's facts (`Facts`), for every choice of options
(`UnitOpts`):
* its link: the world fits it (`WorldFits`, which gives `main`'s
  signature), `main`'s definition in unit `mainUnit` and its symbol's
  (`mainDef`, `mainDefs`), `main` not `_Noreturn` and its parameters not
  volatile, the startup defined (`StartupOK`), the link well formed
  (`C.Linked.WF`), and the number of startup blocks of its symbols and
  string literals;
* its startup memory: a startup memory with recorded comparisons that
  name only those blocks is one the proofs start from
  (`Facts.memOK_start`), and the environment's operations before the
  call in, which read nothing, leave a memory with `main`'s precondition
  (`Facts.start`);
* `main`'s proof, in the derivations' environment `Common.env A`: from
  its entry, with that precondition, every execution reaches its
  `return 0` having made the calls of `putchar` for `output`
  (`Facts.main`).

With the environment in control and nothing pending, its only steps
(`step_top`) break its contract, call in at `main`'s address (`syms
"main"`, which `SymsAt` ties to `main`'s block: the callee is `main`'s
definition, `callIn_target`, since no other live block has that address
in a consistent placement), or, once `main` has returned, respond with
`.exit` carrying `main`'s value. `main`'s derivation waits only in calls
of `putchar`, so it is one in the world's environment too (`Reach.tl`).
So every execution from a startup memory calls `main`, which makes the
calls of `putchar` for `output` (a segment of the run, `Writes.seg`),
returns 0 to the environment (`reach_ret`), and ends with the `.exit 0`
response (`reach_returned`), unless the environment breaks its contract,
stops at the top level, or idles in a call of `putchar` (`reach_init`);
the behaviours are classified by `Top.outcome_of_reach`. The derivation's
trace invariant names only calls of `putchar`, so every external call
an execution reaches is one (`callsOK_of_reach`). `machine_run` is from
`Main.compile_safe` and `reach_init` from the image's start, whose memory
places `main`'s block at the link's address of `main`
(`symsAt_of_imageStart`).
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
  /-- The output is of bytes. -/
  bytes : Bytes output.toList
  /-- A startup memory, with recorded comparisons `cs` that name only the
  startup blocks of the symbols and string literals and leave a
  placement, is one the proofs start from. -/
  memOK_start : ∀ os, UnitOpts os units → ∀ {m : Mem} {cs : List PlaceCon}, InitMem (linkOf units os) m →
    (∀ c ∈ cs, PtrBelow blocks c.p ∧ PtrBelow blocks c.q) → (∃ pl, Consistent { m with constraints := cs } pl) →
      MemOK { m with constraints := cs }
  /-- `main`'s precondition on the memory at its entry, in the
  environment `env A`. -/
  Pre : List Compile.Opts → (Nat → Prop) → Mem → Prop
  /-- **The memory at `main`'s entry**: the environment's operations on
  a startup memory, which read nothing, leave one with `main`'s
  precondition. -/
  start : ∀ os, UnitOpts os units → ∀ A {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem},
    InitMem (linkOf units os) m → MemOK { m with constraints := cs } →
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

variable {units : List Ast.Program} {output : String} (F : Facts units output)
include F

section
variable {os : List Compile.Opts} (ho : UnitOpts os units) {A : Nat → Prop} {syms : String → Nat}
include ho

/-! ### `main`'s signature, from the world -/

theorem mainFits : MainFits (linkOf units os) := by
  have h := (F.worldFits os ho).2.2.2
  exact h

theorem main_sig : F.mainDecl.type.ret.ty.nonAtomic = .int .int ∧ F.mainBody.params.toList = [] ∧
    F.mainDecl.linkage = .external := by
  obtain ⟨u, d, body, hfil, hdef, hlk, -, -, -, hret, hpar⟩ := mainFits F ho
  have hd := F.mainDef os ho
  have hlt : F.mainUnit < (linkOf units os).units.length := by
    unfold Linked.funDefIn at hd
    split at hd
    · rename_i P hP; exact (List.getElem?_eq_some_iff.1 hP).1
    · cases hd
  have hmem : F.mainUnit ∈ (List.range (linkOf units os).units.length).filter
      (fun u => ((linkOf units os).funDefIn u "main").isSome) := by
    simp [List.mem_filter, hlt, hd]
  rw [hfil, List.mem_singleton] at hmem
  subst hmem
  rw [hd] at hdef; cases hdef
  exact ⟨hret, hpar, hlk⟩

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
      simp only [setBytes] at hk
      simp [Block.isWritable, hk] at hwr
    · simpa [Mem.update, hne] using hb'
  | @alloc m₀ _ a n ops blk₀ hn ha hb₀ hv hkb hrest ih =>
    have h₁ : EnvOps A m₀ [.alloc a n] ((m₀.alloc n 1 .unknown [] (.object true) .envHeap false).1.update m₀.next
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
    | objEnv _ _ _ _ _ _ hk' => rw [hk] at hk'; cases hk'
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

/-! ### The top level -/

/-- The world's environment, with the symbol addresses `syms`. -/
abbrev envW (units : List Ast.Program) (os : List Compile.Opts) (syms : String → Nat) (A : Nat → Prop) : EnvSpec :=
  envOf {} (linkOf units os) syms A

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
    (hs : Step (linkOf units os) (envW units os syms A) log (.wait [] m₀) l s) :
    (∃ ev, l = some ev ∧ s = .envWrong) ∨
      (log = [] ∧ ∃ f ops lo top m₁, l = some (.callIn f [] ops lo top) ∧ Libc.NoReads ops ∧ m₀.EnvOps A ops m₁ ∧
        s = .stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) [] m₁) ∨
      ∃ st ops, l = some (.exit st ops) ∧ (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 st)) sn]) ∧ s = .halted := by
  have harea : (envW units os syms A).area [] = A :=
    funext fun _ => propext ⟨fun h => h.elim id fun ⟨_, hc, _⟩ => by simp [activeCalls] at hc, .inl⟩
  cases hs with
  | callIn hok ht _ hops hof _ hbind =>
    simp only [ContractOK, envW, envOf, Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog,
      List.map_eq_nil_iff] at hok
    obtain ⟨rfl, hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    rw [harea] at hops
    obtain ⟨rfl, rfl, rfl⟩ := htg _ _ _ _ _ rfl hops hnr ht
    obtain ⟨hof', rfl⟩ := hof.nil
    obtain ⟨-, rfl, rfl⟩ := ofAbiList_nil hof'
    rw [params F ho] at hbind
    obtain ⟨-, rfl, rfl, rfl⟩ := bindParams_nil hbind
    exact .inr (.inl ⟨rfl, _, _, _, _, _, rfl, hnr, hops, rfl⟩)
  | callInVol hok ht _ hops hof hvol =>
    simp only [ContractOK, envW, envOf, Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog,
      List.map_eq_nil_iff] at hok
    obtain ⟨rfl, hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    rw [harea] at hops
    obtain ⟨rfl, rfl, rfl⟩ := htg _ _ _ _ _ rfl hops hnr ht
    rw [F.vol] at hvol; cases hvol
  | callInUB hok ht _ hops hof hno =>
    simp only [ContractOK, envW, envOf, Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog,
      List.map_eq_nil_iff] at hok
    obtain ⟨rfl, hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    rw [harea] at hops
    obtain ⟨rfl, rfl, rfl⟩ := htg _ _ _ _ _ rfl hops hnr ht
    obtain ⟨hof', rfl⟩ := hof.nil
    obtain ⟨-, rfl, rfl⟩ := ofAbiList_nil hof'
    rw [params F ho] at hno
    exact absurd ⟨_, _, _, .nil⟩ hno
  | exit hok =>
    simp only [ContractOK, envW, envOf, Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog] at hok
    obtain ⟨pre, sn, hl⟩ := hok.1
    obtain ⟨pre', hl'⟩ := eraseLog_eq_snoc_retOut hl
    exact .inr (.inr ⟨_, _, rfl, VerifiedCC.Proof.CStep.histViewOf_snoc_retOut hl', rfl⟩)
  | abort hok => simp [ContractOK, envW, envOf, Libc.hostedTopAt, Libc.hostedTop, Event.erase] at hok
  | envBad => exact .inl ⟨_, rfl, rfl⟩
  | asmBad => exact .inl ⟨_, rfl, rfl⟩
  | @envPlaceUB _ _ ev ops hro hok _ hpf =>
    cases ev <;> simp only [envRespOps, reduceCtorEq, Option.some.injEq] at hro <;> subst hro <;>
      simp only [ContractOK, envW, envOf, Libc.hostedTopAt, Libc.hostedTop, Event.erase, Event.eraseLog,
        List.map_eq_nil_iff] at hok
    · exact absurd hpf (not_envPlaceFail hok.2.2.2)
    · exact absurd hpf (not_envPlaceFail hok.2)

omit ho in
/-- The run's events up to a point of `main`'s `putchar` attempts are a
prefix of the run. -/
theorem runPrefix_of {fa : Nat} {ops : List EnvOp} {lo top : Nat} {p : List Event} (h : WritesPre output.toList p) :
    RunPrefix {} output (.callIn fa [] ops lo top :: p) := by
  obtain ⟨evs, hw, ⟨t, ht⟩⟩ := h.extend
  refine ⟨_, ⟨fa, ops, lo, top, _, evs, fun _ => none, [], hw.seg (by simp) F.bytes _, flatten_map_singleton _, rfl⟩,
    ⟨t ++ [.retOut (some (.mk 32 0)) fun _ => none, .exit 0 []], by rw [← ht]; simp⟩⟩

omit ho in
theorem returned_of {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {sn : Snapshot}
    (hw : Writes output.toList evs) :
    Returned {} output (.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]) :=
  ⟨fa, ops, lo, top, _, evs, sn, hw.seg (by simp) F.bytes _, flatten_map_singleton _, rfl⟩

/-- **After the top-level call returned 0**: the waiting state is final
(the trace may end there, at the return, with no `exit`: the environment
stopped), and its only other successors record the `.exit 0` response
(then `.halted`) or a breach of the environment's contract. -/
theorem reach_returned {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {sn : Snapshot}
    {m : Mem} (hw : Writes output.toList evs) :
    Reach (openLTS (linkOf units os) (envW units os syms A)) (fun c => RunPrefix {} output c.2) (WaitS output)
      (Done output) (.wait [] m, .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]) := by
  refine .wait (.inr ⟨⟨m, rfl⟩, .inr (returned_of F hw)⟩)
    ⟨_, ⟨fa, ops, lo, top, _, evs, sn, [], hw.seg (by simp) F.bytes _, flatten_map_singleton _, rfl⟩,
      ⟨[.exit 0 []], by simp⟩⟩ (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top F ho (fun _ _ _ _ _ h => by simp at h) hs with ⟨ev, rfl, rfl⟩ | ⟨hnil, -⟩ |
    ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · simp at hnil
  · rw [show Event.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn] =
      (.callIn fa [] ops lo top :: evs) ++ [.retOut (some (.mk 32 0)) sn] by simp] at hlast
    obtain ⟨-, h₂⟩ := List.append_inj' hlast rfl
    simp only [List.cons.injEq, Event.retOut.injEq, Option.some.injEq, AbiVal.mk.injEq, true_and, and_true] at h₂
    obtain ⟨rfl, -⟩ := h₂
    refine .done ⟨rfl, fa, ops, lo, top, _, evs, sn, ops', hw.seg (by simp) F.bytes _, flatten_map_singleton _, ?_⟩
    rw [hlog]; simp

/-- **`main` returns 0 to the environment**, from any activation of
`main` with no result object (`hd`) whose memory is sound once its
scopes end. -/
theorem reach_ret {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {m : Mem} {k : Cont} {a : Act}
    (hw : Writes output.toList evs) (ha : a.fn = F.mainDecl) (hd : a.resDest = none)
    (hok' : MemOK (m.freeAll k.scopes)) :
    Reach (openLTS (linkOf units os) (envW units os syms A)) (fun c => RunPrefix {} output c.2) (WaitS output)
      (Done output) (.ret (.int 0) k a [] m, .callIn fa [] ops lo top :: evs) := by
  have hty : a.fn.type.ret.ty.nonAtomic = .int .int := by rw [ha]; exact ret_int F ho
  have hta : ToAbiRet (linkOf units os) ((linkOf units os).comps a.unit) ((linkOf units os).enums a.unit) m
      a.fn.type.ret.ty.nonAtomic (.int 0) m (some (.mk 32 0)) := by
    rw [hty]; exact .val (.int (n := 4) rfl)
  have hxc : (m.freeAll k.scopes).ExposeClosure [.int 0] (m.freeAll k.scopes) :=
    .done fun b blk' hr hb' => hok'.envClosed b blk' (reachable_ints hr) hb'
  obtain ⟨sn, hsn⟩ := VerifiedCC.Proof.CStep.snapOK_exists hok'.minv
  refine .step ((runPrefix_of F (.done hw))) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) (by simp [openLTS])
    ⟨_, (_, _), .retOut (fun _ _ _ _ _ h => nomatch h) hd hta hxc hsn, rfl⟩ fun l c' hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  subst hlog
  cases hs with
  | @retOut _ _ _ _ _ _ _ _ sn' _ _ hta' hxc' _ =>
    rw [hty] at hta'
    cases hta' with
    | val ha =>
      cases ha with
      | int hsz =>
        rw [show scalarSize (linkOf units os).target (.int .int) = some 4 from rfl] at hsz
        cases hsz
        obtain rfl := exposeClosure_ints (by simp) hok'.envClosed hxc'
        simpa [recordEv] using reach_returned F ho (fa := fa) (ops := ops) (lo := lo) (top := top) (sn := sn')
          (m := (m.freeAll k.scopes).recordRet) hw
  | retOutUB _ _ _ _ hno => exact absurd ⟨_, _, hta⟩ hno
  | retOutShareUB _ _ _ _ hno => exact absurd ⟨_, _, _, hta, hxc⟩ hno
  | retOutMem _ h | retOutMemShareUB _ h | retOutMemGone _ h => exact nomatch hd.symm.trans h
  | retNoreturnUB h => exact absurd (ha ▸ h) (F.noreturn os ho)

/-- The states at `main`'s return, after the trace `log₀ ++ evs` of a
write of `output`. -/
def RetQ (log₀ : List Event) (c : State × List Event) : Prop :=
  ∃ (evs : List Event) (m : Mem) (k : Cont) (a : Act), c = (.ret (.int 0) k a [] m, log₀ ++ evs) ∧ Writes output.toList evs ∧ a.fn = F.mainDecl ∧
    a.resDest = none ∧ MemOK (m.freeAll k.scopes)

omit F ho in
theorem putW_not_top {c : State × List Event} (h : PutW c) : ∀ m, c.1 ≠ .wait [] m := by
  intro m hm
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, h⟩, -⟩ := h
  rw [h] at hm; cases hm

/-- **`main`'s run, in the world's environment**, from its entry after
the call in, to its return: `Facts.main`'s derivation, which waits only
in calls of `putchar` (`Reach.tl`). -/
theorem reach_main {m₁ : Mem} {f : Nat} {ops : List EnvOp} {lo top : Nat} (hpre : F.Pre os A m₁) (hok₁ : MemOK m₁) :
    Reach (openLTS (linkOf units os) (envW units os syms A)) (fun c => RunPrefix {} output c.2) PutW
      (RetQ F [.callIn f [] ops lo top])
      (.stmt F.mainBody.body (.endBlock [] .stop) (Act.start F.mainUnit F.mainDecl F.mainBody) [] m₁,
        [.callIn f [] ops lo top]) := by
  have h := F.main os ho A [.callIn f [] ops lo top] (P := fun tr => RunPrefix {} output tr) (W := PutW)
    (Q := RetQ F [.callIn f [] ops lo top]) hpre hok₁ (fun _ h => h)
    (fun p hp => by simpa using runPrefix_of F (fa := f) (ops := ops) (lo := lo) (top := top) hp)
    fun evs m k a hw ha hd hok₂ => .done ⟨evs, m, k, a, rfl, hw, ha, hd, hok₂⟩
  rw [env_eq] at h
  rw [envW, envOf_eq]
  exact Reach.tl (fun _ h => putW_not_top h) h

/-- **From a startup memory**, every execution calls `main` in, which
makes the calls of `putchar` for `output` and returns 0, and the trace
ends with the `.exit 0` response (module documentation), unless the
environment stops it first as `Outcome` allows. The startup memory's
recorded comparisons are `cs`, which name only the startup blocks of the
symbols and string literals (`hcs`) and leave a placement (`hpl`);
`main`'s block is at `syms "main"` (`hb`, `hblk`, `hadr`). -/
theorem reach_init {m : Mem} (hm : InitMem (linkOf units os) m) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow F.blocks c.p ∧ PtrBelow F.blocks c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl)
    {b : Nat} {blk : Block} (hb : (linkOf units os).syms[b]? = some ⟨none, "main"⟩) (hblk : m.blocks b = some blk)
    (hadr : blk.addr = some (syms "main")) :
    Reach (openLTS (linkOf units os) (envW units os syms A)) (fun c => RunPrefix {} output c.2) (WaitS output)
      (Done output) (.wait [] { m with constraints := cs }, []) := by
  have hok := F.memOK_start os ho hm hcs hpl
  obtain ⟨evs₀, hw₀⟩ := Writes.exists_ output.toList
  refine .wait (.inr ⟨⟨_, rfl⟩, .inl rfl⟩)
    ⟨_, ⟨0, [], 0, 0, _, evs₀, fun _ => none, [], hw₀.seg (by simp) F.bytes _, flatten_map_singleton _, rfl⟩,
      List.nil_prefix⟩ (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top F ho (fun ops m₁ u d body _ hops hr ht => callIn_target F ho hm hok hops hr hb hblk hadr ht) hs with
    ⟨ev, rfl, rfl⟩ | ⟨-, f, ops, lo, top, m₁, rfl, hr, hops, rfl⟩ | ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · subst hlog
    refine ((reach_main F ho (F.start os ho A hm hok hops hr) (hok.envOps hops hr)).weaken (fun _ h => h)
      (fun c h => .inl h)).bind ?_
    rintro q ⟨evs, m₂, k, a, rfl, hw, ha, hd, hok₂⟩
    exact reach_ret F ho hw ha hd hok₂
  · simp at hlast

end

/-! ### The library calls -/

omit F in
theorem Seg.extCall_putchar {h : List Event} {outs : List (List Char)} {tr : List Event} (hs : Seg {} h outs tr)
    {f : String} {args : List AbiVal} {sp : Nat} (he : Event.extCall f args sp ∈ tr) : f = "putchar" := by
  induction hs with
  | nil => cases he
  | @out h fn args' sp' v ops piece outs tr hfn _ _ _ ih =>
    simp only [List.mem_cons] at he
    rcases he with he | he | he
    · cases he; simp only [List.mem_singleton] at hfn; subst hfn; rfl
    · cases he
    · exact ih he

omit F in
theorem RunPrefix.extCall_putchar {tr : List Event} (h : RunPrefix {} output tr) {f : String} {args : List AbiVal}
    {sp : Nat} (he : Event.extCall f args sp ∈ tr) : f = "putchar" := by
  obtain ⟨full, ⟨fa, ops, lo, top, outs, evs, sn, ops', hs, -, rfl⟩, hp⟩ := h
  have he' := hp.subset he
  simp only [List.cons_append, List.mem_cons, List.mem_append, reduceCtorEq, false_or, or_false] at he'
  rcases he' with he' | he'
  · exact Top.Seg.extCall_putchar hs he'
  · cases he'

omit F in
/-- **The library calls of a derivation of the run are the world's**:
from a state with a derivation of the run (`Run.Reach` with the
invariant `RunPrefix {} out`), every external call an execution reaches
is a call of `putchar`. -/
theorem callsOK_of_reach {L : Linked} {syms : String → Nat} {A : Nat → Prop} {c₀ : State × List Event}
    (h : Reach (openLTS L (envOf {} L syms A)) (fun c => RunPrefix {} output c.2) (WaitS output) (Done output) c₀) :
    CallsOK L {} syms A c₀ := by
  intro tr c hst
  refine ⟨fun cs hcs => ?_, fun _ _ _ => trivial⟩
  obtain ⟨abis, stk, m, hstep⟩ := Top.ExtCallAt.step hcs
  have hst' := hst.trans (Star.single hstep)
  have hbad : ∀ s₁ l s₂, (openLTS L (envOf {} L syms A)).envBad s₁ → ¬ (openLTS L (envOf {} L syms A)).step s₁ l s₂ :=
    fun _ _ _ hb => envBad_no_step hb
  have hQ : ∀ q l s', Done output q → ¬ (openLTS L (envOf {} L syms A)).step q l s' := fun _ _ _ hq => done_no_step hq
  have hI : RunPrefix {} output (c.2 ++ [.extCall cs.sym abis 0]) := by
    rcases Reach.star hbad hQ h hst' with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq => obtain ⟨hs, -⟩ := hq; cases hs
      | wait _ hi => exact hi
      | step hi => exact hi
    · simp [openLTS] at he
  have := Top.RunPrefix.extCall_putchar hI (List.mem_append_right _ (List.mem_singleton_self _))
  exact ⟨.putchar, List.mem_singleton_self _, this.symm, trivial⟩

/-! ### The full descriptions -/

/-- **The full description**: the link is well formed, the world fits,
the fact is not vacuous (`realizable`), no undefined behaviour, the
library calls are the world's, and every behaviour is the run attempting
every character of `output`, in order (each call answered as the
contract allows, `EOF` included), or one of the environment's stops,
breaches and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run (realizable : ∀ os, UnitOpts os units → Realizable (linkOf units os) {}) :
    CSpecOf units {} (Outcome {} output) := by
  intro os ho
  refine ⟨F.wf os ho, F.worldFits os ho, realizable os ho, fun A c₀ syms hi hsy => ?_⟩
  obtain ⟨_, hlog, m, hm, hst⟩ := hi
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    obtain ⟨b, blk, hb, hblk, hadr⟩ := hsy m rfl "main" (by simp [World.names])
    have hR := reach_init F ho (A := A) (syms := syms) hm (cs := m.constraints)
      (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed hb hblk hadr
    have ⟨hsafe, hb'⟩ := outcome_of_reach rfl hR
    exact ⟨hsafe, callsOK_of_reach hR, hb'⟩
  · exact absurd (F.startupOK os ho m) hno

omit F in
/-- The image's placement facts name only the startup blocks of the
symbols. -/
theorem pins_below {us : List (Compile.Opts × Ast.Program)} (L : VerifiedCC.Target.Link.Linked) :
    ∀ c ∈ pins Target.x86_64_linux us L,
      PtrBelow ((srcOf Target.x86_64_linux us).syms.length + (srcOf Target.x86_64_linux us).strs.length) c.p ∧
        PtrBelow ((srcOf Target.x86_64_linux us).syms.length + (srcOf Target.x86_64_linux us).strs.length) c.q := by
  intro c hc
  unfold pins at hc
  obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨l, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨a, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have hlt := (List.mem_zipIdx hsb).2.1
  rw [Linked.statics_length] at hlt
  refine ⟨?_, trivial⟩
  show b < (srcOf Target.x86_64_linux us).syms.length + (srcOf Target.x86_64_linux us).strs.length
  omega

omit F in
open VerifiedCC.Target in
/-- **`main`'s block is at the link's address of `main`** in the image's
start: the startup memory reveals it (it is exported), and the image
places each revealed block at its label's address (`ImageMem`). -/
theorem symsAt_of_imageStart {os : List Compile.Opts} (hmain : (⟨none, "main"⟩ : Sym) ∈ (linkOf units os).syms)
    {L : Link.Linked} {s₀ : MachineState} {c₀ : C.State × List C.Event}
    (hs : ImageStart Target.x86_64_linux (os.zip units) L s₀ c₀) :
    SymsAt (linkOf units os) {} c₀ (fun s => (Open.addrNat L s).getD 0) := by
  obtain ⟨-, -, m, hm, hi, hst⟩ := hs
  intro m' hm' s hs'
  simp only [World.names, List.mem_singleton] at hs'; subst hs'
  have hc : c₀.1 = .wait [] (pin Target.x86_64_linux (os.zip units) L m) := by
    rcases hst with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [h] at hm'; cases hm'
  rw [hc] at hm'; cases hm'
  obtain ⟨b, hb⟩ := List.getElem?_of_mem hmain
  obtain ⟨blk, hblk, -, -, -, -⟩ := hm.blocks b _ hb
  have hsh : blk.shared = true := (hm.sharedIff b blk hblk).2 (.sym hb rfl)
  have hrev := hm.revealed b blk hblk
  rw [hsh] at hrev
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hrev
  have hst : (linkOf units os).statics[b]? = some ⟨none, "main"⟩ := by
    unfold Linked.statics; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb
  obtain ⟨l, hl, hal⟩ := hi.2.1 b _ blk a hst hblk ha
  simp only [imageLabel, Option.some.injEq] at hl; subst hl
  exact ⟨b, blk, hb, hblk, by rw [ha]; show some a = some ((Open.addrNat L "main").getD 0); rw [hal]; rfl⟩

open VerifiedCC.Target in
/-- **From every initial state matching the loaded image**, no undefined
behaviour, the library calls are the world's, and every behaviour has
the outcome `Common.Outcome {} output`. -/
theorem image_outcome {os : List Compile.Opts} (ho : UnitOpts os units) {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : Label} {L : Link.Linked} {st : Link.Linked.Stack} {s₀ : MachineState}
    {A : Nat → Prop} {c₀ : C.State × List C.Event} {prof : Link.Profile}
    (hL : LinkedFrom Compile.compileObj (os.zip units) bases foreign envRet L prof)
    (hld : Open.LinkLoaded L st (ifaceOf Target.x86_64_linux (os.zip units)) s₀ prof)
    (hs : ImageStart Target.x86_64_linux (os.zip units) L s₀ c₀) :
    Safe (C.openLTS (linkOf units os) (envW units os (fun s => (Open.addrNat L s).getD 0) A)) c₀ ∧
      CallsOK (linkOf units os) {} (fun s => (Open.addrNat L s).getD 0) A c₀ ∧
      ∀ b, Behaves (C.openLTS (linkOf units os) (envW units os (fun s => (Open.addrNat L s).getD 0) A)) c₀ b →
        Outcome {} output b := by
  obtain ⟨-, -, -, -, -, -, hmain, -⟩ := mainFits F ho
  have hsy := symsAt_of_imageStart hmain hs
  obtain ⟨hwf, hlog, m, hm, hi, hst⟩ := hs
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    obtain ⟨b, blk, hb, hblk, hadr⟩ := hsy _ rfl "main" (by simp [World.names])
    have hcs : ∀ c ∈ pins Target.x86_64_linux (os.zip units) L ++ m.constraints,
        PtrBelow F.blocks c.p ∧ PtrBelow F.blocks c.q := by
      intro c hc
      rw [hm.constraints, List.append_nil] at hc
      rw [← F.blocks_eq os ho]
      exact pins_below L c hc
    have hR := reach_init F ho (A := A) (syms := fun s => (Open.addrNat L s).getD 0) hm hcs
      (Main.pin_consistent hL hwf hld hm hi) hb hblk hadr
    have ⟨hsafe, hb'⟩ := outcome_of_reach rfl hR
    exact ⟨hsafe, callsOK_of_reach hR, hb'⟩
  · exact absurd (F.startupOK os ho _) hno

open VerifiedCC.Target in
/-- **The full description, for the machine code**: as `MachineSpecOf`,
with the outcome `Common.Outcome {} output` for the fact. -/
theorem machine_run : MachineSpecOf units {} (Outcome {} output) := by
  intro os prof bases foreign envRet L st s₀ A ho hL hld hfp
  obtain ⟨c₀, hst, hb⟩ := compile_safe prof (envW units os (fun s => (Open.addrNat L s).getD 0) A) (os.zip units)
    bases foreign envRet L st s₀ hL (F.wf os ho) hld hfp fun _ hc => (image_outcome F ho hL hld hc).1
  refine ⟨c₀, hst, (image_outcome F ho hL hld hst).2.1, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hrel⟩ := hb bt hbt
  exact ⟨bs, hbs, (image_outcome F ho hL hld hst).2.2 bs hbs, hrel⟩

end TrackerTheorems.Top
