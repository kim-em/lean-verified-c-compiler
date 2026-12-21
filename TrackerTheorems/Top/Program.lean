/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Outcome
import TrackerTheorems.Top.Startup
import TrackerTheorems.Says
import Main.PinConsistent
import VerifiedCC.C.RevealSharedFacts

/-!
# The full description of a whole program, from its facts

For a whole program that is the one unit `program`, meant to write
`output` with `putchar` from `main`, the full descriptions of the
sample theorems, `c_run : CSpecOf program (Outcome output)` and
`machine_run : MachineSpecOf program (Outcome output)`, follow from the
program's facts (`Facts`, or the weaker `FactsM`, with `c_runM` and
`machine_runM`):
* its link: `main`'s declaration and body (no parameters, none
  volatile, returning `int`, not `_Noreturn`), `main` the only
  definition with no parameters (`Facts.funDefIn_main`) or, for a
  program with a static function of no parameters, the only one with no
  parameters the environment can call in to at `main`'s entry
  (`FactsM.callIn_main`, from `Top.callIn_ext_after`), the startup
  defined (`StartupOK`), the link well formed (`C.Linked.WF`), and the
  number of startup blocks of its symbols and string literals;
* its startup memory: a startup memory with recorded comparisons that
  name only those blocks is one the proofs start from
  (`Facts.memOK_start`), and the environment's operations before the
  call in, which read nothing, leave a memory with `main`'s precondition
  (`Facts.start`, with `Facts.Pre` the program's choice: `Top.Startup`
  has the lemmas for its function blocks);
* `main`'s proof: from its entry, with that precondition, every
  execution reaches its `return 0` having made the calls of `putchar`
  for `output` (`Facts.main`).

With the environment in control and nothing pending, its only steps
(`step_top`) break its contract, call `main` in (with no arguments:
`callIn_main`), or, once `main` has returned, respond with `.exit`
carrying `main`'s value (the modeled response, not a promise that the
process ended). So every execution from a startup memory calls `main`,
which makes the calls of `putchar` for `output`, returns 0 to the
environment (`reach_ret`), and ends with the `.exit 0` response
(`reach_returned`), unless the environment breaks its contract, stops
at the top level (before the call in, or at the return), or idles in a
call of `putchar` (`reach_init`, a derivation of `Run.Reach`); the
behaviours are then classified by the states it passes
(`Top.outcome_of_reach`): that is `c_run`. `machine_run` is from
`Main.compile_safe` and `reach_init`, not `c_run` itself: the image's
start has placement facts recorded (`Main.pin`) that `C.openInit`'s does
not, which name only the startup blocks of the symbols (`pins_below`)
and leave a placement (`Main.pin_consistent`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- The linked program of the one unit `program`, compiled with options
`o`. -/
abbrev linkedOf (program : Ast.Program) (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- **The facts of a whole program meant to write `output`**, all but
the one about the calls in (`Facts`, `FactsM`; module documentation). -/
structure Core (program : Ast.Program) (output : String) where
  /-- `main`'s declaration. -/
  mainDecl : FunctionDecl
  /-- `main`'s body. -/
  mainBody : FunctionBody
  /-- The number of the startup blocks of the symbols and string literals. -/
  blocks : Nat
  blocks_eq : ∀ o, (linkedOf program o).syms.length + (linkedOf program o).strs.length = blocks
  ret_int : mainDecl.type.ret.ty.nonAtomic = .int .int
  params : mainBody.params.toList = []
  vol : hasVolParam mainBody = false
  noreturn : ∀ o, ¬ (linkedOf program o).NoreturnFn mainDecl
  startupOK : ∀ o m, StartupOK (linkedOf program o) m
  wf : ∀ o, (linkedOf program o).WF
  /-- A startup memory, with recorded comparisons `cs` that name only the
  startup blocks of the symbols and string literals and leave a
  placement, is one the proofs start from. -/
  memOK_start : ∀ o {m : Mem} {cs : List PlaceCon}, InitMem (linkedOf program o) m →
    (∀ c ∈ cs, PtrBelow blocks c.p ∧ PtrBelow blocks c.q) → (∃ pl, Consistent { m with constraints := cs } pl) →
      MemOK { m with constraints := cs }
  /-- `main`'s precondition on the memory at its entry, in the
  environment `env A`. -/
  Pre : Compile.Opts → (Nat → Prop) → Mem → Prop
  /-- **The memory at `main`'s entry**: the environment's operations on
  a startup memory, which read nothing, leave one with `main`'s
  precondition. -/
  start : ∀ o A {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}, InitMem (linkedOf program o) m →
    MemOK { m with constraints := cs } → Mem.EnvOps A { m with constraints := cs } ops m₁ → Libc.NoReads ops →
      Pre o A m₁
  /-- **`main`'s proof**: from its entry, with its precondition, every
  execution reaches its `return 0` having made the calls of `putchar`
  for `output` (the continuation, with any activation of `main` and a
  memory sound once its scopes end), through states whose traces are
  the calls made so far (`hP`), or waits as allowed (`PutW`). -/
  main : ∀ o A {m₀ : Mem} (log₀ : List Event) {P : List Event → Prop} {W Q : State × List Event → Prop},
    Pre o A m₀ → MemOK m₀ → (∀ c, PutW c → W c) → (∀ p, WritesPre output.toList p → P (log₀ ++ p)) →
    (∀ evs m k (a : Act), Writes output.toList evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS (linkedOf program o) (env A)) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
    Reach (openLTS (linkedOf program o) (env A)) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start 0 mainDecl mainBody) [] m₀, log₀)

/-- **The facts of a whole program meant to write `output`** from which
its full descriptions follow (module documentation), with `main` the
only definition with no parameters. -/
structure Facts (program : Ast.Program) (output : String) extends Core program output where
  /-- `main` is the only definition with no parameters. -/
  funDefIn_main : ∀ o {u : Nat} {f : String} {d : FunctionDecl} {body : FunctionBody},
    (linkedOf program o).funDefIn u f = some (d, body) → body.params.toList = [] →
      u = 0 ∧ d = mainDecl ∧ body = mainBody

/-- **The facts of a whole program meant to write `output`**, with the
calls in stated of the memory they are made in: from a startup memory,
after the environment's operations before the call in, which read
nothing, the only definition with no parameters the environment can call
(`CallInTarget`: its block shared, so a static definition whose address
never escaped is not among them) is `main`'s. `Facts` gives them
(`Facts.toM`), for a program whose only definition with no parameters is
`main`'s. -/
structure FactsM (program : Ast.Program) (output : String) extends Core program output where
  /-- The only definition with no parameters the environment can call in
  to, from a startup memory, is `main`'s. -/
  callIn_main : ∀ o A {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem} {fa u : Nat} {d : FunctionDecl}
    {body : FunctionBody}, InitMem (linkedOf program o) m → MemOK { m with constraints := cs } →
    Mem.EnvOps A { m with constraints := cs } ops m₁ → Libc.NoReads ops →
    CallInTarget (linkedOf program o) m₁ fa u d body → body.params.toList = [] →
      u = 0 ∧ d = mainDecl ∧ body = mainBody

/-- `Facts` give `FactsM`: a definition the environment can call in to
is a definition. -/
def Facts.toM {program : Ast.Program} {output : String} (F : Facts program output) : FactsM program output where
  toCore := F.toCore
  callIn_main o _ _ _ _ _ _ _ _ _ _ _ _ _ ht hp := by
    unfold CallInTarget at ht
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    exact F.funDefIn_main o hdef hp

theorem ofAbiList_nil {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {ts : List CType}
    {vs : List Val} (h : OfAbiList T cs es m ts [] m' vs) : ts = [] ∧ m' = m ∧ vs = [] := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem bindParams_nil {L : Linked} {a a' : Act} {m m' : Mem} {vs : List Val} {bs : List BlockId}
    (h : BindParams L a m [] vs a' m' bs) : vs = [] ∧ a' = a ∧ m' = m ∧ bs = [] := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {program : Ast.Program} {output : String} (F : Facts program output)
include F

/-- **The callee of a call in with no arguments is `main`.** -/
theorem callIn_main {o : Compile.Opts} {m₁ : Mem} {f u : Nat} {d : FunctionDecl} {body : FunctionBody} {m₂ : Mem} {vs : List Val}
    (ht : CallInTarget (linkedOf program o) m₁ f u d body)
    (hof : OfAbiList (linkedOf program o).target ((linkedOf program o).comps u) ((linkedOf program o).enums u) m₁
      (body.params.toList.map (·.incoming.ty.nonAtomic)) [] m₂ vs) :
    u = 0 ∧ d = F.mainDecl ∧ body = F.mainBody ∧ m₂ = m₁ ∧ vs = [] := by
  unfold CallInTarget at ht
  obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
  obtain ⟨hts, rfl, rfl⟩ := ofAbiList_nil hof
  obtain ⟨rfl, rfl, rfl⟩ := F.funDefIn_main o hdef (List.map_eq_nil_iff.1 hts)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `callIn_main`, from the call in's arguments (`InArgs`): with no
arguments there is no result object. -/
theorem callIn_main_in {o : Compile.Opts} {m₁ : Mem} {f u : Nat} {d : FunctionDecl} {body : FunctionBody} {m₂ : Mem} {vs : List Val}
    {dest : Option Ptr} (ht : CallInTarget (linkedOf program o) m₁ f u d body)
    (hin : InArgs (linkedOf program o) m₁ u d body [] m₂ vs dest) :
    u = 0 ∧ d = F.mainDecl ∧ body = F.mainBody ∧ m₂ = m₁ ∧ vs = [] ∧ dest = none := by
  obtain ⟨hof, rfl⟩ := hin.nil
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := callIn_main F ht hof
  exact ⟨h₁, h₂, h₃, h₄, h₅, rfl⟩

end

variable {program : Ast.Program} {output : String} (F : FactsM program output)
include F

section
variable {o : Compile.Opts} {A : Nat → Prop}

omit F in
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

/-- **The steps at the top level** (module documentation). -/
theorem step_top {log : List Event} {m : Mem} {l : Option Event} {s : State}
    (hs : Step (linkedOf program o) (env A) log (.wait [] m) l s)
    (hci : log = [] → ∀ {ops : List EnvOp} {m₁ : Mem} {fa u : Nat} {d : FunctionDecl} {body : FunctionBody},
      m.EnvOps A ops m₁ → Libc.NoReads ops → CallInTarget (linkedOf program o) m₁ fa u d body →
        body.params.toList = [] → u = 0 ∧ d = F.mainDecl ∧ body = F.mainBody) :
    (∃ ev, l = some ev ∧ s = .envWrong) ∨
      (log = [] ∧ ∃ f ops lo top m₁, l = some (.callIn f [] ops lo top) ∧ Libc.NoReads ops ∧ m.EnvOps A ops m₁ ∧
        s = .stmt F.mainBody.body (.endBlock [] .stop) (Act.start 0 F.mainDecl F.mainBody) [] m₁) ∨
      ∃ st ops, l = some (.exit st ops) ∧ (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 st)) sn]) ∧ s = .halted := by
  have harea : (env A).area [] = A :=
    funext fun _ => propext ⟨fun h => h.elim id fun ⟨_, hc, _⟩ => by simp [activeCalls] at hc, .inl⟩
  -- The callee of a call in with no arguments is `main`, with no result object.
  have hmain : ∀ {ops : List EnvOp} {m₁ m₂ : Mem} {fa u : Nat} {d : FunctionDecl} {body : FunctionBody}
      {vs : List Val} {dest : Option Ptr}, log = [] → m.EnvOps ((env A).area log) ops m₁ → Libc.NoReads ops →
      CallInTarget (linkedOf program o) m₁ fa u d body →
      InArgs (linkedOf program o) m₁ u d body [] m₂ vs dest →
      u = 0 ∧ d = F.mainDecl ∧ body = F.mainBody ∧ m₂ = m₁ ∧ vs = [] ∧ dest = none := by
    intro ops m₁ m₂ fa u d body vs dest hl hops hnr ht hin
    subst hl
    obtain ⟨hof, rfl⟩ := hin.nil
    obtain ⟨hts, rfl, rfl⟩ := ofAbiList_nil hof
    obtain ⟨rfl, rfl, rfl⟩ := hci rfl (harea ▸ hops) hnr ht (List.map_eq_nil_iff.1 hts)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hs with
  | callIn hok ht _ hops hof _ hbind =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    obtain ⟨hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmain rfl hops hnr ht hof
    rw [F.params] at hbind
    obtain ⟨-, rfl, rfl, rfl⟩ := bindParams_nil hbind
    exact .inr (.inl ⟨rfl, _, _, _, _, _, rfl, hnr, harea ▸ hops, rfl⟩)
  | callInVol hok ht _ hops hof hvol =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    obtain ⟨hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmain rfl hops hnr ht hof
    rw [F.vol] at hvol; cases hvol
  | callInUB hok ht _ hops hof hno =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    obtain ⟨hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmain rfl hops hnr ht hof
    rw [F.params] at hno
    exact absurd ⟨_, _, _, .nil⟩ hno
  | exit hok =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog] at hok
    obtain ⟨pre, sn, hl⟩ := hok.1
    obtain ⟨pre', hl'⟩ := eraseLog_eq_snoc_retOut hl
    exact .inr (.inr ⟨_, _, rfl, VerifiedCC.Proof.CStep.histViewOf_snoc_retOut hl', rfl⟩)
  | abort hok => simp [ContractOK, env, Libc.hostedTop, Event.erase] at hok
  | envBad => exact .inl ⟨_, rfl, rfl⟩
  | asmBad => exact .inl ⟨_, rfl, rfl⟩
  | @envPlaceUB _ _ ev ops hro hok _ hpf =>
    cases ev <;> simp only [envRespOps, reduceCtorEq, Option.some.injEq] at hro <;> subst hro <;>
      simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    · exact absurd hpf (not_envPlaceFail hok.2.2)
    · exact absurd hpf (not_envPlaceFail hok.2)

omit F in
/-- The run's events up to a point of `main`'s `putchar` attempts are a
prefix of the run. -/
theorem runPrefix_of {fa : Nat} {ops : List EnvOp} {lo top : Nat} {p : List Event} (h : WritesPre output.toList p) :
    RunPrefix output (.callIn fa [] ops lo top :: p) := by
  obtain ⟨evs, hw, ⟨t, ht⟩⟩ := h.extend
  exact ⟨_, ⟨fa, ops, lo, top, evs, fun _ => none, [], hw, rfl⟩, ⟨t ++ [.retOut (some (.mk 32 0)) fun _ => none, .exit 0 []],
    by rw [← ht]; simp⟩⟩

/-- **After the top-level call returned 0**: the waiting state is final
(the trace may end there, at the return, with no `exit`: the environment
stopped), and its only other successors record the `.exit 0` response
(then `.halted`) or a breach of the environment's contract. -/
theorem reach_returned {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {sn : Nat → Option (BitVec 8)}
    {m : Mem} (hw : Writes output.toList evs) :
    Reach (openLTS (linkedOf program o) (env A)) (fun c => RunPrefix output c.2) (WaitS output) (Done output)
      (.wait [] m, .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]) := by
  refine .wait (.inr ⟨⟨m, rfl⟩, .inr ⟨fa, ops, lo, top, evs, sn, hw, rfl⟩⟩)
    ⟨_, ⟨fa, ops, lo, top, evs, sn, [], hw, rfl⟩, ⟨[.exit 0 []], by simp⟩⟩ (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top F hs (fun h => by simp at h) with ⟨ev, rfl, rfl⟩ | ⟨hnil, -⟩ |
    ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · simp at hnil
  · rw [show Event.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn] =
      (.callIn fa [] ops lo top :: evs) ++ [.retOut (some (.mk 32 0)) sn] by simp] at hlast
    obtain ⟨-, h₂⟩ := List.append_inj' hlast rfl
    simp only [List.cons.injEq, Event.retOut.injEq, Option.some.injEq, AbiVal.mk.injEq, true_and, and_true] at h₂
    obtain ⟨rfl, -⟩ := h₂
    refine .done ⟨rfl, fa, ops, lo, top, evs, sn, ops', hw, ?_⟩
    rw [hlog]; simp

/-- **`main` returns 0 to the environment**, from any activation of
`main` with no result object (`hd`) whose memory is sound once its
scopes end. -/
theorem reach_ret {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {m : Mem} {k : Cont} {a : Act}
    (hw : Writes output.toList evs) (ha : a.fn = F.mainDecl) (hd : a.resDest = none)
    (hok' : MemOK (m.freeAll k.scopes)) :
    Reach (openLTS (linkedOf program o) (env A)) (fun c => RunPrefix output c.2) (WaitS output) (Done output)
      (.ret (.int 0) k a [] m, .callIn fa [] ops lo top :: evs) := by
  have hty : a.fn.type.ret.ty.nonAtomic = .int .int := by rw [ha]; exact F.ret_int
  have hta : ToAbiRet (linkedOf program o) ((linkedOf program o).comps a.unit) ((linkedOf program o).enums a.unit) m
      a.fn.type.ret.ty.nonAtomic (.int 0) m (some (.mk 32 0)) := by
    rw [hty]; exact .val (.int (n := 4) rfl)
  have hxc : (m.freeAll k.scopes).ExposeClosure [.int 0] (m.freeAll k.scopes) :=
    .done fun b blk' hr hb' => hok'.envClosed b blk' (reachable_ints hr) hb'
  obtain ⟨sn, hsn⟩ := VerifiedCC.Proof.CStep.snapOK_exists hok'.minv
  refine .step ((runPrefix_of (.done hw))) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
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
        rw [show scalarSize (linkedOf program o).target (.int .int) = some 4 from rfl] at hsz
        cases hsz
        obtain rfl := exposeClosure_ints (by simp) hok'.envClosed hxc'
        obtain rfl := hrs.eq_of_resolved hok'.sharedResolved
        simpa [recordEv] using reach_returned F (fa := fa) (ops := ops) (lo := lo) (top := top) (sn := sn')
          (m := (m.freeAll k.scopes).recordRet) hw
  | retOutRefused _ _ hta' hxc' hno =>
    rw [hty] at hta'
    cases hta' with
    | val ha =>
      cases ha with
      | int hsz =>
        obtain rfl := exposeClosure_ints (by simp) hok'.envClosed hxc'
        exact absurd ⟨_, .done hok'.sharedResolved⟩ hno
  | retOutUB _ _ _ _ hno => exact absurd ⟨_, _, hta⟩ hno
  | retOutShareUB _ _ _ _ hno => exact absurd ⟨_, _, _, hta, hxc⟩ hno
  | retOutMem _ h | retOutMemShareUB _ h | retOutMemGone _ h | retOutMemRefused _ h => exact nomatch hd.symm.trans h
  | retNoreturnUB h => exact absurd (ha ▸ h) (F.noreturn o)

/-- **From a startup memory**, every execution calls `main` in, which
makes the calls of `putchar` for `output` and returns 0, and the trace
ends with the `.exit 0` response (module documentation), unless the
environment stops it first as `Outcome` allows: before the call in, at
the return (the behaviour then ends there, with no `exit`: the end of a
modeled behaviour, not of the process), in a breach, or idling in a
call. The startup memory's recorded comparisons are `cs`, which name
only the startup blocks of the symbols and string literals (`hcs`) and
leave a placement (`hpl`). -/
theorem reach_init {m : Mem} (hm : InitMem (linkedOf program o) m) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow F.blocks c.p ∧ PtrBelow F.blocks c.q)
    (hpl : ∃ pl, Consistent { m with constraints := cs } pl) :
    Reach (openLTS (linkedOf program o) (env A)) (fun c => RunPrefix output c.2) (WaitS output) (Done output)
      (.wait [] { m with constraints := cs }, []) := by
  have hok := F.memOK_start o hm hcs hpl
  obtain ⟨evs₀, hw₀⟩ := Writes.exists_ output.toList
  refine .wait (.inr ⟨⟨_, rfl⟩, .inl rfl⟩) ⟨_, ⟨0, [], 0, 0, evs₀, fun _ => none, [], hw₀, rfl⟩, List.nil_prefix⟩
    (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top F hs (fun _ _ _ _ _ _ _ hops hr ht hp => F.callIn_main o A hm hok hops hr ht hp) with
    ⟨ev, rfl, rfl⟩ | ⟨-, f, ops, lo, top, m₁, rfl, hr, hops, rfl⟩ |
    ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · subst hlog
    exact F.main o A [.callIn f [] ops lo top] (F.start o A hm hok hops hr) (hok.envOps hops hr) (fun c h => .inl h)
      (fun p hp => by simpa using runPrefix_of hp) fun evs m₂ k a hw' ha hd hok₂ => reach_ret F hw' ha hd hok₂
  · simp at hlast

end

/-! ### The full descriptions -/

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of
the environment's stops, breaches and idles after a prefix of it
(`Common.Outcome`). -/
theorem c_runM : CSpecOf program (Outcome output) := by
  intro o A c₀ _ ⟨_, hlog, m, hm, hst⟩
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    exact outcome_of_reach rfl (reach_init F hm (cs := m.constraints)
      (fun c hc => by rw [hm.constraints] at hc; cases hc) hm.placed)
  · exact absurd (F.startupOK o m) hno

omit F in
/-- The image's placement facts name only the startup blocks of the
symbols. -/
theorem pins_below {o : Compile.Opts} (L : VerifiedCC.Target.Link.Linked) :
    ∀ c ∈ pins Target.x86_64_linux [(o, program)] L,
      PtrBelow ((linkedOf program o).syms.length + (linkedOf program o).strs.length) c.p ∧
        PtrBelow ((linkedOf program o).syms.length + (linkedOf program o).strs.length) c.q := by
  intro c hc
  unfold pins at hc
  obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨l, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨a, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have hlt := (List.mem_zipIdx hsb).2.1
  rw [Linked.statics_length] at hlt
  refine ⟨?_, trivial⟩
  show b < (srcOf Target.x86_64_linux [(o, program)]).syms.length + (srcOf Target.x86_64_linux [(o, program)]).strs.length
  omega

open VerifiedCC.Target in
/-- **From every initial state matching the loaded image**, no undefined
behaviour, and every behaviour has the outcome `Common.Outcome output`. -/
theorem image_outcome {o : Compile.Opts} {bases : List (List Nat)} {foreign : List Link.Component}
    {envRet : Label} {L : Link.Linked} {st : Link.Linked.Stack} {s₀ : MachineState} {A : Nat → Prop}
    {c₀ : C.State × List C.Event} {prof : Link.Profile}
    (hL : LinkedFrom Compile.compileObj [(o, program)] bases foreign envRet L prof)
    (hld : Open.LinkLoaded L st (ifaceOf Target.x86_64_linux [(o, program)]) s₀ prof)
    (hs : ImageStart Target.x86_64_linux [(o, program)] L s₀ c₀) :
    Safe (C.openLTS (linkedOf program o) (env A)) c₀ ∧
      ∀ b, Behaves (C.openLTS (linkedOf program o) (env A)) c₀ b → Outcome output b := by
  obtain ⟨hwf, hlog, m, hm, hi, hst⟩ := hs
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    have hcs : ∀ c ∈ pins Target.x86_64_linux [(o, program)] L ++ m.constraints,
        PtrBelow F.blocks c.p ∧ PtrBelow F.blocks c.q := by
      intro c hc
      rw [hm.constraints, List.append_nil] at hc
      rw [← F.blocks_eq o]
      exact pins_below L c hc
    exact outcome_of_reach rfl (reach_init F hm hcs (Main.pin_consistent hL hwf hld hm hi))
  · exact absurd (F.startupOK o _) hno

/-- **The full description, for the machine code**: as `MachineSpecOf`,
with the outcome `Common.Outcome output` for the fact. -/
theorem machine_runM : MachineSpecOf program (Outcome output) := by
  intro o prof bases foreign envRet L st s₀ A _ hL hld hfp
  obtain ⟨c₀, hst, hb⟩ := compile_safe prof (env A) [(o, program)] bases foreign envRet L st s₀ hL (F.wf o)
    hld hfp fun _ hc => (image_outcome F hL hld hc).1
  refine ⟨c₀, hst, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hrel⟩ := hb bt hbt
  exact ⟨bs, hbs, (image_outcome F hL hld hst).2 bs hbs, hrel⟩

omit F in
/-- **The full description**, from `Facts` (`c_runM`). -/
theorem c_run (F : Facts program output) : CSpecOf program (Outcome output) := c_runM F.toM

omit F in
/-- **The full description, for the machine code**, from `Facts`
(`machine_runM`). -/
theorem machine_run (F : Facts program output) : MachineSpecOf program (Outcome output) := machine_runM F.toM

end TrackerTheorems.Top
