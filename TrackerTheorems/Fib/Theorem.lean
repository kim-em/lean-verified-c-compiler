/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Whole

/-!
# fib: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome output`) and line 38 of `output`
(`output_line38`, computed with `fib` two at a time, `fibPair`). From a
startup memory, with the environment in
control and nothing pending, its only steps (`step_top`) break its
contract, call `main` in (with no arguments: `main` is the only
definition with none, `funDefIn_main`), or, once `main` has returned,
respond with `.exit` carrying `main`'s value (the modeled response, not
a promise that the process ended). So every execution from the start
calls `main` (`main_spec`, which makes the calls of `putchar` for
`output`, each answered as the contract allows), returns 0 to the
environment, and ends with the `.exit 0` response (`reach_init`, a derivation of
`Run.Reach`), unless the environment breaks its contract, stops while in
control, or idles in a call of `putchar`; the behaviours are then
classified by the states the derivation passes (`outcome_of_reach`):
that is `c_run`.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

/-- **A state waiting at the top level**, the environment in control
and nothing pending: before `main` is called in, or after it returned 0. -/
def TopW (c : State × List Event) : Prop :=
  (∃ m, c.1 = .wait [] m) ∧ (c.2 = [] ∨ Returned output c.2)

/-- The waiting states of the derivation: at the top level, or in a call
of `putchar`. -/
def WaitS (c : State × List Event) : Prop := PutW c ∨ TopW c

/-- The end of the run: the modeled final state `.halted`, after a trace
that is the run (`Run`, ending with the `.exit 0` response). -/
def Done (c : State × List Event) : Prop := c.1 = .halted ∧ Run output c.2

section
variable {o : Compile.Opts} {A : Nat → Prop}

theorem ofAbiList_nil {T : Target} {cs : Array Composite} {es : Array EnumInfo} {m m' : Mem} {ts : List CType}
    {vs : List Val} (h : OfAbiList T cs es m ts [] m' vs) : ts = [] ∧ m' = m ∧ vs = [] := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem bindParams_nil {L : Linked} {a a' : Act} {m m' : Mem} {vs : List Val} {bs : List BlockId}
    (h : BindParams L a m [] vs a' m' bs) : vs = [] ∧ a' = a ∧ m' = m ∧ bs = [] := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The callee of a call in with no arguments is `main`. -/
theorem callIn_main {m₁ : Mem} {f u : Nat} {d : FunctionDecl} {body : FunctionBody} {m₂ : Mem} {vs : List Val}
    (ht : CallInTarget (linked o) m₁ f u d body)
    (hof : OfAbiList (linked o).target ((linked o).comps u) ((linked o).enums u) m₁
      (body.params.toList.map (·.incoming.ty.nonAtomic)) [] m₂ vs) :
    u = 0 ∧ d = mainDecl ∧ body = mainBody ∧ m₂ = m₁ ∧ vs = [] := by
  unfold CallInTarget at ht
  obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
  obtain ⟨hts, rfl, rfl⟩ := ofAbiList_nil hof
  obtain ⟨rfl, rfl, rfl⟩ := funDefIn_main o hdef (List.map_eq_nil_iff.1 hts)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A trace whose erased form (`Event.eraseLog`, the witness erasure;
the contracts see it after the projection too, `histViewOf_snoc_retOut`
below) ends with a return ends with that return: a return has no
witness. -/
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
    (hs : Step (linked o) (env A) log (.wait [] m) l s) :
    (∃ ev, l = some ev ∧ s = .envWrong) ∨
      (log = [] ∧ ∃ f ops lo top m₁, l = some (.callIn f [] ops lo top) ∧ Libc.NoReads ops ∧ m.EnvOps A ops m₁ ∧
        s = .stmt mainBody.body (.endBlock [] .stop) (Act.start 0 mainDecl mainBody) [] m₁) ∨
      ∃ st ops, l = some (.exit st ops) ∧ (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 st)) sn]) ∧ s = .halted := by
  cases hs with
  | callIn hok ht _ hops hof _ hbind =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    obtain ⟨hl, rfl, hnr⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := callIn_main ht hof
    rw [mainBody_params] at hbind
    obtain ⟨-, rfl, rfl, rfl⟩ := bindParams_nil hbind
    have harea : (env A).area [] = A :=
      funext fun _ => propext ⟨fun h => h.elim id fun ⟨_, hc, _⟩ => by simp [activeCalls] at hc, .inl⟩
    exact .inr (.inl ⟨rfl, _, _, _, _, _, rfl, hnr, harea ▸ hops, rfl⟩)
  | callInVol hok ht _ _ hof hvol =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    obtain ⟨hl, rfl, -⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := callIn_main ht hof
    rw [mainBody_vol] at hvol; cases hvol
  | callInUB hok ht _ _ hof hno =>
    simp only [ContractOK, env, Libc.hostedTop, Event.erase, Event.eraseLog, List.map_eq_nil_iff] at hok
    obtain ⟨hl, rfl, -⟩ := hok
    obtain rfl := VerifiedCC.Proof.CStep.histViewOf_eq_nil.1 hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := callIn_main ht hof
    rw [mainBody_params] at hno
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

/-- The run's events up to a point of `main`'s writing are a prefix of
the run. -/
theorem runPrefix_of {fa : Nat} {ops : List EnvOp} {lo top : Nat} {p : List Event} (h : WritesPre output.toList p) :
    RunPrefix output (.callIn fa [] ops lo top :: p) := by
  obtain ⟨evs, hw, ⟨t, ht⟩⟩ := h.extend
  exact ⟨_, ⟨fa, ops, lo, top, evs, fun _ => none, [], hw, rfl⟩, ⟨t ++ [.retOut (some (.mk 32 0)) fun _ => none, .exit 0 []],
    by rw [← ht]; simp⟩⟩

/-- **After the top-level call returned 0**: the waiting state is final
(the trace may end there, at the return, with no `exit`: the environment
stopped), and its only other successors record the `.exit 0` response
(then `.halted`) or a breach of the environment's contract. -/
theorem reach_returned {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {sn : Nat → Option (BitVec 8)} {m : Mem}
    (hw : Writes output.toList evs) :
    Reach (openLTS (linked o) (env A)) (fun c => RunPrefix output c.2) WaitS Done
      (.wait [] m, .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]) := by
  refine .wait (.inr ⟨⟨m, rfl⟩, .inr ⟨fa, ops, lo, top, evs, sn, hw, rfl⟩⟩)
    ⟨_, ⟨fa, ops, lo, top, evs, sn, [], hw, rfl⟩, ⟨[.exit 0 []], by simp⟩⟩ (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top hs with ⟨ev, rfl, rfl⟩ | ⟨hnil, -⟩ | ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · simp at hnil
  · rw [show Event.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn] =
      (.callIn fa [] ops lo top :: evs) ++ [.retOut (some (.mk 32 0)) sn] by simp] at hlast
    obtain ⟨-, h₂⟩ := List.append_inj' hlast rfl
    simp only [List.cons.injEq, Event.retOut.injEq, Option.some.injEq, AbiVal.mk.injEq, true_and, and_true] at h₂
    obtain ⟨rfl, -⟩ := h₂
    refine .done ⟨rfl, fa, ops, lo, top, evs, sn, ops', hw, ?_⟩
    rw [hlog]; simp

/-- **`main` returns 0 to the environment.** -/
theorem reach_ret {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {m : Mem} {k : Cont} {bi : BlockId}
    (hw : Writes output.toList evs) (hok : MemOK m) (hsc : k.scopes = [bi])
    (hbi : ∃ blk, m.blocks bi = some blk ∧ blk.alive = true) :
    Reach (openLTS (linked o) (env A)) (fun c => RunPrefix output c.2) WaitS Done
      (.ret (.int 0) k (mainAct 0 bi) [] m, .callIn fa [] ops lo top :: evs) := by
  obtain ⟨blk, hb, hal⟩ := hbi
  have hok' : MemOK (m.freeAll k.scopes) := by rw [hsc]; exact hok.freeAll_one hb hal
  have hty : (mainAct 0 bi).fn.type.ret.ty.nonAtomic = .int .int := rfl
  have hta : ToAbiRet (linked o) ((linked o).comps (mainAct 0 bi).unit) ((linked o).enums (mainAct 0 bi).unit) m
      (mainAct 0 bi).fn.type.ret.ty.nonAtomic (.int 0) m (some (.mk 32 0)) := by
    rw [hty]; exact .val (.int (n := 4) rfl)
  have hxc : (m.freeAll k.scopes).ExposeClosure [.int 0] (m.freeAll k.scopes) :=
    .done fun b blk' hr hb' => hok'.envClosed b blk' (reachable_ints hr) hb'
  obtain ⟨sn, hsn⟩ := VerifiedCC.Proof.CStep.snapOK_exists hok'.minv
  refine .step ((runPrefix_of (.done hw))) (by simp [openLTS]) (by simp [openLTS]) (by simp [openLTS])
    (by simp [openLTS]) (by simp [openLTS])
    ⟨_, (_, _), .retOut (fun _ _ _ _ _ h => nomatch h) hta hxc hsn, rfl⟩ fun l c' hs => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  subst hlog
  cases hs with
  | @retOut _ _ _ _ _ _ _ _ sn' _ hta' hxc' _ =>
    rw [hty] at hta'
    cases hta' with
    | val ha =>
      cases ha with
      | int hsz =>
        rw [show scalarSize (linked o).target (.int .int) = some 4 from rfl] at hsz
        cases hsz
        obtain rfl := exposeClosure_ints (by simp) hok'.envClosed hxc'
        simpa [recordEv] using reach_returned (fa := fa) (ops := ops) (lo := lo) (top := top) (sn := sn') (m := (m.freeAll k.scopes).recordRet) hw
  | retOutUB _ _ _ hno => exact absurd ⟨_, _, hta⟩ hno
  | retOutShareUB _ _ _ hno => exact absurd ⟨_, _, _, hta, hxc⟩ hno
  | retNoreturnUB h => exact absurd h (mainDecl_noreturn o)

/-- A function's block at startup, kept by the environment's operations
that read nothing. -/
theorem fnBlock_after {m m₁ : Mem} {cs : List PlaceCon} {ops : List EnvOp} (hm : InitMem (linked o) m)
    (hok : MemOK { m with constraints := cs }) (he : Mem.EnvOps A { m with constraints := cs } ops m₁)
    (hr : Libc.NoReads ops) {b : Nat} {s : Sym} (hs : (linked o).syms[b]? = some s) :
    ∃ blk, m₁.blocks b = some blk ∧ blk.alive = true ∧
      ((∃ u f body, (linked o).funDefs s = [(u, f, body)] ∧ blk.kind = .function (some u) s.name) ∨
        ((linked o).funDefs s = [] ∧ blk.kind = .function none s.name)) := by
  obtain ⟨blk, hb, hal, -, -, hw, ho, hk⟩ := init_sym hm hs
  exact ⟨blk, (envOps_keep he hr hok.minv).1 b blk hb (.inl hw) ho, hal, hk⟩

/-- **From a startup memory**, every execution calls `main` in, which
makes the calls of `putchar` for `output` and returns 0, and the trace
ends with the `.exit 0` response (module documentation), unless the environment stops
it first as `Outcome` allows: before the call in, at the return (the
behaviour then ends there, with no `exit`: the end of a modeled
behaviour, not of the process), in a breach, or idling in a call. -/
theorem reach_init {m : Mem} (hm : InitMem (linked o) m) {cs : List PlaceCon}
    (hcs : ∀ c ∈ cs, PtrBelow 4 c.p ∧ PtrBelow 4 c.q) (hpl : ∃ pl, Consistent { m with constraints := cs } pl) :
    Reach (openLTS (linked o) (env A)) (fun c => RunPrefix output c.2) WaitS Done
      (.wait [] { m with constraints := cs }, []) := by
  have hok := memOK_start hm hcs hpl
  obtain ⟨evs₀, hw₀⟩ := Writes.exists_ output.toList
  refine .wait (.inr ⟨⟨_, rfl⟩, .inl rfl⟩) ⟨_, ⟨0, [], 0, 0, evs₀, fun _ => none, [], hw₀, rfl⟩, List.nil_prefix⟩
    (by simp [openLTS]) fun l c' hs _ he => ?_
  obtain ⟨hs, hlog⟩ := hs
  rcases c' with ⟨s', lg⟩
  simp only at hs hlog
  rcases step_top hs with ⟨ev, rfl, rfl⟩ | ⟨-, f, ops, lo, top, m₁, rfl, hr, hops, rfl⟩ | ⟨st, ops', rfl, ⟨pre, sn', hlast⟩, rfl⟩
  · exact absurd (by simp [openLTS]) he
  · subst hlog
    obtain ⟨-, hnx, hx⟩ := envOps_keep hops hr hok.minv
    have hfb : FibBlock 0 1 m₁ := by
      obtain ⟨blk, hb, hal, ⟨u, f, body, hf, hk⟩ | ⟨hf, -⟩⟩ := fnBlock_after hm hok hops hr (b := 1) (by rw [linked_syms]; rfl)
      · rw [funDefs_fib] at hf; cases hf; exact ⟨blk, hb, hal, hk⟩
      · rw [funDefs_fib] at hf; cases hf
    have hpb : PBlocks 0 2 0 m₁ := by
      refine ⟨?_, ?_⟩
      · obtain ⟨blk, hb, hal, ⟨u, f, body, hf, hk⟩ | ⟨hf, -⟩⟩ :=
          fnBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl)
        · rw [funDefs_pu] at hf; cases hf; exact ⟨blk, hb, hal, hk⟩
        · rw [funDefs_pu] at hf; cases hf
      · obtain ⟨blk, hb, hal, ⟨u, f, body, hf, -⟩ | ⟨-, hk⟩⟩ :=
          fnBlock_after hm hok hops hr (b := 0) (by rw [linked_syms]; rfl)
        · rw [funDefs_putchar] at hf; cases hf
        · exact ⟨blk, hb, hal, hk⟩
    have hN : 4 ≤ m₁.next := by
      have := hm.next; rw [linked_syms, linked_strs] at this; simp at this
      have hnx' : m.next ≤ m₁.next := hnx
      bomega
    have hext : ExtInv (linked o) (env A) 0 pcFty m₁ := fun d hd => by rw [hx, hm.extDefs] at hd; cases hd
    refine main_spec (link_fib o) (link_pu o A) (fun c h => .inl h) [.callIn f [] ops lo top] m₁
      (hok.envOps hops hr) hext hpb hfb hN (fun p hp => by simpa using runPrefix_of hp)
      fun evs m₂ k hw' hsc hi => ?_
    exact reach_ret hw' hi.ok hsc (by obtain ⟨blk, hb, hal, -⟩ := hi.iblk; exact ⟨blk, hb, hal⟩)
  · simp at hlast

end

/-! ### The behaviours -/

section
variable {L : Linked} {E : EnvSpec}

theorem done_no_step {q : State × List Event} {l : Option Event} {c : State × List Event} (hq : Done q) :
    ¬ (openLTS L E).step q l c := by
  rcases q with ⟨s, lg⟩
  obtain ⟨hs, -⟩ := hq
  simp only at hs; subst hs
  rintro ⟨h, -⟩; cases h

/-- No silent step from a waiting state ends at `envWrong`: the
environment breaks its contract with an event. -/
theorem envWrong_labelled {log : List Event} {stk : List Frame} {m : Mem}
    (h : Step L E log (.wait stk m) none .envWrong) : False := by
  cases h

theorem top_no_silent {c c' : State × List Event} (h : TopW c) : ¬ (openLTS L E).step c none c' := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨m, hm⟩, -⟩ := h
  simp only at hm; subst hm
  rintro ⟨h, -⟩; cases h

theorem waitS_state {c : State × List Event} (h : WaitS c) : ∃ stk m, c.1 = .wait stk m := by
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, h⟩, -⟩ | ⟨⟨m, h⟩, -⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

theorem putW_not_final {c : State × List Event} (h : PutW c) : ¬ (openLTS L E).final c := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, h⟩, -⟩ := h
  simp only at h; subst h
  simp [openLTS]

theorem putW_step {c : State × List Event} (h : PutW c) : (openLTS L E).step c none c := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, h⟩, -⟩ := h
  simp only at h; subst h
  exact ⟨.envIdle, by simp⟩

/-- The trace of a silent infinite execution stays that of its start. -/
theorem silent_log {c : State × List Event} (x : InfExec (openLTS L E) c) (hsil : ∀ n, x.lbl n = none) :
    ∀ n, (x.st n).2 = c.2 := by
  intro n
  induction n with
  | zero => rw [x.start]
  | succ n ih => rw [(x.steps n).2, hsil n, ih]; simp

theorem length_traceUpTo_le {c : State × List Event} (x : InfExec (openLTS L E) c) (k : Nat) :
    (x.traceUpTo k).length ≤ k := by
  induction k with
  | zero => simp [InfExec.traceUpTo]
  | succ k ih => have := x.length_traceUpTo_succ_le k; omega

/-- **The behaviours of a derivation of the run** (module
documentation): from the start, with the empty trace, no undefined
behaviour, and every behaviour has the outcome `Outcome output`. -/
theorem outcome_of_reach {c₀ : State × List Event} (hc₀ : c₀.2 = [])
    (h : Reach (openLTS L E) (fun c => RunPrefix output c.2) WaitS Done c₀) :
    Safe (openLTS L E) c₀ ∧ ∀ b, Behaves (openLTS L E) c₀ b → Outcome output b := by
  have hbad : ∀ s₁ l s₂, (openLTS L E).envBad s₁ → ¬ (openLTS L E).step s₁ l s₂ :=
    fun _ _ _ hb => envBad_no_step hb
  have hQ : ∀ q l s', Done q → ¬ (openLTS L E).step q l s' := fun _ _ _ hq => done_no_step hq
  have hlog : ∀ {tr s'}, Star (openLTS L E) c₀ tr s' → s'.2 = tr := fun hst => by rw [star_log hst, hc₀]; simp
  -- The ends a derivation's state is not.
  have hends : ∀ {s'}, Reach (openLTS L E) (fun c => RunPrefix output c.2) WaitS Done s' →
      ¬ (openLTS L E).ub s' ∧ ¬ (openLTS L E).envBad s' ∧ ¬ (openLTS L E).trap s' := by
    intro s' hR
    cases hR with
    | done hq =>
      rcases s' with ⟨s, lg⟩; obtain ⟨hs, -⟩ := hq; simp only at hs; subst hs; simp [openLTS]
    | wait hw =>
      obtain ⟨stk, m, hs⟩ := waitS_state hw
      rcases s' with ⟨s, lg⟩; simp only at hs; subst hs; simp [openLTS]
    | step _ hu _ he ht => exact ⟨hu, he, ht⟩
  have henv : ∀ {s'}, (openLTS L E).envBad s' →
      ¬ (openLTS L E).final s' ∧ ¬ (openLTS L E).ub s' ∧ ¬ (openLTS L E).trap s' := by
    intro s' he
    rcases s' with ⟨s, lg⟩
    cases s <;> simp [openLTS] at he ⊢
  have hsafe : Safe (openLTS L E) c₀ := by
    intro tr hb
    cases hb with
    | ub hst hu =>
      rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
      · exact (hends hR).1 hu
      · exact (henv he).2.1 hu
  refine ⟨hsafe, fun b hb => ?_⟩
  cases hb with
  | @term tr s' hst hfin =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq => exact .inl (hlog hst ▸ hq.2)
      | wait hw =>
        rcases hw with hw | ⟨-, hw⟩
        · exact absurd hfin (putW_not_final hw)
        · rw [hlog hst] at hw; exact .inr hw
      | step _ _ hnf => exact absurd hfin hnf
    · exact absurd hfin (henv he).1
  | ub hst hu => exact absurd (Behaves.ub hst hu) (hsafe _)
  | @envBad tr s' hst he =>
    rcases Reach.star hbad hQ h hst with hR | ⟨tr₁, s₁, l, e, h₁, hw₁, hi₁, hs₁, -⟩
    · exact absurd he (hends hR).2.1
    · rcases s' with ⟨s, lg⟩
      have hs : s = .envWrong := by cases s <;> simp [openLTS] at he ⊢
      subst hs
      obtain ⟨stk, m, hsw⟩ := waitS_state hw₁
      rcases s₁ with ⟨s₁, lg₁⟩
      simp only at hsw; subst hsw
      cases l with
      | none => exact (envWrong_labelled hs₁.1).elim
      | some ev => exact ⟨tr₁, ev, by simpa using e, hlog h₁ ▸ hi₁⟩
  | fault _ hf => simp [openLTS] at hf
  | trap hst ht =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · exact absurd ht (hends hR).2.2
    · exact absurd ht (henv he).2.2
  | @stuck tr s' hst hstk =>
    obtain ⟨hnf, -, -, hne, -, hns⟩ := hstk
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq =>
        rcases s' with ⟨s, lg⟩; obtain ⟨hs, -⟩ := hq; simp only at hs; subst hs; simp [openLTS] at hnf
      | wait hw =>
        rcases hw with hw | hw
        · exact hns _ _ (putW_step hw)
        · rcases s' with ⟨s, lg⟩; obtain ⟨⟨m, hm⟩, -⟩ := hw; simp only at hm; subst hm; simp [openLTS] at hnf
      | step _ _ _ _ _ _ hex => obtain ⟨l, s'', hs⟩ := hex; exact hns _ _ hs
    · exact hne he
  | @diverge tr s' hst x hsil =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · rcases Reach.inf hbad hR x with ⟨n, hq⟩ | ⟨n, hw, hi, hc⟩
      · exact absurd (x.steps n) (hQ _ _ _ hq)
      · have hs := x.steps n
        rw [hsil n, show n + 1 = n + 1 + 0 from rfl] at hs
        rcases hw with hw | hw
        · have hl : (x.st n).2 = tr := by rw [silent_log x hsil n, hlog hst]
          obtain ⟨-, p, cv, hp⟩ := hw
          rw [hl] at hp hi
          exact ⟨⟨p, cv, hp⟩, hi⟩
        · exact absurd hs (top_no_silent hw)
    · exact absurd (x.start ▸ x.steps 0) (hbad _ _ _ he)
  | @react tr x hx =>
    rcases Reach.inf hbad h x with ⟨n, hq⟩ | ⟨n, -, -, hc⟩
    · exact absurd (x.steps n) (hQ _ _ _ hq)
    · obtain ⟨k, hk⟩ := hx (n + 1)
      have hlen := congrArg List.length hk
      rw [streamTake_length] at hlen
      by_cases hkn : n ≤ k
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
        rw [traceUpTo_const x hc j] at hlen
        have := length_traceUpTo_le x n; omega
      · have := length_traceUpTo_le x k; omega

end

/-! ### The theorem -/

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of the environment's
stops, breaches and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome output) := by
  intro o A c₀ _ ⟨_, hlog, m, hm, hst⟩
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    exact outcome_of_reach rfl (reach_init hm (cs := m.constraints) (fun c hc => by rw [hm.constraints] at hc; cases hc)
      hm.placed)
  · exact absurd (startupOK o m) hno

/-- `fib`, two at a time: `fibPair n = (fib n, fib (n + 1))`. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((fibPair n).2, (fibPair n).1 + (fibPair n).2)

theorem fibPair_eq : ∀ n, fibPair n = (fib n, fib (n + 1))
  | 0 => rfl
  | n + 1 => by rw [fibPair, fibPair_eq n]; simp only [fib, Nat.add_comm]

/-- **Line 38 of `output` is `fib 38`, `39088169`.** -/
theorem output_line38 : Common.Piece '\n' 38 "39088169" output.toList := by
  have : fib = fun n => (fibPair n).1 := funext fun n => by rw [fibPair_eq]
  simp only [Common.Piece, output, fibMax, this]
  decide +kernel

/-- `output`'s characters are bytes (ASCII digits and newlines). -/
theorem output_bytes : Common.Bytes output.toList := by
  have : fib = fun n => (fibPair n).1 := funext fun n => by rw [fibPair_eq]
  simp only [Common.Bytes, output, fibMax, this]
  decide +kernel

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_line38)

end TrackerTheorems.Fib
