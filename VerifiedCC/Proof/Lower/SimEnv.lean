/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rel
import VerifiedCC.Proof.CStep.Placed

/-!
# Step lemmas: the environment

The steps of `Lc` while the environment has control (`Lc.State.wait`),
against the C semantics' steps, in the terms of the overall relation
(`Rel.lean`): for each, C takes the step with the same label, to a state
that matches with the invariants, or to undefined behaviour or a
contract violation (`Matched`).

* `envIdle_step`, `envStep_step`, `exit_step`,
  `abort_step`: the same contract decisions (the stacks' pending calls
  are related, `StkRAt.contractOK`), the same operations on memories equal
  but for `extDefs` (`EnvOps.ext`);
* `envBad_step`: every contract violation of the environment in `Lc` is
  one in C (`envViolation_lc`);
* `extRet_step`: the innermost external call returns; C reads the ABI
  value at the call's C result type as `Lc` reads it at the lowered one
  (`ofAbiRet_lc`), and fills the suspended expression's hole with it.
  How the suspended expression then matches is the expression match's
  (`ResumesExt`, a hypothesis on `EMatch`);
* `callIn_step`, `callInUB_step`: the environment calls a function by
  its address; the function block is the C definition's, whose lowering
  `Lc` runs (`funDefIn_of_funcIn`); C reads the arguments as `Lc` does,
  and binds the parameters as `Lc` does (`actR_entry`). What this needs of
  each definition of the units (`DefOK`: not variadic, its parameters'
  ABI types lowered alike, bound as the lowering binds them, of positive
  sizes) are facts of the first slice, a hypothesis here (`DefsOK`).

`wait_step` collects them: every step of a matching `Lc` state in which
the environment has control is matched.

The invariants of C's resulting state: `Progress.SInvAt` by its
preservation (`SInvAt.step`); `ObjPos` by the operations' (`objPos_envOps`,
`objPos_ofAbi`, `objPos_bindParams`, below).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-! ### Live objects keep positive sizes -/

section
open VerifiedCC.C

theorem objPos_update {m : Mem} (hp : ObjPos m) {b : BlockId} {blk : Block}
    (h : blk.alive = true → blk.isObject = true → 0 < blk.size) : ObjPos (m.update b blk) := by
  intro b' blk' hb' hal hob
  rw [update_blocks] at hb'
  split at hb'
  · cases hb'; exact h hal hob
  · exact hp _ _ hb' hal hob

theorem objPos_expose {m m' : Mem} {b a} (h : Expose m b m' a) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := objPos_reveal hr hp
    exact objPos_update hp₁ fun hal hob => hp₁ _ blk hb hal hob

theorem objPos_share {m m' : Mem} {b a} (h : Share m b m' a) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    have hp₁ := objPos_reveal hr hp
    exact objPos_update hp₁ fun hal hob => hp₁ _ blk hb hal hob

theorem objPos_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | blk _ _ h => exact objPos_expose h hp
  | addr => exact hp
  | amb h => exact objPos_expose h hp

theorem objPos_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | fragLive _ h _ ih => exact ih (objPos_ptrToInt h hp)
  | fragDead _ _ ih => exact ih hp
  | other _ _ ih => exact ih hp

theorem objPos_exposeClosure {roots} {m m' : Mem} (h : ExposeClosure roots m m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | done => exact hp
  | step h _ ih =>
    cases h with
    | mk _ _ _ h => exact ih (objPos_share h hp)

theorem objPos_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') (hp : ObjPos m) : ObjPos m' := by
  obtain ⟨_, _, _, _, _, h2, _, h4⟩ := h
  exact objPos_exposeClosure h4 (objPos_exposeFrags h2 hp)

theorem objPos_alloc {m : Mem} (hp : ObjPos m) {n al v k o} (hn : 0 < n) : ObjPos (m.alloc n al v k o).1 := by
  intro b blk hb hal hob
  rw [alloc_blocks] at hb
  split at hb
  · cases hb; exact hn
  · exact hp _ _ hb hal hob

theorem objPos_free {m : Mem} (hp : ObjPos m) {b blk} : ObjPos (m.free b blk) := by
  intro b' blk' hb' hal hob
  rw [free_blocks] at hb'
  split at hb'
  · cases hb'; cases hal
  · exact hp _ _ hb' hal hob

/-- **The environment's operations** keep live objects of positive size. -/
theorem objPos_envOps {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | read h _ ih => exact ih (objPos_readOK h hp)
  | @write m _ _ _ _ b blk _ h1 _ _ ih =>
    exact ih (objPos_update hp fun hal hob => hp _ blk h1.1 hal hob)
  | @alloc m _ _ n _ blk hn _ hb _ _ ih =>
    refine ih (objPos_update (objPos_alloc hp hn) fun _ _ => ?_)
    rw [alloc_blocks] at hb; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb; exact hn
  | free _ _ _ _ _ ih => exact ih (objPos_free hp)
  | output _ ih => exact ih hp
  | input _ ih => exact ih hp

theorem objPos_ofAbi {T : Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | int => exact hp
  | bool => exact hp
  | ptr => exact hp
  | funPtr => exact hp
  | f32 | f64 => exact hp
  | agg => exact hp
  | enum _ _ _ ih => exact ih

theorem objPos_ofAbiList {T : Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) (hp : ObjPos m) :
    ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons h _ ih => exact ih (objPos_ofAbi h hp)

theorem objPos_ofAbiRet {L : Linked} {cs es} {m m' : Mem} {t r v} (h : OfAbiRet L cs es m t r m' v) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | void => exact hp
  | val h => exact objPos_ofAbi h hp

theorem objPos_initialise {m m' : Mem} {c al p v b off} (h : m.Initialise c al p v b off m') (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | @mk blk _ _ hb _ =>
    have hp₁ : ObjPos (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact objPos_update hp₁ fun hal hob => hp _ blk hb hal hob

theorem objPos_initAgg {m m' : Mem} {n al p bs b off} (h : m.InitAgg n al p bs b off m') (hp : ObjPos m) :
    ObjPos m' := by
  cases h with
  | @mk blk _ hb _ =>
    have hp₁ : ObjPos (m.commit p true) := fun b blk h => hp b blk (by rwa [commit_blocks] at h)
    exact objPos_update hp₁ fun hal hob => hp _ blk hb hal hob

/-- Binding parameters of positive sizes. -/
theorem objPos_bindParams {L : Linked} {a a' : Act} {m m' : Mem} {ps : List Param} {vs bs}
    (h : BindParams L a m ps vs a' m' bs) (hpos : ∀ p ∈ ps, ∀ n, sizeOf L.target p.var.type.ty = some n → 0 < n)
    (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | cons hsz _ _ hin _ ih =>
    exact ih (fun p hp' => hpos p (by simp [hp'])) (objPos_initialise hin (objPos_alloc hp (hpos _ (by simp) _ hsz)))
  | consFlt hsz _ _ _ _ _ _ _ _ hin _ ih =>
    exact ih (fun p hp' => hpos p (by simp [hp'])) (objPos_initialise hin (objPos_alloc hp (hpos _ (by simp) _ hsz)))
  | consAgg _ _ _ hn _ _ hin _ ih =>
    exact ih (fun p hp' => hpos p (by simp [hp'])) (objPos_initAgg hin (objPos_alloc hp hn))

end

/-! ### Hypotheses -/

/-- What the environment's calls need of a definition of the units and
its lowering (facts of the first slice), at the flag `fl` of the floats
slice: it is not variadic, the ABI types of its parameters (as the
caller passes them) lower to the lowered parameters' types
(`AbiTyRAt fl`: at `true`, a floating type to its floating IR type), its
parameters are bound as the lowering binds them (`ParamOK`), and have
positive sizes. -/
structure DefOKAt (fl : Bool) (P : Program) (d : FunctionDecl) (body : FunctionBody) (fn : Lc.Func) : Prop where
  variadic : d.type.variadic = false
  abi : Pw (AbiTyRAt fl Target.x86_64_linux) (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2))
  entry : EntryOK Target.x86_64_linux P d body fn
  pos : ∀ p ∈ body.params.toList, ∀ n, C.sizeOf Target.x86_64_linux p.var.type.ty = some n → 0 < n

/-- `DefOKAt` without the floats slice. -/
abbrev DefOK := DefOKAt false

/-- The types the lowering gives an ABI type are not floating. -/
theorem abiTyR_notFlt {T : Target} : ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyR T) cs ts →
    ∀ c ∈ cs, C.isFltTy c = false
  | [], [], .nil, _, hc => by cases hc
  | c :: cs, _ :: _, .cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨h, -⟩ := h
      cases x <;> first | rfl | simp [styOf?] at h
    · exact abiTyR_notFlt hs x hx

/-- At either flag, the types the lowering gives an ABI type are no
structures or unions. -/
theorem abiTyR_notComp {T : Target} {fl : Bool} : ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt fl T) cs ts →
    ∀ c ∈ cs, ∀ i, c ≠ .composite i
  | [], [], .nil, _, hc => by cases hc
  | c :: cs, _ :: _, .cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨h, -⟩ := h
      intro i hi; subst hi; cases fl <;> simp [styOf?] at h
    · exact abiTyR_notComp hs x hx

/-- A definition the lowering accepts has no floating incoming type. -/
theorem DefOKAt.incoming_notFlt {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (h : DefOK P d body fn) : ∀ t ∈ body.params.toList.map (·.incoming.ty), C.isFltTy t = false :=
  abiTyR_notFlt h.abi

/-- Atomics: at either flag, the types the lowering gives an ABI type
are not atomic. -/
theorem abiTyR_nonAtomic {T : Target} {fl : Bool} : ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt fl T) cs ts →
    cs.map CType.nonAtomic = cs
  | [], [], .nil => rfl
  | c :: cs, _ :: _, .cons h hs => by
    rw [List.map_cons, abiTyR_nonAtomic hs]
    obtain ⟨h, -⟩ := h
    cases fl <;> cases c <;> first | rfl | simp [styOf?] at h

/-- Atomics: a result type the lowering accepts is not atomic. -/
theorem retTyR_nonAtomic {T : Target} {fl : Bool} {rt : QualType} {rt' : Option Sty} (h : RetTyRAt fl T rt rt') :
    rt.ty.nonAtomic = rt.ty := by
  rcases h with ⟨h, -⟩ | ⟨t, -, h⟩
  · rw [h]; rfl
  · simpa using abiTyR_nonAtomic (T := T) (cs := [rt.ty]) (.cons h .nil)

/-- Atomics: a definition the lowering accepts has no atomic incoming type. -/
theorem DefOKAt.incoming_nonAtomic {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (h : DefOKAt fl P d body fn) :
    body.params.toList.map (·.incoming.ty.nonAtomic) = body.params.toList.map (·.incoming.ty) := by
  have := abiTyR_nonAtomic h.abi
  simp only [List.map_map] at this
  exact this

/-- With no floating parameter, readable arguments are read. -/
theorem ofAbiList_of_readable {T : Target} {cs : Array CFrontend.Ast.Composite} {es : Array CFrontend.Ast.EnumInfo} :
    ∀ {m : C.Mem} {ts : List CType} {as : List C.AbiVal}, (∀ t ∈ ts, C.isFltTy t = false) →
      C.ArgsReadable T cs es m ts as → ∃ m₂ vs, C.OfAbiList T cs es m ts as m₂ vs
  | _, [], [], _, _ => ⟨_, _, .nil⟩
  | m, t :: ts, a :: as, hf, h => by
    simp only [C.ArgsReadable, CStep.noAbiTy_false (hf t (List.mem_cons_self ..)), Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨m₁, v, ho, hr⟩ := h
    obtain ⟨m₂, vs, hl⟩ := ofAbiList_of_readable (fun t' ht' => hf t' (List.mem_cons_of_mem _ ht')) hr
    exact ⟨m₂, v :: vs, .cons ho hl⟩
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => h.elim

/-- Every definition of the units is `DefOKAt fl` with its lowering at
`fl`. -/
def DefsOKAt (fl : Bool) (ps : List Program) : Prop :=
  ∀ u sym P d body fn, ps[u]? = some P → (srcL ps).funDefIn u sym = some (d, body) →
    Lower.func Target.x86_64_linux P d body fl = .ok fn → DefOKAt fl P d body fn

/-- `DefsOKAt` without the floats slice. -/
abbrev DefsOK := DefsOKAt false

theorem retVal_ofAbiRet {m m' : C.Mem} {t r v} (h : Cfg.OfAbiRet m t r m' v) : RetVal t v := by
  cases h with
  | void => rfl
  | val h =>
    cases h with
    | int => exact TyOK.int (intFits_bitvec _ _ _)
    | ptr => exact fun _ h => by cases h
    | f32 | f64 => simp [RetVal, TyOK]

/-- What the overall relation needs of the expression match at the
return of an external call: a suspended expression, its hole filled
with a value of the call's lowered result type, matches the code still
to run with that value in the call's destination. -/
def ResumesExt (EM : EMatch) : Prop :=
  ∀ X e c k a dst code B a' rt' fp e' v m mL, EM.susp X e c k a dst code B a' →
    C.PlugRet e (.hole fp) (.val v fp.settleCall) e' → RetVal rt' v → DstTy dst rt' → MemEq m mL →
      EM.cur X e' c k a m mL code B (a'.setDst dst v)

/-! ### The step lemmas -/

variable {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}

theorem _root_.VerifiedCC.C.Mem.MemEq.envOps {A} {mC mL mL₁ : C.Mem} (hm : MemEq mC mL) {ops} (h : mL.EnvOps A ops mL₁) :
    mC.EnvOps A ops (mL₁.withExt mC.extDefs) := by
  rw [hm.eq_withExt]; exact h.ext _

theorem _root_.VerifiedCC.C.Mem.MemEq.envBadOps {A} {mC mL : C.Mem} (hm : MemEq mC mL) {ops} (h : mL.EnvBadOps A ops) : mC.EnvBadOps A ops := by
  rw [hm.eq_withExt]; exact h.ext _

theorem memEq_withExt (m : C.Mem) (d) : MemEq (m.withExt d) m := rfl

/-- The invariants after a C step, given the positive sizes of its
memory's live objects. -/
theorem InvAt.step {fl : Bool} (hU : Progress.UnitsAt fl (srcL ps)) {s s' : C.State} {l} (hst : C.Step (srcL ps) E log s l s')
    (hinv : InvAt fl ps s) (hpos : ∀ m, memOf s' = some m → ObjPos m) : InvAt fl ps s' :=
  ⟨Progress.SInvAt.step hU hst hinv.1, hpos, ActsOK.step hst hinv.acts, TInvAt.cstep hU.typed hst hinv.1 hinv.typed,
    stateObjs_step hst hinv.objs⟩

theorem wait_memOK {stk : List C.Frame} {m : C.Mem} (hinv : Inv ps (.wait stk m)) :
    Progress.MemOK (srcL ps) m [] stk := hinv.1

theorem wait_objPos {stk : List C.Frame} {m : C.Mem} (hinv : Inv ps (.wait stk m)) : ObjPos m := hinv.2 m rfl

theorem stkR_pendHist {f args hist rt e c k a stk rt' dst K a' stk'}
    (hf : SuspR EM ps us e c k a dst K a') (hr : RetTyR Target.x86_64_linux rt rt') (hs : StkR EM ps us stk stk')
    (ev : C.Event) :
    StkR EM ps us (.pending f args (hist ++ [ev]) rt e c k a :: stk) (.pending f args (hist ++ [ev]) rt' dst K a' :: stk') :=
  .cons (.pending hf hr) hs

/-! ### Contract violations -/

theorem lc_ofAbiRet_back {m₁ m₂ : C.Mem} {d} {rt : QualType} {rt' : Option Sty} (hr : RetTyR Target.x86_64_linux rt rt')
    {cs es r v} (h : C.OfAbiRet (srcL ps) cs es (m₁.withExt d) rt.ty r m₂ v) : Cfg.OfAbiRet m₁ rt' r (m₂.withExt m₁.extDefs) v := by
  have := (ofAbiRet_c hr h).ext m₁.extDefs
  simpa using this

/-- **Contract violations.** Every contract violation of the environment
in `Lc` is one in C. -/
theorem envViolation_lc (hl : ps.mapM lower = .ok us) (hD : DefsOK ps) {stk stk' mC mL}
    (hs : StkR EM ps us stk stk') (hm : MemEq mC mL) {ev}
    (h : Lc.EnvViolation us E log stk' mL ev) : C.EnvViolation (srcL ps) E log stk mC ev := by
  cases ev with
  | extRet r ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hnp | hc | ⟨f, args, hist, rt', dst, K, a', stk₀, rfl, hno⟩⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, .inl (hs.notPending hnp)⟩
    · exact .inr ⟨_, hm.envOps hops, .inr (.inl fun h => hc ((hs.contractOK _).2 h))⟩
    · obtain ⟨rt, e, c, k, a, stk₁, rfl, _, hr, _⟩ := hs.pending
      refine .inr ⟨_, hm.envOps hops, .inr (.inr ⟨f, args, hist, rt, e, c, k, a, stk₁, rfl, ?_⟩)⟩
      rintro ⟨m₂, v, hv⟩
      exact hno ⟨_, v, lc_ofAbiRet_back hr (by rw [← retTyR_nonAtomic hr]; exact hv)⟩
  | callIn f args ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hc | hno | ⟨u, fn, ⟨b, blk, sym, hb, hal, hsh, ha, hk, hfn⟩, hno⟩⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, .inl fun h => hc ((hs.contractOK _).2 h)⟩
    · refine .inr ⟨_, hm.envOps hops, .inr (.inl ?_)⟩
      rintro ⟨u, d, body, b, blk, sym, hb, hal, hsh, ha, hk, hdef, -⟩
      obtain ⟨P, fn, -, hfn, -⟩ := funcIn_of_funDefIn hl hdef
      exact hno ⟨u, fn, b, blk, sym, by rw [← hm.blocks]; exact hb, hal, hsh, ha, hk, hfn⟩
    · obtain ⟨P, d, body, hP, hdef, hf⟩ := funDefIn_of_funcIn hl hfn
      have hok := hD u sym P d body fn hP hdef hf
      refine .inr ⟨_, hm.envOps hops, .inr (.inr ⟨u, d, body,
        ⟨b, blk, sym, by rw [hm.blocks]; exact hb, hal, hsh, ha, hk, hdef, hok.variadic⟩, fun hr => ?_⟩)⟩
      obtain ⟨m₂, vs, hv⟩ := ofAbiList_of_readable hok.incoming_notFlt (hok.incoming_nonAtomic ▸ hr)
      exact hno ⟨_, vs, by simpa using (ofAbiList_c hok.abi hv).ext m₁.extDefs⟩
  | exit st ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hc⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, fun h => hc ((hs.contractOK _).2 h)⟩
  | abort ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hc⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, fun h => hc ((hs.contractOK _).2 h)⟩
  | envStep ops =>
    unfold C.EnvViolation
    rcases h with hb | ⟨m₁, hops, hnp | hc⟩
    · exact .inl (hm.envBadOps hb)
    · exact .inr ⟨_, hm.envOps hops, .inl (hs.notPending hnp)⟩
    · exact .inr ⟨_, hm.envOps hops, .inr fun h => hc ((hs.contractOK _).2 h)⟩
  | extCall => cases h
  | retOut => cases h
  | vol => cases h
  | asm => cases h
  | asmRet => cases h
  | asmStep => cases h

/-! ### The steps -/

/-- The environment broke its contract. -/
theorem envBad_step (hl : ps.mapM lower = .ok us) (hD : DefsOK ps) {i stk m stk' m' ev}
    (hms : MS EM ps us i (.wait stk' m') (.wait stk m)) (h : Lc.EnvViolation us E log stk' m' ev) :
    Matched EM ps us E log (.wait stk m) (some ev) .envWrong := by
  cases hms with
  | wait hs hdc hm => exact ⟨_, .envBad (envViolation_lc hl hD hs hm h), .inr (.inl rfl)⟩

/-- The environment computes silently (whatever the call's contract
says: `C.Step.envIdle`). -/
theorem envIdle_step {i stk m stk' m' f args hist rt dst K a'}
    (hms : MS EM ps us i (.wait (.pending f args hist rt dst K a' :: stk') m') (.wait stk m)) (hinv : Inv ps (.wait stk m)) :
    Matched EM ps us E log (.wait stk m) none (.wait (.pending f args hist rt dst K a' :: stk') m') := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨rt₀, e, c, k, a, stk₀, rfl, -, -, -⟩ := hs.pending
    exact ⟨_, .envIdle, .inr (.inr ⟨i, .wait hs hdc hm, hinv⟩)⟩

/-- The environment makes operations during a call, as its contract
allows. -/
theorem envStep_step (hU : Progress.Units (srcL ps)) {i stk m stk' m' f args hist rt dst K a' ops m₁}
    (hms : MS EM ps us i (.wait (.pending f args hist rt dst K a' :: stk') m') (.wait stk m))
    (hinv : Inv ps (.wait stk m)) (ha : (E.contract f).allowed log args hist (.envStep ops)) (hops : m'.EnvOps E.imageArea ops m₁) :
    Matched EM ps us E log (.wait stk m) (some (.envStep ops))
      (.wait (.pending f args (hist ++ [.envStep ops]) rt dst K a' :: stk') m₁) := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨rt₀, e, c, k, a, stk₀, rfl, hf, hr, hs₀⟩ := hs.pending
    have hst := C.Step.envStep (L := srcL ps) (E := E) (log := log) (rt := rt₀) (e := e) (c := c) (k := k) (a := a)
      (stk := stk₀) ha (hm.envOps hops)
    refine ⟨_, hst, .inr (.inr ⟨0, .wait (.cons (.pending hf hr) hs₀) (fun r => hdc r) (memEq_withExt _ _), ?_⟩)⟩
    exact InvAt.step hU hst hinv fun m₂ h₂ => by
      cases h₂; exact objPos_envOps (hm.envOps hops) (wait_objPos hinv)

/-- The environment terminates the process. -/
theorem exit_step (hU : Progress.Units (srcL ps)) {i stk m stk' m' st ops m₁}
    (hms : MS EM ps us i (.wait stk' m') (.wait stk m)) (hinv : Inv ps (.wait stk m))
    (hc : Lc.ContractOK E log stk' (.exit st ops)) (hops : m'.EnvOps E.imageArea ops m₁) :
    Matched EM ps us E log (.wait stk m) (some (.exit st ops)) .halted := by
  cases hms with
  | wait hs hdc hm =>
    have hst := C.Step.exit (L := srcL ps) ((hs.contractOK _).1 hc) (hm.envOps hops)
    exact ⟨_, hst, .inr (.inr ⟨0, .halted, InvAt.step hU hst hinv fun _ h => by cases h⟩)⟩

theorem abort_step (hU : Progress.Units (srcL ps)) {i stk m stk' m' ops m₁}
    (hms : MS EM ps us i (.wait stk' m') (.wait stk m)) (hinv : Inv ps (.wait stk m))
    (hc : Lc.ContractOK E log stk' (.abort ops)) (hops : m'.EnvOps E.imageArea ops m₁) :
    Matched EM ps us E log (.wait stk m) (some (.abort ops)) .halted := by
  cases hms with
  | wait hs hdc hm =>
    have hst := C.Step.abort (L := srcL ps) ((hs.contractOK _).1 hc) (hm.envOps hops)
    exact ⟨_, hst, .inr (.inr ⟨0, .halted, InvAt.step hU hst hinv fun _ h => by cases h⟩)⟩

/-- A suspended frame of the progress invariant has its call hole. -/
theorem pending_hole {L : C.Linked} {m : C.Mem} {f args hist rt e c k a stk}
    (h : Progress.MemOK L m [] (.pending f args hist rt e c k a :: stk)) : ∃ fp, ∀ x, ∃ e', C.Plug e (.hole fp) x e' := by
  obtain ⟨-, -, hf⟩ := h
  obtain ⟨-, P, B, -, -, hh, -⟩ := hf _ (List.mem_cons_self ..)
  exact hole_plug e (by omega)

/-- **The innermost external call returns.** C reads the result at the
call's C type as `Lc` reads it at the lowered one, and fills the
suspended expression's hole; the expression match resumes
(`ResumesExt`). -/
theorem extRet_step (hU : Progress.Units (srcL ps)) (hres : ResumesExt EM)
    {i stk m stk' m' f args hist rt' dst K a' r ops m₁ m₂ v}
    (hms : MS EM ps us i (.wait (.pending f args hist rt' dst K a' :: stk') m') (.wait stk m))
    (hinv : Inv ps (.wait stk m)) (ha : (E.contract f).allowed log args hist (.extRet r ops))
    (hops : m'.EnvOps E.imageArea ops m₁) (hv : Cfg.OfAbiRet m₁ rt' r m₂ v) :
    Matched EM ps us E log (.wait stk m) (some (.extRet r ops)) (.stmt .skip K (a'.setDst dst v) stk' m₂) := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨rt, e, c, k, a, stk₀, rfl, ⟨P, X, hA, hX, hV, hsusp⟩, hr, hs₀⟩ := hs.pending
    obtain ⟨fp, hplug⟩ := pending_hole (wait_memOK hinv)
    obtain ⟨e₀, hpl₀⟩ := hplug (.val v fp.settleCall)
    obtain ⟨e', hpl⟩ := hpl₀.plugRet
    have hops' := hm.envOps hops
    rcases ofAbiRet_lc (ps := ps) hr (hv.ext m.extDefs) with hv' | hno
    rotate_left
    · -- A result C does not read (a `_Bool` neither 0 nor 1): the environment broke its contract.
      exact ⟨_, .envBad (.inr ⟨_, hops', .inr (.inr ⟨f, args, hist, rt, e, c, k, a, stk₀, rfl,
        fun ⟨m₃, v₃, h₃⟩ => hno _ _ _ (by rw [← retTyR_nonAtomic hr]; exact h₃)⟩)⟩), .inr (.inl rfl)⟩
    have hst := C.Step.extRet (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (a := a) (stk := stk₀) ha hops' (by rw [retTyR_nonAtomic hr]; exact hv') hpl
    refine ⟨_, hst, .inr (.inr ⟨meas .skip K, .expr (hA.setDst dst v) hX hV
      (hres X e c k a dst _ _ a' rt' fp e' v _ _ hsusp hpl (retVal_ofAbiRet hv) (hdc none).1 (memEq_withExt _ _))
      (Nat.le_refl _) hs₀ ((hdc none).2.setDst dst v), ?_⟩)⟩
    exact InvAt.step hU hst hinv fun m₃ h₃ => by
        cases h₃; exact objPos_ofAbiRet hv' (objPos_envOps hops' (wait_objPos hinv))

/-- No parameter the lowering accepts is of enumerated type: its
object has a size (`ParamOK`). -/
theorem paramOK_notEnum {T : Target} {cs : Array Composite} {slotOf decls} :
    ∀ {params : List Param} {lps : List (SlotId × Sty)}, Pw (ParamOK T cs slotOf decls) params lps →
      ∀ q ∈ params, ∀ e, q.var.type.ty.nonAtomic ≠ .enum e
  | [], [], .nil, _, hq, _, _ => by cases hq
  | p :: _, _ :: _, .cons hp hps, q, hq, e, he => by
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨_, _, _, _, hacc, _⟩ := hp.2.2.1
      unfold C.accessOf at hacc
      generalize q.var.type.ty = t at he hacc
      cases t <;> simp only [CType.nonAtomic, reduceCtorEq] at he
      · simp [C.chunkOf] at hacc
      · subst he; simp [C.chunkOf] at hacc
    · exact paramOK_notEnum hps q hq e he

/-- The arguments of a call read from the ABI need no conversion at
entry. -/
theorem entryIds {T : Target} {cs : Array Composite} {slotOf decls} :
    ∀ {params : List Param} {lps : List (SlotId × Sty)}, Pw (ParamOK T cs slotOf decls) params lps →
      ∀ {cs' : Array Composite} {es} {m m' : C.Mem} {as vs}, C.OfAbiList T cs' es m (params.map (·.incoming.ty)) as m' vs → Pw (EntryId T) params vs
  | [], [], .nil, _, _, _, _, _, _, h => by cases h; exact .nil
  | p :: _, _ :: _, .cons hp hps, _, _, _, _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      refine .cons ?_ (entryIds hps h2)
      have := entryVal_ofAbi h1
      unfold EntryId; rw [hp.2.1]; exact this

/-- The function the environment calls, by its address: the C
definition of its block, whose lowering `Lc` runs. -/
theorem callInTarget_lc (hl : ps.mapM lower = .ok us) (hD : DefsOK ps) {mC mL : C.Mem} (hm : MemEq mC mL)
    {f u fn} (h : Lc.CallInTarget us mL f u fn) :
    ∃ P d body, ps[u]? = some P ∧ C.CallInTarget (srcL ps) mC f u d body ∧
      Lower.func Target.x86_64_linux P d body = .ok fn ∧ DefOK P d body fn := by
  obtain ⟨b, blk, sym, hb, hal, hsh, ha, hk, hfn⟩ := h
  obtain ⟨P, d, body, hP, hdef, hf⟩ := funDefIn_of_funcIn hl hfn
  have hok := hD u sym P d body fn hP hdef hf
  exact ⟨P, d, body, hP, ⟨b, blk, sym, by rw [hm.blocks]; exact hb, hal, hsh, ha, hk, hdef, hok.variadic⟩, hf, hok⟩

/-- **The environment calls a function.** C calls the same one, reads
the arguments as `Lc` does and binds the parameters as `Lc` does; the
activations, and the function bodies with their continuations, match. -/
theorem callIn_step (hU : Progress.Units (srcL ps)) (hl : ps.mapM lower = .ok us) (hD : DefsOK ps)
    {i stk m stk' m' f args ops u fn m₁ m₂ vs σ' m₃ bs}
    (hms : MS EM ps us i (.wait stk' m') (.wait stk m)) (hinv : Inv ps (.wait stk m))
    (hc : Lc.ContractOK E log stk' (.callIn f args ops)) (ht : Lc.CallInTarget us m' f u fn)
    (hops : m'.EnvOps E.imageArea ops m₁) (hv : Cfg.OfAbiList m₁ (fn.params.map (·.2)) args m₂ vs)
    (hb : BindParams fn.slots (fun _ => none) m₂ fn.params vs σ' m₃ bs) :
    Matched EM ps us E log (.wait stk m) (some (.callIn f args ops))
      (.stmt fn.body (.scope bs .stop) { Lc.Act.start u fn with slots := σ' } (Lc.recordEv stk' (.callIn f args ops)) m₃) := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨P, d, body, hP, ht', hf, hok⟩ := callInTarget_lc hl hD hm ht
    have hops' := hm.envOps hops
    have hv'' : C.OfAbiList Target.x86_64_linux ((srcL ps).comps u) ((srcL ps).enums u) (m₁.withExt m.extDefs) (body.params.toList.map (·.incoming.ty)) args
        (m₂.withExt m.extDefs) vs ∨ NoReadList (body.params.toList.map (·.incoming.ty)) args := by
      have := ofAbiList_lc (tb := (srcL ps).comps u) (te := (srcL ps).enums u) hok.abi (hv.ext m.extDefs); simpa [List.map_map] using this
    rcases hv'' with hv' | hno
    rotate_left
    · -- An argument C does not read (a `_Bool` neither 0 nor 1): the environment broke its contract.
      exact ⟨_, .envBad (.inr ⟨_, hops', .inr (.inr ⟨u, d, body, ht', fun hr =>
        have ⟨_, _, h₃⟩ := ofAbiList_of_readable hok.incoming_notFlt (hok.incoming_nonAtomic ▸ hr); noReadList_none hno h₃⟩)⟩),
        .inr (.inl rfl)⟩
    obtain ⟨a', hb', hA, hbody⟩ := actR_entry (us := us) hP hf hok.entry (entryIds hok.entry.params hv') (hb.ext m.extDefs)
    have hnv : C.hasVolParam body = false := by
      obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht'; exact Progress.def_noVolParam hU hdef
    have hst := C.Step.callIn (L := srcL ps) (E := E) (log := log) ((hs.contractOK _).1 hc) ht' hops'
      (by rw [hok.incoming_nonAtomic]; exact hv') hnv hb'
    obtain ⟨-, -, -, -, n, hS⟩ := func_inv hf
    refine ⟨_, hst, .inr (.inr ⟨meas fn.body (.scope bs .stop), .stmt (X := funcCtx Target.x86_64_linux P body) hA
      (by rw [hbody]) (by rw [hbody]; rfl) (.run hS (LowK.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]) (memEq_withExt _ _)) (Nat.le_refl _)
      (hs.recordEv _) ((hdc _).recordEv _), ?_⟩)⟩
    exact InvAt.step hU hst hinv fun m₄ h₄ => by
      cases h₄
      exact objPos_bindParams hb' hok.pos (objPos_ofAbiList hv' (objPos_envOps hops' (wait_objPos hinv)))

/-- A callback whose parameters cannot be placed, in `Lc`, cannot be in
C either. -/
theorem callInUB_step (hl : ps.mapM lower = .ok us) (hD : DefsOK ps)
    {i stk m stk' m' f args ops u fn m₁ m₂ vs}
    (hms : MS EM ps us i (.wait stk' m') (.wait stk m))
    (hc : Lc.ContractOK E log stk' (.callIn f args ops)) (ht : Lc.CallInTarget us m' f u fn)
    (hops : m'.EnvOps E.imageArea ops m₁) (hv : Cfg.OfAbiList m₁ (fn.params.map (·.2)) args m₂ vs)
    (hno : ¬ ∃ σ' m₃ bs, BindParams fn.slots (fun _ => none) m₂ fn.params vs σ' m₃ bs) :
    Matched EM ps us E log (.wait stk m) (some (.callIn f args ops)) .wrong := by
  cases hms with
  | wait hs hdc hm =>
    obtain ⟨P, d, body, hP, ht', hf, hok⟩ := callInTarget_lc hl hD hm ht
    have hops' := hm.envOps hops
    have hv'' : C.OfAbiList Target.x86_64_linux ((srcL ps).comps u) ((srcL ps).enums u) (m₁.withExt m.extDefs) (body.params.toList.map (·.incoming.ty)) args
        (m₂.withExt m.extDefs) vs ∨ NoReadList (body.params.toList.map (·.incoming.ty)) args := by
      have := ofAbiList_lc (tb := (srcL ps).comps u) (te := (srcL ps).enums u) hok.abi (hv.ext m.extDefs); simpa [List.map_map] using this
    rcases hv'' with hv' | hno
    rotate_left
    · exact ⟨_, .envBad (.inr ⟨_, hops', .inr (.inr ⟨u, d, body, ht', fun hr =>
        have ⟨_, _, h₃⟩ := ofAbiList_of_readable hok.incoming_notFlt (hok.incoming_nonAtomic ▸ hr); noReadList_none hno h₃⟩)⟩),
        .inr (.inl rfl)⟩
    refine ⟨_, .callInUB (L := srcL ps) ((hs.contractOK _).1 hc) ht' hops'
      (by rw [hok.incoming_nonAtomic]; exact hv')
      (fun t ht i hi => absurd hi (abiTyR_notComp hok.abi t ht i))
      (fun ⟨q, hq, _, ⟨c, hc⟩, _⟩ => abiTyR_notComp hok.abi _ (List.mem_map_of_mem hq) c hc)
      (fun ⟨q, hq, e, he⟩ => paramOK_notEnum hok.entry.params q hq e he) ?_, .inl rfl⟩
    rintro ⟨a', m₃, bs, hb⟩
    have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
    obtain ⟨σ', hb'⟩ := bindParams_c (σ := fun _ => none) hb (by rw [hcs]; exact hok.entry.params)
      (entryIds hok.entry.params hv')
    exact hno ⟨σ', m₃.withExt m₂.extDefs, bs, by simpa using hb'.ext m₂.extDefs⟩

/-- **The environment's steps.** Every step of a matching `Lc` state in
which the environment has control is matched. -/
theorem wait_step (hU : Progress.Units (srcL ps)) (hl : ps.mapM lower = .ok us) (hD : DefsOK ps)
    (hres : ResumesExt EM) {i stk m stk' m' l t'}
    (hms : MS EM ps us i (.wait stk' m') (.wait stk m)) (hinv : Inv ps (.wait stk m))
    (h : Lc.Step us E log (.wait stk' m') l t') : Matched EM ps us E log (.wait stk m) l t' := by
  cases h with
  | extRet ha hops hv => exact extRet_step hU hres hms hinv ha hops hv
  | callIn hc ht hops hv hb => exact callIn_step hU hl hD hms hinv hc ht hops hv hb
  | callInUB hc ht hops hv hno => exact callInUB_step hl hD hms hc ht hops hv hno
  | exit_ hc hops => exact exit_step hU hms hinv hc hops
  | abort hc hops => exact abort_step hU hms hinv hc hops
  | envIdle => exact envIdle_step hms hinv
  | envStep ha hops => exact envStep_step hU hms hinv ha hops
  | envBad hv => exact envBad_step hl hD hms hv

end VerifiedCC.Proof.Lower
