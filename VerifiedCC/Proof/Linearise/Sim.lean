/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Catchup

/-!
# Linearisation: the simulation relation and its steps

`Rel i c s`: the `Cfg` state `c` of the linearised units and the `Lc`
state `s` have the same memory, and
* running: the `Cfg` activation is the `Lc` one (`cact`: same unit,
  linearised function, slot instances and temporaries; its live slot
  instances are those of the open scopes of the `Lc` continuation), its
  code implements the `Lc` statement and continuation (`SI`), and is the
  rest of a block of the function (`Suffix`);
* the frames of the two call stacks correspond (`FrameR`) in the same
  way;
* or both wait for the environment with corresponding stacks, or both
  have halted or seen the environment break its contract.

The index is 1 at a bare jump, 0 otherwise: the only `Cfg` step that
`Lc` does not match by at least one step is a jump that the code adds
in front of an `if`'s arm or after an `exit` (`KI.jump`), and it leads
to code that is not a bare jump.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

/-- The code `t` is the rest of a block of `F`. -/
def Suffix (F : Cfg.Func) (t : Tail) : Prop :=
  ∃ l blk pre, F.block l = some blk ∧ blk.body = pre ++ t.1 ∧ blk.term = t.2

theorem Suffix.tail {F : Cfg.Func} {i : Cfg.Inst} {body : List Cfg.Inst} {term : Cfg.Term}
    (h : Suffix F (i :: body, term)) : Suffix F (body, term) := by
  obtain ⟨l, blk, pre, h1, h2, h3⟩ := h
  exact ⟨l, blk, pre ++ [i], h1, by simp [h2], h3⟩

theorem Suffix.blk {F : Cfg.Func} {l : Label} {blk : Cfg.Block} (h : F.block l = some blk) :
    Suffix F (blk.body, blk.term) := ⟨l, blk, [], h, rfl, rfl⟩

/-- Corresponding frames of the call stacks. -/
inductive FrameR : Cfg.Frame → Lc.Frame → Prop
  | internal {dst body term a k env} : a.fn.check = true → KI (lineariseFunc a.fn) a.slots env k (body, term) →
      Suffix (lineariseFunc a.fn) (body, term) → FrameR (.internal dst body term (cact a k.scopes)) (.internal dst k a)
  | pending {f args hist rt dst body term a k env} : a.fn.check = true →
      KI (lineariseFunc a.fn) a.slots env k (body, term) → Suffix (lineariseFunc a.fn) (body, term) →
      FrameR (.pending f args hist rt dst body term (cact a k.scopes)) (.pending f args hist rt dst k a)

/-- Corresponding call stacks. -/
inductive StackR : List Cfg.Frame → List Lc.Frame → Prop
  | nil : StackR [] []
  | cons {f f' stk stk'} : FrameR f f' → StackR stk stk' → StackR (f :: stk) (f' :: stk')

/-- **The simulation relation.** -/
inductive Rel : Nat → Cfg.State → Lc.State → Prop
  | run {t s k a stk stk' m env} : a.fn.check = true → SI (lineariseFunc a.fn) a.slots env s k t →
      Suffix (lineariseFunc a.fn) t → StackR stk stk' →
      Rel (jidx t) (.run t.1 t.2 (cact a k.scopes) stk m) (.stmt s k a stk' m)
  | wait {stk stk' m} : StackR stk stk' → Rel 0 (.wait stk m) (.wait stk' m)
  | halted : Rel 0 .halted .halted
  | envWrong : Rel 0 .envWrong .envWrong
  /-- Undefined behaviour reached by a labelled step (a call in whose
  parameters cannot be placed). -/
  | wrong : Rel 0 .wrong .wrong

variable {us : List Lc.Unit} {E : EnvSpec}

/-- What a `Cfg` step from a related state needs (`BSim.step`). -/
def Goal (us : List Lc.Unit) (E : EnvSpec) (i : Nat) (s : Lc.State) (lg : List Event) (l : Option Event)
    (c : Cfg.State) : Prop :=
  (SilentBad (Lc.lts us E) (s, lg) ∧ (c = .wrong ∨ c = .envWrong)) ∨
    ∃ i' s', Rel i' c s' ∧ (Plus (Lc.lts us E) (s, lg) l.toList (s', lg ++ l.toList) ∨
      (Star (Lc.lts us E) (s, lg) l.toList (s', lg ++ l.toList) ∧ i' < i))

theorem Goal.pre {i i' : Nat} {s s₁ : Lc.State} {lg l c} (h : Lc.Step us E lg s none s₁)
    (g : Goal us E i' s₁ lg l c) : Goal us E i s lg l c := by
  rcases g with ⟨⟨s', h1, h2⟩, hc⟩ | ⟨j, s', hr, h' | ⟨h', -⟩⟩
  · exact .inl ⟨⟨s', Star.step (l := none) (lcSilent h) h1, h2⟩, hc⟩
  · exact .inr ⟨j, s', hr, .inl (plus_cons (lcSilent h) h'.star)⟩
  · exact .inr ⟨j, s', hr, .inl (plus_cons (lcSilent h) h')⟩

theorem Goal.pre_star {i : Nat} {s s₁ : Lc.State} {lg l c} (h : Star (Lc.lts us E) (s, lg) [] (s₁, lg))
    (g : Goal us E i s₁ lg l c) : Goal us E i s lg l c := by
  rcases g with ⟨⟨s', h1, h2⟩, hc⟩ | ⟨j, s', hr, h' | ⟨h', hj⟩⟩
  · exact .inl ⟨⟨s', by simpa using h.trans h1, h2⟩, hc⟩
  · exact .inr ⟨j, s', hr, .inl (by simpa using h.trans_plus h')⟩
  · exact .inr ⟨j, s', hr, .inr ⟨by simpa using h.trans h', hj⟩⟩

theorem Goal.bad {i : Nat} {s : Lc.State} {lg l} (h : Lc.Step us E lg s none .wrong) : Goal us E i s lg l .wrong :=
  .inl ⟨⟨_, Star.single (l := none) (lcSilent h), .inl trivial⟩, .inl rfl⟩

theorem Goal.step {i i' : Nat} {s s' : Lc.State} {lg l c} (hr : Rel i' c s') (h : Lc.Step us E lg s l s') :
    Goal us E i s lg l c := .inr ⟨i', s', hr, .inl (plus_one (lcStep h))⟩

/-! ### Stacks -/

theorem recordEv_rel {ev : Event} {stk stk'} (h : StackR stk stk') :
    StackR (Cfg.recordEv stk ev) (Lc.recordEv stk' ev) := by
  cases h with
  | nil => exact .nil
  | cons hf hs => cases hf with
    | internal h1 h2 h3 => exact .cons (.internal h1 h2 h3) hs
    | pending h1 h2 h3 => exact .cons (.pending h1 h2 h3) hs

theorem contractOK_iff {lg : List Event} {ev : Event} {stk stk'} (h : StackR stk stk') :
    (Cfg.ContractOK E lg stk ev ↔ Lc.ContractOK E lg stk' ev) := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf hs => cases hf <;> exact Iff.rfl

theorem notInternal {stk stk'} (h : StackR stk stk')
    (hn : ∀ dst body term a stk₀, stk ≠ .internal dst body term a :: stk₀) :
    ∀ dst k a stk₀, stk' ≠ .internal dst k a :: stk₀ := by
  rintro dst k a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ rfl

theorem notPending {stk stk'} (h : StackR stk stk')
    (hn : ∀ f args hist rt dst body term a stk₀, stk ≠ .pending f args hist rt dst body term a :: stk₀) :
    ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀ := by
  rintro f args hist rt dst k a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ _ _ _ _ rfl

theorem Lc.Act.setDst_fn (a : Lc.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).fn = a.fn := by
  cases d <;> rfl

theorem Lc.Act.setDst_slots (a : Lc.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).slots = a.slots := by
  cases d <;> rfl

theorem cact_setDst (a : Lc.Act) (live : List BlockId) (d : Option ATemp) (v : Val) :
    (cact a live).setDst d v = cact (a.setDst d v) live := by
  cases d <;> rfl

/-- Resuming a frame. -/
theorem rel_resume {dst body term a k env} {stk : List Cfg.Frame} {stk₀ : List Lc.Frame} {m : Mem} {v : Val}
    (h1 : a.fn.check = true) (h2 : KI (lineariseFunc a.fn) a.slots env k (body, term))
    (h3 : Suffix (lineariseFunc a.fn) (body, term)) (hs : StackR stk stk₀) :
    Rel (jidx (body, term)) (.run body term ((cact a k.scopes).setDst dst v) stk m)
      (.stmt .skip k (a.setDst dst v) stk₀ m) := by
  rw [cact_setDst]
  have h := Rel.run (t := (body, term)) (s := .skip) (k := k) (a := a.setDst dst v) (m := m) (env := env)
    (by rw [Lc.Act.setDst_fn]; exact h1) (by rw [Lc.Act.setDst_fn, Lc.Act.setDst_slots]; exact SI.skip h2)
    (by rw [Lc.Act.setDst_fn]; exact h3) hs
  exact h

theorem notPending' {stk stk'} (h : StackR stk stk')
    (hn : ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀) :
    ∀ f args hist rt dst body term a stk₀, stk ≠ .pending f args hist rt dst body term a :: stk₀ := by
  rintro f args hist rt dst body term a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ _ _ _ rfl

theorem envViolation {lg stk stk' m ev} (hs : StackR stk stk')
    (h : Cfg.EnvViolation (us.map linearise) E lg stk m ev) : Lc.EnvViolation us E lg stk' m ev := by
  cases ev with
  | extRet r ops =>
    rcases h with h | ⟨m₁, hm, h | h | ⟨f, args, hist, rt, dst, body, term, a, stk₀, rfl, h2⟩⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending hs h)⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun h' => h ((contractOK_iff hs).2 h'))⟩
    · cases hs with
      | cons hf hs' =>
        cases hf with
        | pending => exact .inr ⟨m₁, hm, .inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, h2⟩)⟩
  | callIn f args ops =>
    rcases h with h | ⟨m₁, hm, h | h | ⟨u, fn, h1, h3⟩⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl fun h' => h ((contractOK_iff hs).2 h')⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun ⟨u, lf, h'⟩ => h ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h'⟩⟩)⟩
    · obtain ⟨lf, rfl, h1'⟩ := callInTarget_iff.1 h1
      exact .inr ⟨m₁, hm, .inr (.inr ⟨u, lf, h1', h3⟩)⟩
  | exit s ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).2 h')⟩
  | abort ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).2 h')⟩
  | envStep ops =>
    rcases h with h | ⟨m₁, hm, h | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending hs h)⟩
    · exact .inr ⟨m₁, hm, .inr fun h' => h ((contractOK_iff hs).2 h')⟩
  | extCall => exact h.elim
  | retOut => exact h.elim

theorem envViolation' {lg stk stk' m ev} (hs : StackR stk stk')
    (h : Lc.EnvViolation us E lg stk' m ev) : Cfg.EnvViolation (us.map linearise) E lg stk m ev := by
  cases ev with
  | extRet r ops =>
    rcases h with h | ⟨m₁, hm, h | h | ⟨f, args, hist, rt, dst, k, a, stk₀, rfl, h2⟩⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending' hs h)⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun h' => h ((contractOK_iff hs).1 h'))⟩
    · cases hs with
      | cons hf hs' =>
        cases hf with
        | pending => exact .inr ⟨m₁, hm, .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl, h2⟩)⟩
  | callIn f args ops =>
    rcases h with h | ⟨m₁, hm, h | h | ⟨u, lf, h1, h3⟩⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl fun h' => h ((contractOK_iff hs).1 h')⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun ⟨u, fn, h'⟩ => by
        obtain ⟨lf, -, h''⟩ := callInTarget_iff.1 h'; exact h ⟨u, lf, h''⟩)⟩
    · exact .inr ⟨m₁, hm, .inr (.inr ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h1⟩, h3⟩)⟩
  | exit s ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).1 h')⟩
  | abort ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).1 h')⟩
  | envStep ops =>
    rcases h with h | ⟨m₁, hm, h | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending' hs h)⟩
    · exact .inr ⟨m₁, hm, .inr fun h' => h ((contractOK_iff hs).1 h')⟩
  | extCall => exact h.elim
  | retOut => exact h.elim

/-! ### Calls -/

/-- The `Cfg` call of a linearised activation is the `Lc` call. -/
theorem callStep_cfg (hok : ∀ U ∈ us, Lc.Ok U) {a : Lc.Act} {k : Lc.Cont} {dst f sig args body term env}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m lg l c}
    (hck : a.fn.check = true) (hk : KI (lineariseFunc a.fn) a.slots env k (body, term))
    (hsuf : Suffix (lineariseFunc a.fn) (body, term)) (hs : StackR stk stk')
    (h : Cfg.CallStep instrSem (us.map linearise) E lg (cact a k.scopes) dst f sig args body term stk m l c) :
    ∃ i s', Rel i c s' ∧ Lc.CallStep us E lg a k stk' m (.call dst f sig args) l s' := by
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    rw [ctx_cact] at h1 h2
    rw [funcIn_linearise, Option.map_eq_some_iff] at h7
    obtain ⟨lf, h7, rfl⟩ := h7
    have hlf := check_of_funcIn hok h7
    obtain ⟨hl, -, hentry, hbuilt⟩ := lineariseFunc_spec hlf
    rw [hentry] at h11; cases h11
    have hr := Rel.run (t := (go lf.body [] ([], .ret none) ⟨0, []⟩).1) (s := lf.body) (k := .scope bs .stop)
      (a := { Lc.Act.start u lf with slots := σ }) (stk := .internal dst body term (cact a k.scopes) :: stk)
      (stk' := .internal dst k a :: stk') (m := m') (env := []) hlf
      ⟨_, _, .top (bindParams_slots (bindParams_iff.1 h10) (params_nodup hlf)), stmtOK_body hlf, hbuilt, rfl⟩
      (Suffix.blk hentry) (.cons (.internal hck hk hsuf) hs)
    have hc : cact { Lc.Act.start u lf with slots := σ } (Lc.Cont.scope bs .stop).scopes =
        Cfg.Act.start u (lineariseFunc lf) σ bs := by simp [cact, Cfg.Act.start, Lc.Act.start, Lc.Cont.scopes]
    rw [hc] at hr
    exact ⟨_, _, hr, .internal h1 h2 ⟨_, blk, rfl, h3, h4, h5, h6⟩ h7 h8 h9 (bindParams_iff.1 h10)⟩
  | @external p vs b blk sym m₁ abis m₂ h1 h2 h3 h4 h5 h6 hx h7 h8 h9 h10 =>
    rw [ctx_cact] at h1 h2
    rw [decls_linearise] at hx
    exact ⟨_, _, .wait (.cons (.pending hck hk hsuf) hs), .external h1 h2 ⟨p, blk, rfl, h3, h4, h5, h6⟩ hx h7 h8 h9 h10⟩

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec}

/-- The `Lc` call of an activation is a `Cfg` call of its linearisation. -/
theorem callStep_lc (hok : ∀ U ∈ us, Lc.Ok U) {a : Lc.Act} {k : Lc.Cont} {dst f sig args body term}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m lg l s'}
    (h : Lc.CallStep us E lg a k stk' m (.call dst f sig args) l s') :
    ∃ c, Cfg.CallStep instrSem (us.map linearise) E lg (cact a k.scopes) dst f sig args body term stk m l c := by
  cases h with
  | internal h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    obtain ⟨-, -, hentry, -⟩ := lineariseFunc_spec (check_of_funcIn hok h4)
    rw [← ctx_cact us a k.scopes] at h1 h2
    exact ⟨_, .internal h1 h2 h3a h3b h3c h3d (by rw [funcIn_linearise, h4]; rfl) h5 h6 (bindParams_iff.2 h7) hentry⟩
  | external h1 h2 h3 hx h4 h5 h6 h7 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    rw [← ctx_cact us a k.scopes] at h1 h2
    exact ⟨_, .external h1 h2 h3a h3b h3c h3d (by rw [decls_linearise]; exact hx) h4 h5 h6 h7⟩

theorem not_toAbi_undef {m t m' x} : ¬ Cfg.ToAbi m t .undef m' x := by
  intro h; cases h

/-- What a return needs of the `Lc` state `X`: for the value the `Cfg`
code returns, `X` reaches silently the return of that value, with
memories that agree once the activation's instances are freed. -/
def RetOK (us : List Lc.Unit) (E : EnvSpec) (X : Lc.State) (lg : List Event) (a : Lc.Act) (stk' : List Lc.Frame)
    (m : Mem) (live : List BlockId) (v : Val) : Prop :=
  ∃ kk mm, Star (Lc.lts us E) (X, lg) [] (.ret v kk a stk' mm, lg) ∧ mm.freeAll kk.scopes = m.freeAll live ∧
    (∀ m₁ x, Cfg.ToAbiRet m a.fn.sig.ret v m₁ x → ∃ m₁', Cfg.ToAbiRet mm a.fn.sig.ret v m₁' x ∧
      m₁'.freeAll kk.scopes = m₁.freeAll live) ∧
    (∀ m₁' x, Cfg.ToAbiRet mm a.fn.sig.ret v m₁' x → ∃ m₁, Cfg.ToAbiRet m a.fn.sig.ret v m₁ x ∧
      m₁'.freeAll kk.scopes = m₁.freeAll live)

theorem step_ret {X : Lc.State} {lg : List Event} {a : Lc.Act} {stk : List Cfg.Frame} {stk' : List Lc.Frame}
    {m : Mem} {live : List BlockId} {r : Option AExpr} {i : Nat}
    (hX : ∀ v, Cfg.retVal instrSem (us.map linearise) (cact a live) r = some v → RetOK us E X lg a stk' m live v)
    (hXn : Cfg.retVal instrSem (us.map linearise) (cact a live) r = none → SilentBad (Lc.lts us E) (X, lg))
    (hs : StackR stk stk') {l c}
    (h : Cfg.Step instrSem (us.map linearise) E lg (.run [] (.ret r) (cact a live) stk m) l c) :
    Goal us E i X lg l c := by
  cases h with
  | retInternal hv hni =>
    obtain ⟨kk, mm, hst, hf, -, -⟩ := hX _ hv
    cases hs with
    | cons hf' hs' =>
      cases hf' with
      | internal h1 h2 h3 =>
        refine Goal.pre_star hst (Goal.step (rel_resume h1 h2 h3 hs') ?_)
        show Lc.Step us E _ _ none (.stmt .skip _ _ _ (m.freeAll live))
        rw [← hf]; exact .retInternal hni
  | retIndetUB hv hi =>
    obtain ⟨kk, mm, hst, -, -, -⟩ := hX _ hv
    cases hs with
    | cons hf' hs' =>
      cases hf' with
      | internal => exact Goal.pre_star hst (Goal.bad (.retIndetUB hi))
  | retOut hn hv hT hE =>
    obtain ⟨kk, mm, hst, -, hA, -⟩ := hX _ hv
    obtain ⟨m₁', hT', hf⟩ := hA _ _ hT
    refine Goal.pre_star hst (Goal.step (.wait (recordEv_rel hs)) ?_)
    exact .retOut (notInternal hs hn) hT' (by rw [hf]; exact hE)
  | retOutUB hn hv hno =>
    obtain ⟨kk, mm, hst, -, -, hB⟩ := hX _ hv
    refine Goal.pre_star hst (Goal.bad (.retOutUB (notInternal hs hn) ?_))
    rintro ⟨m₁', x, hT'⟩
    obtain ⟨m₁, hT, -⟩ := hB _ _ hT'
    exact hno ⟨m₁, x, hT⟩
  | retUB hv => exact .inl ⟨hXn hv, .inl rfl⟩

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec}

theorem ite_isNone {α β : Type} (o : Option α) (x y : β) : (if o = none then x else y) = (if o.isNone then x else y) := by
  cases o <;> rfl

theorem retVal_none (a : Lc.Act) (live : List BlockId) :
    Cfg.retVal instrSem (us.map linearise) (cact a live) none = some .void := rfl

theorem retVal_some (a : Lc.Act) (live : List BlockId) (e : AExpr) :
    Cfg.retVal instrSem (us.map linearise) (cact a live) (some e) = e.2.eval (a.ctx us) a.temps := by
  simp only [Cfg.retVal]; rw [ctx_cact]; rfl

theorem retOK_explicit (a : Lc.Act) (k : Lc.Cont) (stk' : List Lc.Frame) (m : Mem) (r : Option AExpr)
    (lg : List Event) :
    (∀ v, Cfg.retVal instrSem (us.map linearise) (cact a k.scopes) r = some v →
      RetOK us E (.stmt (.ret r) k a stk' m) lg a stk' m k.scopes v) ∧
    (Cfg.retVal instrSem (us.map linearise) (cact a k.scopes) r = none →
      SilentBad (Lc.lts us E) (.stmt (.ret r) k a stk' m, lg)) := by
  have hT : ∀ v, Lc.Step us E lg (.stmt (.ret r) k a stk' m) none (.ret v k a stk' m) →
      RetOK us E (.stmt (.ret r) k a stk' m) lg a stk' m k.scopes v := fun v h =>
    ⟨k, m, Star.single (l := none) (lcSilent h), rfl, fun m₁ x h => ⟨m₁, h, rfl⟩, fun m₁ x h => ⟨m₁, h, rfl⟩⟩
  cases r with
  | none =>
    refine ⟨fun v hv => hT v ?_, fun hv => by rw [retVal_none] at hv; cases hv⟩
    rw [retVal_none] at hv; cases hv; exact .retNone
  | some e =>
    refine ⟨fun v hv => hT v (.retSome (by rw [← retVal_some a k.scopes]; exact hv)), fun hv => ?_⟩
    exact ⟨_, Star.single (l := none) (lcSilent (.retSomeUB (by rw [← retVal_some a k.scopes]; exact hv))), .inl trivial⟩

theorem not_toAbi_void {m t m' x} : ¬ Cfg.ToAbi m t .void m' x := by
  intro h; cases h

/-- Returning no value converts to the same ABI value from any memory,
and leaves the memory alone. -/
theorem toAbiRet_void {m m' : Mem} {rt m₁ x} (h : Cfg.ToAbiRet m rt .void m₁ x) :
    m₁ = m ∧ Cfg.ToAbiRet m' rt .void m' x := by
  cases h with
  | void => exact ⟨rfl, .void⟩
  | val h => exact absurd h not_toAbi_void
  | missing => exact ⟨rfl, .missing⟩

theorem retOK_top (a : Lc.Act) (bs : List BlockId) (stk' : List Lc.Frame) (m : Mem) (lg : List Event) (v : Val)
    (hv : Cfg.retVal instrSem (us.map linearise) (cact a (Lc.Cont.scope bs .stop).scopes) none = some v) :
    RetOK us E (.stmt .skip (.scope bs .stop) a stk' m) lg a stk' m (Lc.Cont.scope bs .stop).scopes v := by
  rw [retVal_none] at hv; cases hv
  have hs : Star (Lc.lts us E) (.stmt .skip (.scope bs .stop) a stk' m, lg) []
      (.ret .void .stop a stk' (m.freeAll bs), lg) :=
    Star.step (l := none) (lcSilent Lc.Step.skipScope) (Star.single (l := none) (lcSilent Lc.Step.skipStop))
  have hsc : (Lc.Cont.scope bs .stop).scopes = bs := by simp [Lc.Cont.scopes]
  refine ⟨.stop, m.freeAll bs, hs, by rw [hsc]; rfl, fun m₁ x h => ?_, fun m₁ x h => ?_⟩
  · obtain ⟨rfl, h'⟩ := toAbiRet_void (m' := m.freeAll bs) h
    exact ⟨_, h', by rw [hsc]; rfl⟩
  · obtain ⟨rfl, h'⟩ := toAbiRet_void (m' := m) h
    exact ⟨_, h', by rw [hsc]; rfl⟩

/-- A `Cfg` jump: `Lc` catches up. -/
theorem step_jump {a : Lc.Act} (hck : a.fn.check = true) {s k stk stk' m env l lg}
    (hsi : SI (lineariseFunc a.fn) a.slots env s k ([], goto l)) (hstk : StackR stk stk') {lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg (.run [] (goto l) (cact a k.scopes) stk m) lb c) :
    Goal us E 1 (.stmt s k a stk' m) lg lb c := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  cases h with
  | @jump _ _ _ _ blk _ htake =>
    obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
    simp only [Cfg.evalList, List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := catchup (us := us) (E := E) hl a stk' m lg (msize s k + 1) (Nat.lt_succ_self _) hsi hblk
    have hc : (cact a k.scopes).enter blk [] = cact a k₂.scopes := by
      simp [Cfg.Act.enter, Cfg.Temps.setAll, cact, h2]
    rw [hc]
    have hr := Rel.run (t := (blk.body, blk.term)) (stk := stk) (m := m) hck h1 (Suffix.blk hblk) hstk
    rcases h3 with h3 | ⟨hj, rfl, rfl⟩
    · exact .inr ⟨_, _, hr, .inl (by simpa using h3)⟩
    · exact .inr ⟨_, _, hr, .inr ⟨by simp only [Option.toList, List.append_nil]; exact .refl _,
        by rw [hj]; exact Nat.zero_lt_one⟩⟩
  | edgeUB hev => simp [Cfg.evalList] at hev

/-- Arriving at a block that a label runs. -/
theorem arrive {F : Cfg.Func} (hl : Labels F) {a : Lc.Act} {stk' m s k env t₀ l blk} (lg : List Event)
    (hsi : SI F a.slots env s k t₀) (hr : Runs F l t₀) (hblk : F.block l = some blk) :
    ∃ s₂ k₂ env₂, SI F a.slots env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
      Star (Lc.lts us E) (.stmt s k a stk' m, lg) [] (.stmt s₂ k₂ a stk' m, lg) := by
  rcases hr with rfl | ⟨hb, -⟩
  · obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := catchup (us := us) (E := E) hl a stk' m lg (msize s k + 1) (Nat.lt_succ_self _) hsi hblk
    rcases h3 with h3 | ⟨-, rfl, rfl⟩
    · exact ⟨s₂, k₂, env₂, h1, h2, h3.star⟩
    · exact ⟨_, _, env₂, h1, h2, .refl _⟩
  · rw [hb] at hblk; cases hblk
    exact ⟨s, k, env, hsi, rfl, .refl _⟩

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec}

/-- **A `Cfg` step of running code is matched.** -/
theorem step_run (hok : ∀ U ∈ us, Lc.Ok U) : ∀ (n : Nat) {s : Lc.Stmt} {k : Lc.Cont} {a : Lc.Act}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m : Mem} {env : List Ctl} {t : Tail},
    msize s k < n → a.fn.check = true → SI (lineariseFunc a.fn) a.slots env s k t →
    Suffix (lineariseFunc a.fn) t → StackR stk stk' → ∀ {lg l c},
    Cfg.Step instrSem (us.map linearise) E lg (.run t.1 t.2 (cact a k.scopes) stk m) l c →
    Goal us E (jidx t) (.stmt s k a stk' m) lg l c
  | 0, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, k, a, stk, stk', m, env, t, hn, hck, ⟨kt, st, hk, hs, hb, ht⟩, hsuf, hstk, lg, l, c, hstep => by
    obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
    subst ht
    cases s with
    | skip =>
      cases hk with
      | top =>
        exact step_ret (fun v hv => retOK_top a _ stk' m lg v hv) (fun hv => by rw [retVal_none] at hv; cases hv)
          hstk hstep
      | seq hk' hs' hb' =>
        exact Goal.pre .skipSeq (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck
          ⟨_, _, hk', hs', hb', rfl⟩ hsuf hstk hstep)
      | block hk' hr => exact step_jump hck (SI.skip (.block hk' hr)) hstk hstep
      | loop hk' hr hs' hb' hh => exact step_jump hck (SI.skip (.loop hk' hr hs' hb' hh)) hstk hstep
      | jump hk' hb' hj => exact step_jump hck (SI.skip (.jump hk' hb' hj)) hstk hstep
      | @scope env₀ k₀ kt₀ ss bs hk' hm =>
        cases hstep with
        | free =>
          have hi := instances_eq (a := cact a (Lc.Cont.scope bs k₀).scopes) (r := k₀.scopes) hm rfl
          simp only [hi]
          have hc : { cact a (Lc.Cont.scope bs k₀).scopes with
              live := Cfg.eraseEach (cact a (Lc.Cont.scope bs k₀).scopes).live bs } = cact a k₀.scopes := by
            simp [cact, Lc.Cont.scopes, eraseEach_append]
          rw [hc]
          exact Goal.step (Rel.run (t := kt₀) hck (SI.skip hk') hsuf.tail hstk) .skipScope
    | seq s₁ s₂ =>
      have ⟨hs₁, hs₂⟩ := hs.seq
      have hb₁ : Built (lineariseFunc a.fn) (go s₁ env (go s₂ env kt st).1 (go s₂ env kt st).2).2 := hb
      exact Goal.pre .seq (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck
        ⟨_, _, .seq hk hs₂ hb₁.go, hs₁, hb, rfl⟩ hsuf hstk hstep)
    | block body =>
      have hb₁ : Built (lineariseFunc a.fn)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb
      exact Goal.pre .block (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck
        ⟨_, _, .block hk (mat_runs hl hb₁.go), hs.block _, hb, rfl⟩ hsuf hstk hstep)
    | loop body => exact step_jump hck ⟨kt, st, hk, hs, hb, rfl⟩ hstk hstep
    | instr i =>
      cases hstep with
      | @op _ _ _ _ _ _ ρ' m' hc hx =>
        rw [ctx_cact] at hx
        exact Goal.step (Rel.run (a := { a with temps := ρ' }) (t := kt) hck (SI.skip hk) hsuf.tail hstk) (.instr hx)
      | opUB hc hno =>
        refine Goal.bad (.instrUB hc fun ⟨ρ', m', h⟩ => hno ⟨ρ', m', ?_⟩)
        show InstrStep _ _ _ _ _ _; rw [ctx_cact]; exact h
      | call hcs =>
        obtain ⟨i', s', hr, hlc⟩ := callStep_cfg hok hck hk hsuf.tail hstk hcs
        exact Goal.step hr (.call hlc)
      | callUB hno =>
        exact Goal.bad (.callUB rfl fun ⟨l', s', h⟩ => hno (by
          obtain ⟨c', hc'⟩ := callStep_lc (stk := stk) (body := kt.1) (term := kt.2) hok h
          exact ⟨l', c', hc'⟩))
    | ite c sa sb =>
      have hsab := hs.ite
      have hbtb : Built (lineariseFunc a.fn) (go sb env ([], goto (mat kt st).1)
          (mat (go sa env ([], goto (mat kt st).1) (mat kt st).2).1 (go sa env ([], goto (mat kt st).1) (mat kt st).2).2).2).2 :=
        Built.mat hb
      have hbla := hbtb.go
      have hbta := hbla.mat
      have hbl0 := hbta.go
      have hk0 := hk.of_runs (mat_runs hl hbl0)
      have hra := mat_runs hl hbla
      have hrb := mat_runs hl hb
      cases hstep with
      | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
        rw [ctx_cact] at hv
        obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
        have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
        subst hvs
        have hc : (cact a k.scopes).enter blk [] = cact a k.scopes := by simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
        rw [hc]
        have hlc : Lc.Step us E lg (.stmt (.ite c sa sb) k a stk' m) none (.stmt (if bb then sa else sb) k a stk' m) :=
          .ite hv htr
        cases bb with
        | true =>
          obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := arrive (us := us) (E := E) (stk' := stk') (m := m) hl lg
            ⟨_, _, hk0, hsab.1, hbta, rfl⟩ hra hblk
          rw [← h2]
          exact .inr ⟨_, _, Rel.run hck h1 (Suffix.blk hblk) hstk, .inl (by simpa using plus_cons (lcSilent hlc) h3)⟩
        | false =>
          obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := arrive (us := us) (E := E) (stk' := stk') (m := m) hl lg
            ⟨_, _, hk0, hsab.2, hbtb, rfl⟩ hrb hblk
          rw [← h2]
          exact .inr ⟨_, _, Rel.run hck h1 (Suffix.blk hblk) hstk, .inl (by simpa using plus_cons (lcSilent hlc) h3)⟩
      | branchUB hno =>
        exact Goal.bad (.iteUB fun v h => hno v (by rw [ctx_cact]; exact h))
      | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev
    | exit n' =>
      obtain ⟨SS, X, k', env', kt', l', h1, h2, h3, h4, h5⟩ := exit_spec hk hs.exit []
      have ht : (go (.exit n') env kt st).1 = (freeOf SS, goto l') := by show exitTail env n' [] = _; simpa using h2
      by_cases hSS : SS = []
      · subst hSS
        have ht' : (go (.exit n') env kt st).1 = ([], goto l') := ht
        have hsi : SI (lineariseFunc a.fn) a.slots env (.exit n') k ([], goto l') := ⟨kt, st, hk, hs, hb, ht'.symm⟩
        rw [ht'] at hstep ⊢
        exact step_jump hck hsi hstk hstep
      · rw [freeOf_cons hSS] at ht
        rw [ht] at hstep hsuf ⊢
        cases hstep with
        | free =>
          have hsc := Lc.Cont.scopes_exitOut h1
          have hi := instances_eq (a := cact a k.scopes) (r := k'.scopes) h3 hsc
          simp only [hi]
          have hc : { cact a k.scopes with live := Cfg.eraseEach (cact a k.scopes).live X } = cact a k'.scopes := by
            simp [cact, hsc, eraseEach_append]
          rw [hc]
          exact Goal.step (Rel.run (t := ([], goto l')) hck (SI.skip (h4.of_runs h5)) hsuf.tail hstk) (.exit h1)
    | scope ss body =>
      obtain ⟨hnd, hdisj, hsb⟩ := hs.scope
      cases hstep with
      | @alloc _ _ _ _ _ _ σ' m' bs hA =>
        have hA' := allocSlots_iff.1 hA
        obtain ⟨hm, hout⟩ := allocSlots_slots hA' hnd
        have hk' := KI.scope (hk.slots (fun x hx => hout x fun h => hdisj x h hx)
          (fun x hx => hout x fun h => hs.par x (by simp [Lc.Stmt.binders, h]) hx)) hm
        exact Goal.step (Rel.run (a := { a with slots := σ' }) (k := .scope bs k) hck ⟨_, st, hk', hsb, hb, rfl⟩
          hsuf.tail hstk) (.scope hA')
      | allocUB hd hno =>
        exact Goal.bad (.scopeUB hd fun ⟨σ', m', bs, h⟩ => hno ⟨σ', m', bs, allocSlots_iff.2 h⟩)
    | ret r =>
      have hX := retOK_explicit (us := us) (E := E) a k stk' m r lg
      exact step_ret hX.1 hX.2 hstk hstep

end VerifiedCC.Compile.Linearise
