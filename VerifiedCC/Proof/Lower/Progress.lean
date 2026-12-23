/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ProgressCodeOK

/-!
# The target's progress

`BSim.progress` of `bsimAt`: at every related state that is not final, C has
gone wrong, or C is stuck, or `Lc` has a step.

* `lc_stmt_step`: an `Lc` statement has a step (possibly to undefined
  behaviour) unless it is an `exit` with no enclosing construct to leave
  or a `scope` with an undeclared slot, which the first statement of
  the code still to run is not (`CodeOK`): for a statement match from
  `StRAt.allOK`, for an expression match from `ExprFactsAt.codeOK`;
  it takes no flag;

and, each at the flag `fl` of the lowering (`MSAt`, `RetsOKAt fl`,
`RelAt`, `ExprFactsAt fl`):
* a returning activation: C goes wrong silently, or C is stuck, or `Lc`
  steps (`ret_progress`);
* the environment, with a call pending, computes silently (or breaks
  the call's contract); with an internal caller on top it may always
  terminate the process (`exit`, no operations).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}
  {fl : Bool}

/-- **An `Lc` statement has a step** when the first statement of the
code it runs is `CodeOK`. -/
theorem lc_stmt_step {S : St} {K : Lc.Cont} {a : Lc.Act} {stk : List Lc.Frame} {m : C.Mem}
    (hc : CodeOK a.fn (cfg S K).1 (cfg S K).2) : ∃ l t, Lc.Step us E log (.stmt S K a stk m) l t := by
  cases S with
  | skip =>
    cases K with
    | stop => exact ⟨_, _, .skipStop⟩
    | seq => exact ⟨_, _, .skipSeq⟩
    | block => exact ⟨_, _, .skipBlock⟩
    | loop => exact ⟨_, _, .skipLoop⟩
    | scope => exact ⟨_, _, .skipScope⟩
  | instr i =>
    cases hi : Cfg.isCall i with
    | true =>
      by_cases h : ∃ l s, Lc.CallStep us log a K stk m i l s
      · obtain ⟨l, s, h⟩ := h; exact ⟨_, _, .call h⟩
      · exact ⟨_, _, .callUB hi h⟩
    | false =>
      cases hv : Cfg.isVol i with
      | true =>
        by_cases h : ∃ ev ρ' m', VolInstrStep (a.ctx us) a.temps i m ev ρ' m'
        · obtain ⟨ev, ρ', m', h⟩ := h; exact ⟨_, _, .vol h⟩
        · exact ⟨_, _, .volUB hv h⟩
      | false =>
        by_cases h : ∃ ρ' m', InstrStep (a.ctx us) a.temps i m ρ' m'
        · obtain ⟨ρ', m', h⟩ := h; exact ⟨_, _, .instr h⟩
        · by_cases hx : Cfg.ExposeFails (fun e => e.eval (a.ctx us) a.temps) m i
          · cases i <;> simp only [Cfg.ExposeFails] at hx
            exact ⟨_, _, .exposeRefused hx⟩
          · exact ⟨_, _, .instrUB hi hv h hx⟩
  | seq => exact ⟨_, _, .seq⟩
  | ite c s₁ s₂ =>
    by_cases h : ∃ v b, c.eval (a.ctx us) a.temps = some v ∧ C.truth m v = some b
    · obtain ⟨v, b, hv, hb⟩ := h; exact ⟨_, _, .ite hv hb⟩
    · refine ⟨_, _, .iteUB fun v hv => ?_⟩
      cases hb : C.truth m v with
      | none => rfl
      | some b => exact absurd ⟨v, b, hv, hb⟩ h
  | block => exact ⟨_, _, .block⟩
  | loop => exact ⟨_, _, .loop⟩
  | exit n =>
    have h : ((kflat K).2.exitOut n).isSome := hc (.exit n) (kflat K).1 rfl
    rw [← exitOut_kflat] at h
    obtain ⟨⟨bs, k'⟩, he⟩ := Option.isSome_iff_exists.1 h
    exact ⟨_, _, .exit he⟩
  | scope ss b =>
    by_cases h : ∃ σ' m' bs, AllocSlots a.fn.slots (a.fn.tables.declTy a.unit) a.slots m ss σ' m' bs
    · obtain ⟨σ', m', bs, h⟩ := h; exact ⟨_, _, .scope h⟩
    · exact ⟨_, _, .scopeUB (hc (.scope ss b) (kflat K).1 rfl) h⟩
  | ret v =>
    cases v with
    | none => exact ⟨_, _, .retNone⟩
    | some e =>
      cases he : e.2.eval (a.ctx us) a.temps with
      | none => exact ⟨_, _, .retSomeUB he⟩
      | some v => exact ⟨_, _, .retSome he⟩
  | trap => exact ⟨_, _, .trap⟩
  | dynAlloc s n dims =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (show (dynDecl a.fn.dyns s).isSome from hc (.dynAlloc s n dims) (kflat K).1 rfl)
    by_cases h : ∃ sz ds t, n.eval (a.ctx us) a.temps = some (.int sz) ∧
        evalDims (Expr.eval (a.ctx us) a.temps) dims = some ds ∧ dynSnap a.fn.tables d.type ds sz = some t ∧
        ∃ pl, C.Mem.Consistent (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1 pl
    · obtain ⟨sz, ds, t, h1, h2, h3, h4⟩ := h; exact ⟨_, _, .dynAlloc h1 hd h2 h3 h4⟩
    · exact ⟨_, _, .dynAllocUB hd h⟩
  | dynFree ss => exact (hc (.dynFree ss) (kflat K).1 rfl).elim
  | dynExit ss j => exact (hc (.dynExit ss j) (kflat K).1 rfl).elim
  | alloca x n =>
    by_cases h : ∃ sz, n.eval (a.ctx us) a.temps = some (.int sz) ∧
        ∃ pl, C.Mem.Consistent (allocDyn m sz (.object true)).1 pl
    · obtain ⟨sz, h1, h2⟩ := h; exact ⟨_, _, .alloca h1 h2⟩
    · exact ⟨_, _, .allocaUB h⟩
  | label => exact ⟨_, _, .labelS⟩
  | case => exact ⟨_, _, .caseS⟩
  | dflt => exact ⟨_, _, .dfltS⟩
  | goto l path =>
    obtain ⟨fs, t, hs, hd⟩ := hc (.goto l path) (kflat K).1 rfl
    by_cases hl : ∃ b ∈ K.scopes, b ∉ (Lc.keptPart a K.scopes fs K.base).1.scopes
    · exact ⟨_, _, .gotoLeave hs rfl hl⟩
    · have hl' : ∀ b ∈ K.scopes, b ∈ (Lc.keptPart a K.scopes fs K.base).1.scopes := fun b hb =>
        Classical.byContradiction fun hn => hl ⟨b, hb, hn⟩
      by_cases he : ∃ a' m' k', Lc.Enter a m (Lc.keptPart a K.scopes fs K.base).2
          (Lc.keptPart a K.scopes fs K.base).1 a' m' k'
      · obtain ⟨a', m', k', he⟩ := he; exact ⟨_, _, .gotoS hs rfl hl' he⟩
      · obtain ⟨pre, hpre⟩ := Lc.keptPart_suffix a K.scopes (rfl : Lc.keptPart a K.scopes fs K.base = _)
        exact ⟨_, _, .gotoUB hs rfl hl' (fun ss hss => hd ss (by rw [hpre]; exact List.mem_append_right _ hss)) he⟩
  | switch e body =>
    have hd := hc (.switch e body) (kflat K).1 rfl
    by_cases hv : ∃ n, e.eval (a.ctx us) a.temps = some (.int n)
    · obtain ⟨n, hv⟩ := hv
      cases hsel : Lc.selectCase n body with
      | none => exact ⟨_, _, .switchSkip hv hsel⟩
      | some p =>
        obtain ⟨fs, t⟩ := p
        by_cases he : ∃ a' m' k', Lc.Enter a m fs (.block K) a' m' k'
        · obtain ⟨a', m', k', he⟩ := he; exact ⟨_, _, .switchV hv hsel he⟩
        · exact ⟨_, _, .switchEnterUB hv hsel (hd n fs t hsel) he⟩
    · exact ⟨_, _, .switchUB fun n h => hv ⟨n, h⟩⟩

/-- A returning activation: C goes wrong silently (`retNoreturnUB`,
`retOutShareUB`), or C is stuck at the related state, or `Lc` steps. -/
theorem ret_progress (hR : RetsOKAt fl ps) {i v k a stk m K a' stk' m'}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hd : a.resDest = none) :
    SilentBad (C.openLTS (srcL ps) E) (.ret v k a stk m, log) ∨
      (C.openLTS (srcL ps) E).Stuck (.ret v k a stk m, log) ∨ ∃ l t, Lc.Step us E log (.ret v K a' stk' m') l t := by
  -- Returning from a `_Noreturn` function is undefined (`Step.retNoreturnUB`).
  by_cases hnr : (srcL ps).NoreturnFn a.fn
  · exact .inl ⟨(.wrong, log), Star.single (l := none) ⟨.retNoreturnUB hnr, by simp⟩, .inl trivial⟩
  -- A supported external return (`noAbiTy` false) that some conversion
  -- completes at some choice of addresses, but whose closure no
  -- conversion at any can share after `freeAll`, is undefined
  -- (`Step.retOutShareUB`, issue #309, #1132).
  by_cases hbad : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') ∧
      C.noAbiTy (srcL ps).target a.fn.type.ret.ty = false ∧
      (∃ f m₁ r, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (m.withAddrs f)
        a.fn.type.ret.ty.nonAtomic v m₁ r) ∧ ¬ ∃ f m₁ r m₃, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit)
          ((srcL ps).enums a.unit) (m.withAddrs f) a.fn.type.ret.ty.nonAtomic v m₁ r ∧
          (m₁.freeAll k.scopes).ExposeClosure [v] m₃
  · obtain ⟨hne, hna, hto, hcl⟩ := hbad
    exact .inl ⟨(.wrong, log), Star.single (l := none) ⟨.retOutShareUB hne hd hna hto hcl, by simp⟩, .inl trivial⟩
  refine .inr ?_
  by_cases hin : ∃ dst k' a'' stk₀, stk' = .internal dst k' a'' :: stk₀
  · obtain ⟨dst, k', a'', stk₀, rfl⟩ := hin
    by_cases hv : v.Indet
    · exact .inr ⟨_, _, .retIndetUB hv⟩
    · exact .inr ⟨_, _, .retInternal hv⟩
  have hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀ := fun dst k' a'' stk₀ h =>
    hin ⟨dst, k', a'', stk₀, h⟩
  by_cases hr : ∃ f m₁ r, Cfg.ToAbiRet (m'.withAddrs f) a'.fn.sig.ret v m₁ r
  · by_cases hx : ∃ m₁ r m₃ m₄ sn, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄ ∧ m₄.SnapOK sn
    · obtain ⟨m₁, r, m₃, m₄, sn, h₁, h₂, h₃, h₄⟩ := hx
      exact .inr ⟨_, _, .retOut hn h₁ h₂ h₃ h₄⟩
    by_cases hrf : (∃ f m₁ r m₃, Cfg.ToAbiRet (m'.withAddrs f) a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃) ∧ ¬ ∃ m₁ r m₃ m₄, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄
    · obtain ⟨⟨f, m₁, r, m₃, h₁, h₂⟩, h₃⟩ := hrf
      exact .inr ⟨_, _, .retOutRefused hn h₁ h₂ h₃⟩
    · refine .inl ⟨id, id, id, id, id, fun l s' hst => ?_⟩
      cases hms with
      | ret hA hk _ hsk _ hm =>
        have hrt := hR _ _ _ _ _ hA.prog (hA.scalar_of_none hd) hA.fn
        -- C's conversions, at any choice of addresses, are `Lc`'s.
        have toLc : ∀ {f m₁ r}, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (m.withAddrs f)
            a.fn.type.ret.ty.nonAtomic v m₁ r → Cfg.ToAbiRet (m'.withAddrs f) a'.fn.sig.ret v (m₁.withExt m'.extDefs) r := by
          intro f m₁ r h₁
          rw [retTyR_nonAtomic hrt] at h₁
          have h₁' := (toAbiRetAt_c hrt h₁).ext m'.extDefs
          rw [hm.eq_withExt, ← C.Mem.withAddrs_withExt, C.Mem.withExt_withExt] at h₁'
          exact h₁'
        have toLc₀ : ∀ {m₁ r}, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m
            a.fn.type.ret.ty.nonAtomic v m₁ r → Cfg.ToAbiRet m' a'.fn.sig.ret v (m₁.withExt m'.extDefs) r := by
          intro m₁ r h₁
          rw [retTyR_nonAtomic hrt] at h₁
          have h₁' := (toAbiRetAt_c hrt h₁).ext m'.extDefs
          rwa [hm] at h₁'
        obtain ⟨s₂, l₂⟩ := s'
        obtain ⟨hs', -⟩ := hst
        dsimp only at hs'
        cases hs' with
        | retInternal => exact hsk.notInternal hn _ _ _ _ _ rfl
        | retIndetUB => exact hsk.notInternal hn _ _ _ _ _ rfl
        | retOut _ _ h₁ h₂ h₃ h₄ =>
          have h₂' := h₂.ext m'.extDefs
          rw [freeAll_ext, hk] at h₂'
          exact hx ⟨_, _, _, _, _, toLc₀ h₁, h₂', h₃.ext m'.extDefs, h₄.ext m'.extDefs⟩
        | retOutRefused _ _ h₁ h₂ h₃ =>
          have h₂' := h₂.ext m'.extDefs
          rw [freeAll_ext, hk] at h₂'
          refine hrf ⟨⟨_, _, _, _, toLc h₁, h₂'⟩, fun ⟨m₁l, rl, m₃l, m₄l, g₁, g₂, g₃⟩ => h₃ ⟨m₁l.withExt m.extDefs, rl,
            m₃l.withExt m.extDefs, m₄l.withExt m.extDefs, ?_, ?_, g₃.ext _⟩⟩
          · rw [hm.eq_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (g₁.ext _)
          · rw [hk, ← freeAll_ext]; exact g₂.ext _
        | retNoreturnUB h => exact hnr h
        | retOutShareUB hne' _ hna h₁ hcl => exact hbad ⟨hne', hna, h₁, hcl⟩
        | retOutMem _ h | retOutMemMissing _ h | retOutMemShareUB _ h | retOutMemMissingShareUB _ h
          | retOutMemGone _ h | retOutMemRefused _ h | retOutMemMissingRefused _ h => exact nomatch hd.symm.trans h
        | retOutUB _ _ _ _ hno =>
          obtain ⟨f, m₁, r, h⟩ := hr
          refine hno ⟨f, m₁.withExt m.extDefs, r, ?_⟩
          rw [hm.eq_withExt, ← C.Mem.withAddrs_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (h.ext _)
  · exact .inr ⟨_, _, .retOutUB hn hr⟩

/-- The environment in control, with a frame on the stack, has a step. -/
theorem wait_progress {stk' : List Lc.Frame} {m' : C.Mem} (hne : stk' ≠ []) :
    ∃ l t, Lc.Step us E log (.wait stk' m') l t := by
  match stk', hne with
  | .pending f args hist rt dst k a :: stk₀, _ => exact ⟨_, _, .envIdle⟩
  | .internal dst k a :: stk₀, _ => exact ⟨_, _, .exit_ (s := 0) trivial .nil⟩

/-- **Progress of a matching state.** -/
theorem ms_progress {vo : Bool} (hU : Progress.UnitsAt fl vo (srcL ps)) (hR : RetsOKAt fl ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m mL code B a' → CodeOK a'.fn code B)
    {i t s₁} (hms : MSAt EM ps us fl i t s₁) (hinv : InvAt fl vo ps s₁) (hf : ¬ (Lc.lts us E).final (t, log)) :
    SilentBad (C.openLTS (srcL ps) E) (s₁, log) ∨ (C.openLTS (srcL ps) E).Stuck (s₁, log) ∨
      (t = .trapped ∨ t = .refused) ∨ ∃ l t', Lc.Step us E log t l t' := by
  cases hms with
  | stmt hA hX _ hs =>
    rcases hs.allOK (hA.slotsDecl hX) with h | h
    · exact .inr (.inr (.inr (lc_stmt_step h.codeOK)))
    · exact .inr (.inr (.inr (h _ _ _ _ _ rfl rfl)))
  | expr hA hX _ hc => exact .inr (.inr (.inr (lc_stmt_step (hcode hA hX hc))))
  | ret hA hk hrv hs hdc hm =>
    exact (ret_progress (i := i) hR (.ret hA hk hrv hs hdc hm) (hinv.retNoMem hU).2.2).imp_right (Or.imp_right .inr)
  | @wait _ _ _ stk' => exact .inr (.inr (.inr (wait_progress fun h => hf (by subst h; trivial))))
  | halted => exact absurd trivial hf
  | trapped => exact .inr (.inr (.inl (.inl rfl)))
  | refused => exact .inr (.inr (.inl (.inr rfl)))
  | entry _ _ _ _ _ hb hS hex =>
    obtain ⟨ρ', m'', hi⟩ := hex
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hb]; exact .inr (.inr (.inr ⟨_, _, .seq⟩))
    · exact .inr (.inr (.inr ⟨_, _, .instr hi⟩))

/-- **The target's progress** (`BSim.progress` of `bsimAt`). -/
theorem rel_progress (hR : RetsOKAt fl ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m mL code B a' → CodeOK a'.fn code B)
    {vo : Bool} (hU : Progress.UnitsAt fl vo (srcL ps)) {i t s}
    (h : RelAt EM ps us fl vo E i t s) (hf : ¬ (Lc.lts us E).final t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ (∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).Stuck s') ∨
      (Lc.lts us E).fault t ∨ (Lc.lts us E).trap t ∨ ∃ l t', (Lc.lts us E).step t l t' := by
  obtain ⟨t, log⟩ := t
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv, _⟩⟩ := h
  · exact .inl hb
  · dsimp only at hlog; subst hlog
    rcases ms_progress hU hR hcode hms hinv hf with hb | hst | (rfl | rfl) | ⟨l, t', ht⟩
    · obtain ⟨v, hv, hu⟩ := hb
      exact .inl ⟨v, hs.trans hv, hu⟩
    · exact .inr (.inl ⟨_, hs, hst⟩)
    · exact .inr (.inr (.inr (.inl trivial)))
    · exact .inr (.inr (.inl trivial))
    · exact .inr (.inr (.inr (.inr ⟨l, (t', s.2 ++ l.toList), ht, rfl⟩)))

end VerifiedCC.Proof.Lower
