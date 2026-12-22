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
  steps: with no result object (`ret_progress`), with one and the value
  `.void` (`MSAt.ret`'s condition; in supported typed source, a fall
  through the closing `}`; `retMissing_progress`), and at the last window
  of the return of a result in memory (`RetWin.ret`,
  `retMemRet_progress`); at the two earlier windows `Lc`'s statement
  steps (`lc_stmt_step`);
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
        · exact ⟨_, _, .instrUB hi hv h⟩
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
  | dynAlloc s n =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (show (dynDecl a.fn.dyns s).isSome from hc (.dynAlloc s n) (kflat K).1 rfl)
    by_cases h : ∃ sz, n.eval (a.ctx us) a.temps = some (.int sz) ∧
        ∃ pl, C.Mem.Consistent (allocDyn m sz (.object true)).1 pl
    · obtain ⟨sz, h1, h2⟩ := h; exact ⟨_, _, .dynAlloc h1 hd h2⟩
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
  -- completes, but whose closure no conversion can share after `freeAll`,
  -- is undefined (`Step.retOutShareUB`, issue #309).
  by_cases hbad : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') ∧
      C.noAbiTy (srcL ps).target a.fn.type.ret.ty = false ∧
      (∃ m₁ r, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m a.fn.type.ret.ty.nonAtomic
        v m₁ r) ∧ ¬ ∃ m₁ r m₃, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m
          a.fn.type.ret.ty.nonAtomic v m₁ r ∧ (m₁.freeAll k.scopes).ExposeClosure [v] m₃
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
  by_cases hr : ∃ m₁ r, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r
  · by_cases hx : ∃ m₁ r m₃ sn, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃ ∧ m₃.SnapOK sn
    · obtain ⟨m₁, r, m₃, sn, h₁, h₂, h₃⟩ := hx
      exact .inr ⟨_, _, .retOut hn h₁ h₂ h₃⟩
    · refine .inl ⟨id, id, id, id, id, fun l s' hst => ?_⟩
      cases hms with
      | retMem _ _ _ _ _ _ _ _ hw => cases hw
      | ret hA hk _ hsk _ hm =>
        have hrt := hR _ _ _ _ _ hA.prog (hA.scalar_of_none hd) hA.fn
        obtain ⟨s₂, l₂⟩ := s'
        obtain ⟨hs', -⟩ := hst
        dsimp only at hs'
        cases hs' with
        | retInternal => exact hsk.notInternal hn _ _ _ _ _ rfl
        | retIndetUB => exact hsk.notInternal hn _ _ _ _ _ rfl
        | retOut _ _ h₁ h₂ h₃ =>
          rw [retTyR_nonAtomic hrt] at h₁
          have h₁' := (toAbiRetAt_c hrt h₁).ext m'.extDefs
          rw [hm] at h₁'
          have h₂' := h₂.ext m'.extDefs
          rw [freeAll_ext, hk] at h₂'
          exact hx ⟨_, _, _, _, h₁', h₂', h₃.ext m'.extDefs⟩
        | retNoreturnUB h => exact hnr h
        | retOutShareUB hne' _ hna h₁ hcl => exact hbad ⟨hne', hna, h₁, hcl⟩
        | retOutMem _ h | retOutMemMissing _ h | retOutMemShareUB _ h | retOutMemMissingShareUB _ h
          | retOutMemGone _ h => exact nomatch hd.symm.trans h
        | retOutUB _ _ _ _ hno =>
          obtain ⟨m₁, r, h⟩ := hr
          refine hno ⟨m₁.withExt m.extDefs, r, ?_⟩
          rw [hm.eq_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (h.ext _)
  · exact .inr ⟨_, _, .retOutUB hn hr⟩

/-- A returning activation with a result object, related by `MSAt.ret`,
whose value is then `.void` (the relation's condition; in supported
typed source it comes from falling through the closing `}`): C goes
wrong silently
(`retNoreturnUB`, `retOutMemMissingShareUB`), or `Lc` returns any bits
at the pointer result type (`ToAbiRet.missing`), after the closure and
with a snapshot C's would have (`retOutMemMissing`). -/
theorem retMissing_progress {vo : Bool} {i v k a stk m K a' stk' m' p}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt fl vo ps (.ret v k a stk m))
    (hp : a.resDest = some p) :
    SilentBad (C.openLTS (srcL ps) E) (.ret v k a stk m, log) ∨ ∃ l t, Lc.Step us E log (.ret v K a' stk' m') l t := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret hA hk _ hs _ hm hrn =>
    obtain rfl : v = .void := hrn.resolve_left (by rw [hp]; nofun)
    by_cases hnr : (srcL ps).NoreturnFn a.fn
    · exact .inl ⟨(.wrong, log), Star.single (l := none) ⟨.retNoreturnUB hnr, by simp⟩, .inl trivial⟩
    have hne := cNotInternal_of_res hinv hp
    by_cases hcl : ∃ m₃, (m.freeAll k.scopes).ExposeClosure [] m₃
    · obtain ⟨m₃, hcl⟩ := hcl
      obtain ⟨hm₂, -⟩ := Progress.MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hinv.sinv.1)
      have hsn := snapOK_snapOf ((exposeClosure_pres hcl) hm₂.1).1
      have hcl' := exposeClosure_void.2 (hcl.ext (d := m'.extDefs))
      rw [freeAll_ext, hm, hk] at hcl'
      have h₁ : Cfg.ToAbiRet m' a'.fn.sig.ret .void m' (some (.mk 64 0)) := by
        rw [hA.sigRet_mem hp]; exact .missing (t := .ptr) rfl
      exact .inr ⟨_, _, .retOut (notInternal_of_res hinv hp hs) h₁ hcl' (hsn.ext (d := m'.extDefs))⟩
    · exact .inl ⟨(.wrong, log), Star.single (l := none) ⟨.retOutMemMissingShareUB hne hp hcl, by simp⟩, .inl trivial⟩

/-- **The return of a result in memory, after the copy and the exposure**
(`RetWin.ret`): C goes wrong silently (`retNoreturnUB`, or
`retOutMemShareUB` with `Lc`'s exposure), or `Lc` steps. A closure of
the returned address is one of the original returned aggregate `.agg bs`
(`exposeClosure_ptr_agg`; the exposure premise is of the padded bytes
`bs'`), after which C has a snapshot (`MInv`), so `Lc` has one. -/
theorem retMemRet_progress {vo : Bool} {bs k a stk m K a' stk' mL p n al bs' b off mS mX P}
    (hinv : InvAt fl vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some n)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (hs : StkRAt EM ps us fl stk stk') (hk : K.scopes = k.scopes)
    (hef : mS.ExposeFrags bs' mX) (hm : MemEq mX mL) :
    SilentBad (C.openLTS (srcL ps) E) (.ret (.agg bs) k a stk m, log) ∨
      ∃ l t, Lc.Step us E log (.ret (.ptr p) K a' stk' mL) l t := by
  by_cases hnr : (srcL ps).NoreturnFn a.fn
  · exact .inl ⟨(.wrong, log), Star.single (l := none) ⟨.retNoreturnUB hnr, by simp⟩, .inl trivial⟩
  have hne := cNotInternal_of_res hinv hp
  have hn' := notInternal_of_res hinv hp hs
  have hsig := hA.sigRet_mem hp
  obtain ⟨hP, -⟩ := storeAgg_facts hst (by have := hinv.resSize hp hn; omega)
  have hPL : Pinned mL p b off := by rw [← hm]; exact (hP.keep (pk_exposeFrags hef)).keep (pk_withExt _ _)
  by_cases hr : ¬ ∃ m₁ r, Cfg.ToAbiRet mL a'.fn.sig.ret (.ptr p) m₁ r
  · exact .inr ⟨_, _, .retOutUB hn' hr⟩
  by_cases hcl : ∃ m₁ r m₃, Cfg.ToAbiRet mL a'.fn.sig.ret (.ptr p) m₁ r ∧ (m₁.freeAll K.scopes).ExposeClosure [.ptr p] m₃
  · obtain ⟨m₁, r, m₃, h₁, h₂⟩ := hcl
    rw [hsig] at h₁
    obtain ⟨w, rfl, hto, hcl'⟩ := retAbi_c_of_lc (T := (srcL ps).target) (cs := (srcL ps).comps a.unit)
      (es := (srcL ps).enums a.unit) (t := a.fn.type.ret) (bs := bs) hPL h₁ h₂
    have hto' := hto.ext (d := mX.extDefs)
    rw [← hm.eq_withExt] at hto'
    have hcl'' := hcl'.ext (d := mX.extDefs)
    rw [freeAll_ext, hk] at hcl''
    obtain ⟨hm₁, -⟩ := Progress.MemOKAt.pres hinv.sinv.1
      (((storeAgg_pres hst).trans (exposeFrags_pres hef)).trans (toAbi_pres hto'))
    obtain ⟨hm₂, -⟩ := Progress.MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hm₁)
    have hsn := snapOK_snapOf ((exposeClosure_pres hcl'') hm₂.1).1
    exact .inr ⟨_, _, .retOut hn' (by rw [hsig]; exact h₁) h₂ (hsn.ext (d := m₃.extDefs))⟩
  · refine .inl ⟨(.wrong, log), Star.single (l := none)
      ⟨.retOutMemShareUB hne hp rfl hn hal hps hst (.inr ⟨mX, hef, ?_⟩), by simp⟩, .inl trivial⟩
    rintro ⟨m₂, r, m₃, hto, hcl'⟩
    have hto' := hto.ext (d := mL.extDefs)
    rw [hm] at hto'
    have hcl'' := hcl'.ext (d := mL.extDefs)
    rw [freeAll_ext, ← hk] at hcl''
    obtain ⟨h₁, h₂⟩ := retAbi_lc_of_c hPL hto' hcl''
    exact hcl ⟨_, _, _, by rw [hsig]; exact h₁, h₂⟩

/-- A returning activation related by `MSAt.ret`, with or without a
result object (`ret_progress`, `retMissing_progress`). -/
theorem retAny_progress {vo : Bool} (hR : RetsOKAt fl ps) {i v k a stk m K a' stk' m'}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt fl vo ps (.ret v k a stk m)) :
    SilentBad (C.openLTS (srcL ps) E) (.ret v k a stk m, log) ∨ (C.openLTS (srcL ps) E).Stuck (.ret v k a stk m, log) ∨
      (.ret v K a' stk' m' : Lc.State) = .trapped ∨ ∃ l t, Lc.Step us E log (.ret v K a' stk' m') l t := by
  cases hd : a.resDest with
  | none => exact (ret_progress (i := i) hR hms hd).imp_right (Or.imp_right .inr)
  | some p => exact (retMissing_progress (i := i) hms hinv hd).imp_right (.inr ∘ .inr)

/-- The environment in control, with a frame on the stack, has a step. -/
theorem wait_progress {stk' : List Lc.Frame} {m' : C.Mem} (hne : stk' ≠ []) :
    ∃ l t, Lc.Step us E log (.wait stk' m') l t := by
  match stk', hne with
  | .pending f args hist rt dst k a :: stk₀, _ => exact ⟨_, _, .envIdle⟩
  | .internal dst k a :: stk₀, _ => exact ⟨_, _, .exit_ (s := 0) trivial .nil⟩

/-- **Progress of a matching state.** -/
theorem ms_progress {vo : Bool} (hR : RetsOKAt fl ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m mL code B a' → CodeOK a'.fn code B)
    {i t s₁} (hms : MSAt EM ps us fl i t s₁) (hinv : InvAt fl vo ps s₁) (hf : ¬ (Lc.lts us E).final (t, log)) :
    SilentBad (C.openLTS (srcL ps) E) (s₁, log) ∨ (C.openLTS (srcL ps) E).Stuck (s₁, log) ∨ t = .trapped ∨
      ∃ l t', Lc.Step us E log t l t' := by
  cases hms with
  | stmt hA hX _ hs =>
    rcases hs.allOK (hA.slotsDecl hX) with h | h
    · exact .inr (.inr (.inr (lc_stmt_step h.codeOK)))
    · exact .inr (.inr (.inr (h _ _ _ _ _ rfl rfl)))
  | expr hA hX _ hc => exact .inr (.inr (.inr (lc_stmt_step (hcode hA hX hc))))
  | ret hA hk hrv hs hdc hm hrn => exact retAny_progress (i := i) hR (.ret hA hk hrv hs hdc hm hrn) hinv
  | retMem hp hA hn hal hps hst hs _ hw =>
    cases hw with
    | copied hc => exact .inr (.inr (.inr (lc_stmt_step (by rw [hc]; rintro st rest ⟨⟩; trivial))))
    | exposed hc => exact .inr (.inr (.inr (lc_stmt_step (by rw [hc]; rintro st rest ⟨⟩; trivial))))
    | ret hk hef hm =>
      exact (retMemRet_progress hinv hp hA hn hal hps hst hs hk hef hm).imp_right (.inr ∘ .inr)
  | @wait _ _ _ stk' => exact .inr (.inr (.inr (wait_progress fun h => hf (by subst h; trivial))))
  | halted => exact absurd trivial hf
  | trapped => exact .inr (.inr (.inl rfl))
  | entry _ _ _ _ _ hb hS hex =>
    obtain ⟨ρ', m'', hi⟩ := hex
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hb]; exact .inr (.inr (.inr ⟨_, _, .seq⟩))
    · exact .inr (.inr (.inr ⟨_, _, .instr hi⟩))

/-- **The target's progress** (`BSim.progress` of `bsimAt`). -/
theorem rel_progress (hR : RetsOKAt fl ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m mL code B a' → CodeOK a'.fn code B)
    {vo : Bool} {i t s}
    (h : RelAt EM ps us fl vo E i t s) (hf : ¬ (Lc.lts us E).final t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ (∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).Stuck s') ∨
      (Lc.lts us E).trap t ∨ ∃ l t', (Lc.lts us E).step t l t' := by
  obtain ⟨t, log⟩ := t
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv, _⟩⟩ := h
  · exact .inl hb
  · dsimp only at hlog; subst hlog
    rcases ms_progress hR hcode hms hinv hf with hb | hst | rfl | ⟨l, t', ht⟩
    · obtain ⟨v, hv, hu⟩ := hb
      exact .inl ⟨v, hs.trans hv, hu⟩
    · exact .inr (.inl ⟨_, hs, hst⟩)
    · exact .inr (.inr (.inl trivial))
    · exact .inr (.inr (.inr ⟨l, (t', s.2 ++ l.toList), ht, rfl⟩))

end VerifiedCC.Proof.Lower
