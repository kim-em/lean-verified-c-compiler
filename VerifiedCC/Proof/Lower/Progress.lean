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
  `retMemRet_progress`); at the earlier window (`RetWin.copied`) `Lc`'s
  statement steps (`lc_stmt_step`);
* the environment, with a call pending, computes silently (or breaks
  the call's contract); with an internal caller on top it may always
  terminate the process (`exit`, no operations).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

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
  | callMem dst f sig n al args =>
    by_cases h : ∃ l s, Lc.CallMemStep us log a K stk m dst f sig n al args l s
    · obtain ⟨l, s, h⟩ := h; exact ⟨_, _, .callMem h⟩
    · exact ⟨_, _, .callMemUB h⟩
  | endFull => exact ⟨_, _, .endFull⟩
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
        by_cases ha : ∃ ev ρ' m', AtomVolInstrStep (a.ctx us) a.temps i m ev ρ' m'
        · obtain ⟨ev, ρ', m', h⟩ := ha; exact ⟨_, _, .atomVol h⟩
        by_cases h : ∃ ρ' m', InstrStep (a.ctx us) a.temps i m ρ' m'
        · obtain ⟨ρ', m', h⟩ := h; exact ⟨_, _, .instr h⟩
        · exact ⟨_, _, .instrUB hi hv h ha⟩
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
  -- The result is not returned in memory, so `Lc` prepares the return by
  -- its value's conversion alone (`Cfg.retPrep_none`).
  have hrb : a'.fn.resBytes = none := by
    cases hms with
    | retMem hp => simp [hd] at hp
    | ret hA => exact hA.resBytes_none hd
  have eqP : ∀ M w m₁ r, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret M w m₁ r ↔ Cfg.ToAbiRet M a'.fn.sig.ret w m₁ r := by
    intro M w m₁ r; rw [hrb, Cfg.retPrep_none]
  have htm : a'.tmps = [] := by
    cases hms with
    | ret hA => exact hA.tmps
    | retMem _ _ _ _ _ _ _ _ hw => cases hw
  by_cases hin : ∃ dst k' a'' stk₀, stk' = .internal dst k' a'' :: stk₀
  · obtain ⟨dst, k', a'', stk₀, rfl⟩ := hin
    by_cases hv : v.Indet
    · exact .inr ⟨_, _, .retIndetUB hv⟩
    · exact .inr ⟨_, _, .retInternal_nil htm hv⟩
  have hn : ∀ dst k' a'' stk₀, stk' ≠ .internal dst k' a'' :: stk₀ := fun dst k' a'' stk₀ h =>
    hin ⟨dst, k', a'', stk₀, h⟩
  by_cases hr : ∃ f m₁ r, Cfg.ToAbiRet (m'.withAddrs f) a'.fn.sig.ret v m₁ r
  · by_cases hx : ∃ m₁ r m₃ m₄ sn, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄ ∧ m₄.SnapOK sn
    · obtain ⟨m₁, r, m₃, m₄, sn, h₁, h₂, h₃, h₄⟩ := hx
      exact .inr ⟨_, _, .retOut_nil htm hn ((eqP ..).2 h₁) h₂ h₃ h₄⟩
    by_cases hrf : (∃ f m₁ r m₃, Cfg.ToAbiRet (m'.withAddrs f) a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃) ∧ ¬ ∃ m₁ r m₃ m₄, Cfg.ToAbiRet m' a'.fn.sig.ret v m₁ r ∧
        (m₁.freeAll K.scopes).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄
    · obtain ⟨⟨f, m₁, r, m₃, h₁, h₂⟩, h₃⟩ := hrf
      exact .inr ⟨_, _, .retOutRefused_nil htm hn ((eqP ..).2 h₁) h₂ (by simpa only [eqP] using h₃)⟩
    · refine .inl ⟨id, id, id, id, id, fun l s' hst => ?_⟩
      cases hms with
      | retMem _ _ _ _ _ _ _ _ hw => cases hw
      | ret hA hk _ hsk _ hm =>
        have hrt := hR _ _ _ _ _ hA.prog (hA.scalar_of_none hd) hA.fn
        -- C's conversions, at any choice of addresses, are `Lc`'s.
        have toLc : ∀ {f m₁ r}, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) (m.withAddrs f)
            a.fn.type.ret.ty.nonAtomic v m₁ r → Cfg.ToAbiRet (m'.withAddrs f) a'.fn.sig.ret v (m₁.withExt m'.extCalls) r := by
          intro f m₁ r h₁
          rw [retTyR_nonAtomic hrt] at h₁
          have h₁' := (toAbiRetAt_c hrt h₁).ext m'.extCalls
          rw [hm.eq_withExt, ← C.Mem.withAddrs_withExt, C.Mem.withExt_withExt] at h₁'
          exact h₁'
        have toLc₀ : ∀ {m₁ r}, C.ToAbiRet (srcL ps) ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) m
            a.fn.type.ret.ty.nonAtomic v m₁ r → Cfg.ToAbiRet m' a'.fn.sig.ret v (m₁.withExt m'.extCalls) r := by
          intro m₁ r h₁
          rw [retTyR_nonAtomic hrt] at h₁
          have h₁' := (toAbiRetAt_c hrt h₁).ext m'.extCalls
          rwa [hm] at h₁'
        obtain ⟨s₂, l₂⟩ := s'
        obtain ⟨hs', -⟩ := hst
        dsimp only at hs'
        cases hs' with
        | retInternal | retInternalMem | retInternalMemMissing =>
          exact hsk.notInternal hn _ _ _ _ _ rfl
        | retIndetUB => exact hsk.notInternal hn _ _ _ _ _ rfl
        | retOut _ _ h₁ h₂ h₃ h₄ =>
          have h₂' := h₂.ext m'.extCalls
          rw [freeAll_ext, hk] at h₂'
          exact hx ⟨_, _, _, _, _, toLc₀ h₁, h₂', h₃.ext m'.extCalls, h₄.ext m'.extCalls⟩
        | retOutRefused _ _ h₁ h₂ h₃ =>
          have h₂' := h₂.ext m'.extCalls
          rw [freeAll_ext, hk] at h₂'
          refine hrf ⟨⟨_, _, _, _, toLc h₁, h₂'⟩, fun ⟨m₁l, rl, m₃l, m₄l, g₁, g₂, g₃⟩ => h₃ ⟨m₁l.withExt m.extCalls, rl,
            m₃l.withExt m.extCalls, m₄l.withExt m.extCalls, ?_, ?_, g₃.ext _⟩⟩
          · rw [hm.eq_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (g₁.ext _)
          · rw [hk, ← freeAll_ext]; exact g₂.ext _
        | retNoreturnUB h => exact hnr h
        | retOutShareUB hne' _ hna h₁ hcl => exact hbad ⟨hne', hna, h₁, hcl⟩
        | retOutMem _ h | retOutMemMissing _ h | retOutMemShareUB _ h | retOutMemMissingShareUB _ h
          | retOutMemGone _ h | retOutMemRefused _ h | retOutMemMissingRefused _ h => exact nomatch hd.symm.trans h
        | retOutUB _ _ _ _ hno =>
          obtain ⟨f, m₁, r, h⟩ := hr
          refine hno ⟨f, m₁.withExt m.extCalls, r, ?_⟩
          rw [hm.eq_withExt, ← C.Mem.withAddrs_withExt, retTyR_nonAtomic hrt]; exact toAbiRetAt_lc hrt (h.ext _)
  · exact .inr ⟨_, _, .retOutUB hn (by simpa only [eqP] using hr)⟩

/-- A returning activation with a result object, related by `MSAt.ret`,
whose value is then `.void` (the relation's condition; in supported
typed source it comes from falling through the closing `}`): `Lc`
returns any bits at the pointer result type (`ToAbiRet.missing`), after
the closure and the resolution of the shared bytes and with a snapshot
C's would have (`retOutMemMissing`), or refuses where only a choice of
addresses gives the closure (`retOutMemMissingRefused`); where none
does, C goes wrong silently (`retOutMemMissingShareUB`). -/
theorem retMissing_progress {am : Bool} {vo : Bool} {i v k a stk m K a' stk' m' p}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m))
    (hp : a.resDest = some p) :
    SilentBad (C.openLTS (srcL ps) E) (.ret v k a stk m, log) ∨ ∃ l t, Lc.Step us E log (.ret v K a' stk' m') l t := by
  cases hms with
  | retMem _ _ _ _ _ _ _ _ hw => cases hw
  | ret hA hk _ hs _ hm hrn =>
    obtain rfl : v = .void := hrn.resolve_left (by rw [hp]; nofun)
    -- An internal caller (one suspended in a call returned in memory):
    -- `Lc` returns into it.
    by_cases hti : ∃ dst K₀ a'' stk₀, stk' = .internal dst K₀ a'' :: stk₀
    · obtain ⟨dst, K₀, a'', stk₀, rfl⟩ := hti
      exact .inr ⟨_, _, .retInternal (by simp [C.Val.Indet])⟩
    have hn' : ∀ dst K₀ a'' stk₀, stk' ≠ .internal dst K₀ a'' :: stk₀ := fun _ _ _ _ h => hti ⟨_, _, _, _, h⟩
    have hne := hs.notInternal hn'
    have h₁ : ∀ M, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret M .void M (some (.mk 64 0)) := fun M => by
      rw [Cfg.retPrep_void, hA.sigRet_mem hp]; exact .missing (t := .ptr) rfl
    by_cases hfull : ∃ m₃ m₄, (m.freeAll k.scopes).ExposeClosure [] m₃ ∧ m₃.RevealShared m₄
    · obtain ⟨m₃, m₄, hcl, hrs⟩ := hfull
      obtain ⟨hm₂, -⟩ := Progress.MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hinv.sinv.1)
      have hsn := snapOK_snapOf ((revealShared_pres hrs) ((exposeClosure_pres hcl) hm₂.1).1).1
      have hcl' := exposeClosure_void.2 (hcl.ext (d := m'.extCalls))
      rw [freeAll_ext, hm, hk] at hcl'
      exact .inr ⟨_, _, .retOut_nil hA.tmps hn' (h₁ m') hcl' (hrs.ext (d := m'.extCalls)) (hsn.ext (d := m'.extCalls))⟩
    by_cases hsh : ∃ f m₃, ((m.withAddrs f).freeAll k.scopes).ExposeClosure [] m₃
    · obtain ⟨f, m₃, hcl⟩ := hsh
      have hcl' := exposeClosure_void.2 (hcl.ext (d := m'.extCalls))
      rw [freeAll_ext, C.Mem.withAddrs_withExt, hm, hk] at hcl'
      refine .inr ⟨_, _, .retOutRefused_nil hA.tmps hn' (h₁ _) hcl' ?_⟩
      rintro ⟨m₁, r, m₃l, m₄l, g₁, g₂, g₃⟩
      rw [Cfg.retPrep_void, hA.sigRet_mem hp] at g₁
      obtain rfl : m₁ = m' := by
        cases g₁ with
        | val h => cases h
        | missing _ => rfl
      have g₂' := (exposeClosure_void.1 g₂).ext (d := m.extCalls)
      rw [freeAll_ext, ← hm.eq_withExt, ← hk] at g₂'
      exact hfull ⟨_, _, g₂', g₃.ext _⟩
    · exact .inl ⟨(.wrong, log), Star.single (l := none) ⟨.retOutMemMissingShareUB hne hp hsh, by simp⟩, .inl trivial⟩

/-- **The return of a result in memory, after the copy** (`RetWin.ret`):
`Lc` steps, or C goes wrong silently. Where `Lc`'s preparation of the
return (the exposure of the stored bytes, `Cfg.RetExpose`, then the
conversion of the address), closure and resolution of the shared bytes
hold, C's exposure (`retMem_expose`), conversion (`retAbi_c_of_lc`) and
closure do, after which C has a snapshot (`MInv`), so `Lc` has one
(`Lc.Step.retOut`); otherwise, where the preparation and the closure
hold at some choice of addresses (the resolution of the shared bytes
belongs to the success at the memory itself, which the refusal
denies), `Lc` refuses (`Lc.Step.retOutRefused`); where they hold at
none, C's do not either (`retMem_expose_at`, `retAbi_lc_of_c`), and C is
undefined (`retOutMemShareUB`). -/
theorem retMemRet_progress {am : Bool} {vo : Bool} {bs k a stk m K a' stk' mL p n al bs' b off mS P}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p) (hA : ActRAt fl ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (hs : StkRAt EM ps us fl stk stk') (hk : K.scopes = k.scopes)
    (hm : MemEq mS mL) :
    SilentBad (C.openLTS (srcL ps) E) (.ret (.agg bs) k a stk m, log) ∨
      ∃ l t, Lc.Step us E log (.ret (.ptr p) K a' stk' mL) l t := by
  by_cases hti : ∃ dst K₀ a'' stk₀, stk' = .internal dst K₀ a'' :: stk₀
  · obtain ⟨dst, K₀, a'', stk₀, rfl⟩ := hti
    exact .inr ⟨_, _, .retInternal (by simp [C.Val.Indet])⟩
  have hn' : ∀ dst K₀ a'' stk₀, stk' ≠ .internal dst K₀ a'' :: stk₀ := fun _ _ _ _ h => hti ⟨_, _, _, _, h⟩
  have hne := hs.notInternal hn'
  have hsig := hA.sigRet_mem hp
  have hrb := hA.resBytes_mem rfl hp hn
  have hn0 : 0 < n := by have := hinv.resSize hp hn; omega
  obtain ⟨hP, -⟩ := storeAgg_facts hst hn0
  obtain ⟨hex, -⟩ := retMem_expose hst hn0 hm
  have hexf : ∀ f {M}, (mS.withAddrs f).ExposeFrags bs' M → Cfg.RetExpose (some n) (mL.withAddrs f) (.ptr p) (M.withExt mL.extCalls) :=
    fun f => (retMem_expose_at f hst hn0 hm).2
  by_cases hfull : ∃ m₁ r m₃ m₄, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret mL (.ptr p) m₁ r ∧
      (m₁.freeAll K.scopes).ExposeClosure [.ptr p] m₃ ∧ m₃.RevealShared m₄
  · obtain ⟨m₁, r, m₃, m₄, hpre, h₂, h₃⟩ := hfull
    obtain ⟨m₀, he, h₁⟩ := hpre
    rw [hrb] at he
    rw [hsig] at h₁
    have hef := hex he
    have hm' := memEq_withExt m₀ mS.extCalls
    have hPL : Pinned m₀ p b off := by rw [← hm']; exact (hP.keep (pk_exposeFrags hef)).keep (pk_withExt _ _)
    obtain ⟨w, rfl, hto, hcl'⟩ := retAbi_c_of_lc (T := (srcL ps).target) (cs := (srcL ps).comps a.unit)
      (es := (srcL ps).enums a.unit) (t := a.fn.type.ret) (bs := bs) hPL h₁ h₂
    have hto' := hto.ext (d := (m₀.withExt mS.extCalls).extCalls)
    rw [← hm'.eq_withExt] at hto'
    have hcl'' := hcl'.ext (d := (m₀.withExt mS.extCalls).extCalls)
    rw [freeAll_ext, hk] at hcl''
    obtain ⟨hm₁, -⟩ := Progress.MemOKAt.pres hinv.sinv.1
      (((storeAgg_pres hst).trans (exposeFrags_pres hef)).trans (toAbi_pres hto'))
    obtain ⟨hm₂, -⟩ := Progress.MemOKAt.freeAll (bs := k.scopes) (cur := []) (by simpa using hm₁)
    have hsn := snapOK_snapOf ((revealShared_pres (h₃.ext (d := (m₀.withExt mS.extCalls).extCalls)))
      ((exposeClosure_pres hcl'') hm₂.1).1).1
    exact .inr ⟨_, _, .retOut_nil hA.tmps hn' ⟨m₀, by rw [hrb]; exact he, by rw [hsig]; exact h₁⟩ h₂ h₃
      (hsn.ext (d := m₄.extCalls))⟩
  by_cases hsh : ∃ f m₁ r m₃, Cfg.RetPrep a'.fn.resBytes a'.fn.sig.ret (mL.withAddrs f) (.ptr p) m₁ r ∧
      (m₁.freeAll K.scopes).ExposeClosure [.ptr p] m₃
  · obtain ⟨f, m₁, r, m₃, h₁, h₂⟩ := hsh
    exact .inr ⟨_, _, .retOutRefused_nil hA.tmps hn' h₁ h₂ hfull⟩
  · refine .inl ⟨(.wrong, log), Star.single (l := none)
      ⟨C.Step.retOutMemShareUB hne hp rfl hn hal hps hst ?_, by simp⟩, .inl trivial⟩
    rintro ⟨f, m₁', m₂, r, m₃, hef, hto, hcl⟩
    have hP' : Pinned m₁' p b off := (hP.keep (pk_withAddrs _ f)).keep (pk_exposeFrags hef)
    obtain ⟨hT, hC⟩ := retAbi_lc_of_c (bs := bs) (sc := k.scopes) hP' hto hcl
    have hC' := hC.ext (d := mL.extCalls)
    rw [freeAll_ext, ← hk] at hC'
    rw [hsig, hrb] at hsh
    exact hsh ⟨f, _, _, _, ⟨_, hexf f hef, hT.ext (d := mL.extCalls)⟩, hC'⟩

/-- A returning activation related by `MSAt.ret`, with or without a
result object (`ret_progress`, `retMissing_progress`). -/
theorem retAny_progress {am : Bool} {vo : Bool} (hR : RetsOKAt fl ps) {i v k a stk m K a' stk' m'}
    (hms : MSAt EM ps us fl i (.ret v K a' stk' m') (.ret v k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m)) :
    SilentBad (C.openLTS (srcL ps) E) (.ret v k a stk m, log) ∨ (C.openLTS (srcL ps) E).Stuck (.ret v k a stk m, log) ∨
      ∃ l t, Lc.Step us E log (.ret v K a' stk' m') l t := by
  cases hd : a.resDest with
  | none => exact ret_progress (i := i) hR hms hd
  | some p => exact (retMissing_progress (i := i) hms hinv hd).imp_right .inr

theorem mCallee_plain {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {k n code c n'}
    (h : MCalleeAt X G ρ m fl k n code c n') : Plain code := by
  cases h with
  | src h => exact calleeR_plain h
  | val => exact Plain.nil
  | indirect h => exact mr_plain h

theorem mArgs_plain {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} :
    ∀ {ks n code vs n'}, MArgsAt X G ρ m fl ks n code vs n' → Plain code
  | _, _, _, _, _, .nil => Plain.nil
  | _, _, _, _, _, .cons h hs _ => (mr_plain h).append (mArgs_plain hs)

/-- The code of a call returned in memory is the operands' (`Plain`),
then its `callMem`. -/
theorem MemMRAt.allOK {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {e n code n'} {fn : Lc.Func}
    {B : Lc.Cont} (h : MemMRAt X G ρ m fl e n code n') : AllOK fn code B := by
  cases h with
  | src hm =>
    cases hm with
    | mk _ _ hcal hargs => exact ((calleeR_plain hcal).append (lowArgs_plain hargs)).allOK.append (AllOK.cons trivial AllOK.nil)
  | op hcal hargs => exact ((mCallee_plain hcal).append (mArgs_plain hargs)).allOK.append (AllOK.cons trivial AllOK.nil)
  | done => exact AllOK.nil

/-- **A state of a call returned in memory at statement position has a
step** of the target (`MSAt.memExpr`): its code, then the code after the
call (the assignment's `copy`, if any), then `endFull`. -/
theorem memExpr_progress {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {e n code n' S K a' stk' m' L B}
    {W n₀ post} (hm : MemMRAt X G ρ m fl e n code n') (hW : MemCtxAt X G ρ W n₀ n' post)
    (hcode : cfg S K = (code ++ post ++ .endFull :: L, B)) :
    ∃ l t, Lc.Step us E log (.stmt S K a' stk' m') l t := by
  refine lc_stmt_step ?_
  rw [hcode]
  intro st rest h
  cases code with
  | nil => cases hW <;> cases h <;> trivial
  | cons s code =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (hm.allOK (fn := a'.fn) (B := B)) _ (List.mem_cons_self ..)

/-- **A state of the destination of `x = f(args);` has a step** of the
target (`MSAt.memLv`): the destination's code, then the call's. -/
theorem memLv_progress {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {kl n cl aa n₁ r code p S K a' stk' m' rest B}
    (hml : MLAt X G ρ m fl kl n cl aa n₁) (hm : MemMRAt X G ρ m fl (.src r) n₁ code (p + 1))
    (hcode : cfg S K = (cl ++ code ++ rest, B)) :
    ∃ l t, Lc.Step us E log (.stmt S K a' stk' m') l t := by
  refine lc_stmt_step ?_
  rw [hcode]
  intro st rest' h
  cases cl with
  | cons s cl =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ((ml_plain hml).allOK (fn := a'.fn) (B := B)) _ (List.mem_cons_self ..)
  | nil =>
    have hne : code ≠ [] := by
      cases hm with
      | src hmc => cases hmc; simp
    cases code with
    | nil => exact absurd rfl hne
    | cons s code =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact (hm.allOK (fn := a'.fn) (B := B)) _ (List.mem_cons_self ..)

/-- The environment in control, with a frame on the stack, has a step. -/
theorem wait_progress {stk' : List Lc.Frame} {m' : C.Mem} (hne : stk' ≠ []) :
    ∃ l t, Lc.Step us E log (.wait stk' m') l t := by
  match stk', hne with
  | .pending f args hist rt dst k a :: stk₀, _ => exact ⟨_, _, .envIdle⟩
  | .internal dst k a :: stk₀, _ => exact ⟨_, _, .exit_ (s := 0) trivial .nil⟩

/-- **Progress of a matching state.** -/
theorem ms_progress {am : Bool} {vo : Bool} (hR : RetsOKAt fl ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m mL code B a' → CodeOK a'.fn code B)
    {i t s₁} (hms : MSAt EM ps us fl i t s₁) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s₁) (hf : ¬ (Lc.lts us E).final (t, log)) :
    SilentBad (C.openLTS (srcL ps) E) (s₁, log) ∨ (C.openLTS (srcL ps) E).Stuck (s₁, log) ∨
      (t = .trapped ∨ t = .refused) ∨ ∃ l t', Lc.Step us E log t l t' := by
  cases hms with
  | stmt hA hX _ hs =>
    rcases hs.allOK (hA.slotsDecl hX) with h | h
    · exact .inr (.inr (.inr (lc_stmt_step h.codeOK)))
    · exact .inr (.inr (.inr (h _ _ _ _ _ rfl rfl)))
  | expr hA hX _ hc => exact .inr (.inr (.inr (lc_stmt_step (hcode hA hX hc))))
  | memExpr _ _ _ _ hm hW _ _ _ hcode => exact .inr (.inr (.inr (memExpr_progress hm hW hcode)))
  | memLv _ _ _ hml _ _ hm _ _ _ _ hcode => exact .inr (.inr (.inr (memLv_progress hml hm hcode)))
  | ret hA hk hrv hs hdc hm hrn =>
    exact (retAny_progress (i := i) hR (.ret hA hk hrv hs hdc hm hrn) hinv).imp_right (Or.imp_right .inr)
  | retMem hp hA hn hal hps hst hs _ hw =>
    cases hw with
    | copied hc => exact .inr (.inr (.inr (lc_stmt_step (by rw [hc]; rintro st rest ⟨⟩; trivial))))
    | ret hk hm _ =>
      exact (retMemRet_progress hinv hp hA hn hal hps hst hs hk hm).elim .inl (fun h => .inr (.inr (.inr h)))
  | @wait _ _ _ stk' => exact .inr (.inr (.inr (wait_progress fun h => hf (by subst h; trivial))))
  | halted => exact absurd trivial hf
  | trapped => exact .inr (.inr (.inl (.inl rfl)))
  | refused => exact .inr (.inr (.inl (.inr rfl)))

/-- **The target's progress** (`BSim.progress` of `bsimAt`). -/
theorem rel_progress {am : Bool} (hR : RetsOKAt fl ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → EM.cur X e c k a m mL code B a' → CodeOK a'.fn code B)
    {vo : Bool} {i t s}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i t s) (hf : ¬ (Lc.lts us E).final t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ (∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).Stuck s') ∨
      (Lc.lts us E).fault t ∨ (Lc.lts us E).trap t ∨ ∃ l t', (Lc.lts us E).step t l t' := by
  obtain ⟨t, log⟩ := t
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv, _⟩⟩ := h
  · exact .inl hb
  · dsimp only at hlog; subst hlog
    rcases ms_progress hR hcode hms hinv hf with hb | hst | (rfl | rfl) | ⟨l, t', ht⟩
    · obtain ⟨v, hv, hu⟩ := hb
      exact .inl ⟨v, hs.trans hv, hu⟩
    · exact .inr (.inl ⟨_, hs, hst⟩)
    · exact .inr (.inr (.inr (.inl trivial)))
    · exact .inr (.inr (.inl trivial))
    · exact .inr (.inr (.inr (.inr ⟨l, (t', s.2 ++ l.toList), ht, rfl⟩)))

end VerifiedCC.Proof.Lower
