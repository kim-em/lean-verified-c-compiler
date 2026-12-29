/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Sim

/-!
# Linearisation is correct

**`Linearise.correct`** (docs/design/COMPILER-ARCH.md, *Linearisation*):
the linearised units refine the `Lc` units they come from, from every
startup memory, in every environment, provided each unit is well formed
(`Lc.Ok`) and dynamically scoped (`Lc.DynScoped`):

```
Refines (Cfg.lts (us.map linearise) E) (.wait [] m₀, []) (Lc.lts us E) (.wait [] m₀, [])
```

The proof is a backward simulation (`Sem.BSim`, `Proof/Linearise/Sim.lean`
for the relation and the steps of running code), with no fuel: the
`Lc` steps the code does not take are matched by induction on the size
of the statement and its continuation, and the index of the relation
bounds the `Cfg` steps that `Lc` does not match. `SV` (distinct slots
have distinct instances, `Proof/Linearise/SV.lean`) is part of the
relation: a `goto` tells the scopes it keeps from those it leaves by
their instances. So is `LA` (the live lists hold distinct live blocks,
`Proof/Linearise/LA.lean`): an `Lc` `dynExit` frees only live blocks.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

/-- A step of the environment is matched. -/
theorem step_wait (hok : ∀ U ∈ us, OkD U) {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m : Mem}
    (hs : StackR stk stk') {lg l c} (h : Cfg.Step instrSem (us.map linearise) E lg (.wait stk m) l c) :
    Goal us E 0 (.wait stk' m) lg l c := by
  cases h with
  | extRet h2 h3 h4 =>
    cases hs with
    | cons hf hs' =>
      cases hf with
      | pending hck hds hk hLR hax hsuf htm => exact Goal.step (rel_resume hck hds hk hLR hax hsuf hs' htm) (.extRet h2 h3 h4)
  | @callIn _ _ f args ops lo top u fn m₁ m₂ vs σ m₃ bs eb h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨lf, rfl, h2'⟩ := callInTarget_iff.1 h2
    obtain ⟨b, blk, f', h2a, h2b, h2c, h2d, h2e, hfi, hva⟩ := h2'
    have hlf := check_of_funcIn (fun U hU => (hok U hU).1) hfi
    have hdl := dynScoped_of_funcIn hok hfi
    obtain ⟨-, -, hentry, hbuilt⟩ := lineariseFunc_spec hlf
    rw [hentry] at h6; cases h6
    have hbp := bindParams_iff.1 h5
    have htop := KI.top (B := lf.body) (F := lineariseFunc lf) (σ := σ) (xs := [])
      (bindParams_slots hbp (params_nodup hlf))
    rw [List.append_nil] at htop
    have hr := Rel.run (us := us) (t := (go lf.body [] ([], .ret none []) ⟨firstLabel lf.body, []⟩).1) (s := lf.body)
      (k := .scope bs .stop) (a := { Lc.Act.start u lf vs with slots := σ }) (L := bs) (m := m₃) (env := []) hlf hdl
      ⟨_, _, [], htop, stmtOK_body hlf, hbuilt, rfl, hdl.1⟩ (by simpa [Lc.Cont.scopes] using (LR.nil : LR _ σ [] bs bs))
      (fun y b hy _ => bindParams_none hbp hy)
      (Suffix.blk hentry) (recordEv_rel (ev := .callIn f args ops lo top) hs) rfl
    have hc : cact { Lc.Act.start u lf vs with slots := σ } bs = Cfg.Act.start u (lineariseFunc lf) σ bs vs := by
      simp [cact, Cfg.Act.start, Lc.Act.start]
    rw [hc] at hr
    exact Goal.step hr (.callIn ((contractOK_iff hs).1 h1) ⟨b, blk, f', h2a, h2b, h2c, h2d, h2e, hfi, hva⟩ h3 h4
      hbp h7)
  | callInUB h1 h2 h3 h4 h5 h6 =>
    obtain ⟨lf, rfl, h2'⟩ := callInTarget_iff.1 h2
    exact Goal.step .wrong (.callInUB ((contractOK_iff hs).1 h1) h2' h3 h4
      (fun ⟨σ, m₃, bs, h⟩ => h5 ⟨σ, m₃, bs, bindParams_iff.2 h⟩) h6)
  | exit h hm => exact Goal.step .halted (.exit_ ((contractOK_iff hs).1 h) hm)
  | abort h hm => exact Goal.step .halted (.abort ((contractOK_iff hs).1 h) hm)
  | envIdle =>
    cases hs with
    | cons hf hs' =>
      cases hf with
      | pending hck hds hk hLR hax hsuf htm =>
        exact Goal.step (.wait (.cons (.pending hck hds hk hLR hax hsuf htm) hs')) .envIdle
  | envStep h2 =>
    cases hs with
    | cons hf hs' =>
      cases hf with
      | pending hck hds hk hLR hax hsuf htm =>
        exact Goal.step (.wait (.cons (.pending hck hds hk hLR hax hsuf htm) hs')) (.envStep h2)
  | envBad h => exact Goal.step .envWrong (.envBad (envViolation hs h))

/-- Every `Lc` step of the environment is one of the linearised units. -/
theorem wait_back (hok : ∀ U ∈ us, Lc.Ok U) {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m : Mem}
    (hs : StackR stk stk') {lg l s} (h : Lc.Step us E lg (.wait stk' m) l s) :
    ∃ c, Cfg.Step instrSem (us.map linearise) E lg (.wait stk m) l c := by
  cases h with
  | extRet h2 h3 h4 =>
    cases hs with
    | cons hf hs' => cases hf with
      | pending => exact ⟨_, .extRet h2 h3 h4⟩
  | callIn h1 h2 h3 h4 h5 h6 =>
    have h2' := h2
    obtain ⟨b, blk, f', -, -, -, -, -, hfi, -⟩ := h2'
    obtain ⟨-, -, hentry, -⟩ := lineariseFunc_spec (check_of_funcIn hok hfi)
    exact ⟨_, .callIn ((contractOK_iff hs).2 h1) (callInTarget_iff.2 ⟨_, rfl, h2⟩) h3 h4 (bindParams_iff.2 h5) hentry h6⟩
  | callInUB h1 h2 h3 h4 h5 h6 =>
    exact ⟨_, .callInUB ((contractOK_iff hs).2 h1) (callInTarget_iff.2 ⟨_, rfl, h2⟩) h3 h4
      (fun ⟨σ, m₃, bs, h⟩ => h5 ⟨σ, m₃, bs, bindParams_iff.1 h⟩) h6⟩
  | exit_ h hm => exact ⟨_, .exit ((contractOK_iff hs).2 h) hm⟩
  | abort h hm => exact ⟨_, .abort ((contractOK_iff hs).2 h) hm⟩
  | envIdle =>
    cases hs with
    | cons hf hs' => cases hf with
      | pending => exact ⟨_, .envIdle⟩
  | envStep h2 =>
    cases hs with
    | cons hf hs' => cases hf with
      | pending => exact ⟨_, .envStep h2⟩
  | envBad h => exact ⟨_, .envBad (envViolation' hs h)⟩

theorem evalList_length {c : Cfg.Ctx} {ρ : Cfg.Temps} : ∀ {es : List AExpr} {vs : List Val},
    Cfg.evalList instrSem c ρ es = some vs → vs.length = es.length
  | [], vs, h => by simp [Cfg.evalList] at h; subst h; rfl
  | e :: es, vs, h => by
    simp only [Cfg.evalList, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, -, vs', hvs, rfl⟩ := h
    simp [evalList_length (es := es) hvs]

/-- An edge of well-formed code can be taken, or its arguments do not
evaluate. -/
theorem take_or {F : Cfg.Func} (hF : Cfg.FuncOk F) {l : Label} {blk : Cfg.Block} (hb : F.block l = some blk)
    {e : Cfg.Edge} (he : e ∈ blk.term.edges) (a : Cfg.Act) (ha : a.fn = F) :
    Cfg.evalList instrSem (a.ctx (us.map linearise)) a.temps e.args = none ∨
      ∃ blk' a', Cfg.Take instrSem (us.map linearise) a e blk' a' := by
  cases hev : Cfg.evalList instrSem (a.ctx (us.map linearise)) a.temps e.args with
  | none => exact .inl rfl
  | some vs =>
    obtain ⟨blk', hb', hp⟩ := hF.edges l blk (lookup_mem hb) e he
    refine .inr ⟨blk', _, by rw [ha]; exact hb', vs, hev, ?_, rfl⟩
    rw [evalList_length hev, ← List.length_map (f := (·.1)), hp, List.length_map]

/-- Code that does not return steps. -/
theorem code_progress {a : Lc.Act} (hck : a.fn.check = true) (live : List BlockId) {stk m} {t : Tail}
    (lg : List Event) (hsuf : Suffix (lineariseFunc a.fn) t) (hnr : ∀ r f, t ≠ ([], .ret r f)) :
    ∃ l c, Cfg.Step instrSem (us.map linearise) E lg (.run t.1 t.2 (cact a live) stk m) l c := by
  obtain ⟨hl, hF, -, -⟩ := lineariseFunc_spec hck
  obtain ⟨body, term⟩ := t
  obtain ⟨lb, blk, pre, hb, hbody, hterm⟩ := hsuf
  dsimp only at hbody hterm ⊢
  classical
  cases body with
  | cons inst rest =>
    cases inst with
    | op i =>
      by_cases hv : Cfg.isVol i = true
      · by_cases h : ∃ ev ρ' m', Cfg.VolEv i ev ∧
            instrSem.vexec ((cact a live).ctx (us.map linearise)) (cact a live).temps m i ev ρ' m'
        · obtain ⟨ev, ρ', m', he, h⟩ := h; exact ⟨some ev, _, .vol hv he h⟩
        · exact ⟨none, _, .volUB hv h⟩
      by_cases ha : ∃ ev ρ' m', Cfg.AtomVolEv i ev ∧
          instrSem.avexec ((cact a live).ctx (us.map linearise)) (cact a live).temps m i ev ρ' m'
      · obtain ⟨ev, ρ', m', he, h⟩ := ha; exact ⟨some ev, _, .atomVol h.isAtomic he h⟩
      by_cases hc : Cfg.isCall i = false
      · by_cases h : ∃ ρ' m', instrSem.exec ((cact a live).ctx (us.map linearise)) (cact a live).temps m i ρ' m'
        · obtain ⟨ρ', m', h⟩ := h; exact ⟨none, _, .op hc (by simpa using hv) h⟩
        · exact ⟨none, _, .opUB hc (by simpa using hv) h ha⟩
      · cases i with
        | call dst f sig args =>
          by_cases h : ∃ l c, Cfg.CallStep instrSem (us.map linearise) lg (cact a live) dst f sig args rest term stk m l c
          · obtain ⟨l, c, h⟩ := h; exact ⟨l, c, .call h⟩
          · exact ⟨none, _, .callUB h⟩
        | _ => simp [Cfg.isCall] at hc
    | callMem dst f sig n al args =>
      by_cases h : ∃ l c, Cfg.CallMemStep instrSem (us.map linearise) lg (cact a live) dst f sig n al args rest term stk m l c
      · obtain ⟨l, c, h⟩ := h; exact ⟨l, c, .callMem h⟩
      · exact ⟨none, _, .callMemUB h⟩
    | endFull => exact ⟨none, _, .endFull⟩
    | alloc ss =>
      by_cases h : ∃ σ m' bs, Cfg.AllocSlots (cact a live).fn (cact a live).unit (cact a live).slots m ss σ m' bs
      · obtain ⟨σ, m', bs, h⟩ := h; exact ⟨none, _, .alloc h⟩
      · refine ⟨none, _, .allocUB (fun x hx => ?_) h⟩
        have hx' := hF.alloc_static (lookup_mem hb) (ss := ss) (by rw [hbody]; simp) hx
        simp only [Cfg.Func.slotIds, List.mem_map] at hx'
        obtain ⟨d, hd, rfl⟩ := hx'
        simp only [cact, Cfg.Func.slotDecl, Option.isSome_iff_exists]
        exact List.find?_isSome.2 ⟨d, hd, by simp⟩ |> Option.isSome_iff_exists.1
    | free ss => exact ⟨none, _, .free⟩
    | dynAlloc s n dims =>
      have hs := hF.dynAllocs lb blk (lookup_mem hb) (.dynAlloc s n dims) (by rw [hbody]; simp) s
        (by simp [Cfg.Inst.dynSlots])
      obtain ⟨d, hd⟩ : ∃ d, (cact a live).fn.dynDecl s = some d := by
        simp only [Cfg.Func.dynIds, List.mem_map] at hs
        obtain ⟨d, hd, rfl⟩ := hs
        exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨d, hd, by simp⟩)
      by_cases h : ∃ sz ds t, instrSem.eval ((cact a live).ctx (us.map linearise)) (cact a live).temps n = some (.int sz) ∧
          evalDims (instrSem.eval ((cact a live).ctx (us.map linearise)) (cact a live).temps) dims = some ds ∧
          dynSnap (cact a live).fn.tables d.type ds sz = some t ∧
          ∃ pl, Mem.Consistent (allocDyn m sz (.object true) ((cact a live).fn.tables.declTy (cact a live).unit t)).1 pl
      · obtain ⟨sz, ds, t, h1, h2, h3, h4⟩ := h; exact ⟨none, _, .dynAlloc h1 hd h2 h3 h4⟩
      · exact ⟨none, _, .dynAllocUB hd h⟩
    | alloca x n =>
      by_cases h : ∃ sz, instrSem.eval ((cact a live).ctx (us.map linearise)) (cact a live).temps n = some (.int sz) ∧
          ∃ pl, Mem.Consistent (allocDyn m sz (.object true)).1 pl
      · obtain ⟨sz, h1, h2⟩ := h; exact ⟨none, _, .alloca h1 h2⟩
      · exact ⟨none, _, .allocaUB h⟩
  | nil =>
    cases term with
    | jump e =>
      rcases take_or (us := us) hF hb (e := e) (by rw [hterm]; simp [Cfg.Term.edges]) (cact a live) rfl with h | ⟨blk', a', h⟩
      · exact ⟨none, _, .edgeUB h⟩
      · exact ⟨none, _, .jump h⟩
    | branch c tt ff =>
      cases hv : instrSem.eval ((cact a live).ctx (us.map linearise)) (cact a live).temps c with
      | none => exact ⟨none, _, .branchUB fun v h => by rw [hv] at h; cases h⟩
      | some v =>
        cases htr : C.truth m v with
        | none => exact ⟨none, _, .branchUB fun v' h => by rw [hv] at h; cases h; exact htr⟩
        | some b =>
          rcases take_or (us := us) hF hb (e := if b then tt else ff) (by rw [hterm]; cases b <;> simp [Cfg.Term.edges])
            (cact a live) rfl with h | ⟨blk', a', h⟩
          · exact ⟨none, _, .branchEdgeUB hv htr h⟩
          · exact ⟨none, _, .branch hv htr h⟩
    | ret r f => exact absurd rfl (hnr r f)
    | trap => exact ⟨none, _, .trap⟩

/-- **Progress of running code**: the `Cfg` code steps, unless it returns
to the environment and no sharing closure exists, in which case `Lc`
is stuck too. -/
theorem run_progress {s k a stk stk' m env T Δ L} {t : Tail} (lg : List Event) (hck : a.fn.check = true)
    (hsi : SI a.fn.body (lineariseFunc a.fn) a.slots T Δ env s k t)
    (hLR : LR (lineariseFunc a.fn) a.slots Δ L k.scopes) (hLA : L.Nodup ∧ ∀ b ∈ L, b < m.next ∧ ULive m b)
    (hsuf : Suffix (lineariseFunc a.fn) t) (hstk : StackR stk stk') (htm : a.tmps = []) :
    (∃ s', Star (Lc.lts us E) (.stmt s k a stk' m, lg) [] s' ∧ (Lc.lts us E).Stuck s') ∨
      ∃ l c, Cfg.Step instrSem (us.map linearise) E lg (.run t.1 t.2 (cact a L) stk m) l c := by
  classical
  by_cases hret : ∃ r f, t = ([], .ret r f)
  · obtain ⟨r, f, rfl⟩ := hret
    -- The `Lc` side reaches the return.
    have hX := (ret_ok (us := us) (E := E) (stk' := stk') (lg := lg) hck hsi hLR hLA).1
    cases hrv : Cfg.retVal instrSem (us.map linearise) (cact a L) r with
    | none => exact .inr ⟨none, _, .retUB hrv⟩
    | some v =>
      by_cases hint : ∃ dst body term a' stk₀, stk = .internal dst body term a' :: stk₀
      · obtain ⟨dst, body, term, a', stk₀, rfl⟩ := hint
        by_cases hi : v.Indet
        · exact .inr ⟨none, _, .retIndetUB hrv hi⟩
        · exact .inr ⟨none, _, .retInternal hrv hi⟩
      · have hn : ∀ dst body term a' stk₀, stk ≠ .internal dst body term a' :: stk₀ :=
          fun dst body term a' stk₀ h => hint ⟨dst, body, term, a', stk₀, h⟩
        by_cases hex : ∃ m₁ x m₃ m₄ sn, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ x ∧
            (m₁.freeAll ((cact a L).retAll f)).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄ ∧ m₄.SnapOK sn
        · obtain ⟨m₁, x, m₃, m₄, sn, hT, hE, hrs, hsn⟩ := hex
          exact .inr ⟨_, _, .retOut hn hrv hT hE hrs hsn⟩
        by_cases hrf : (∃ f' m₁ x m₃, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f') v m₁ x ∧
            (m₁.freeAll ((cact a L).retAll f)).ExposeClosure [v] m₃) ∧
            ¬ ∃ m₁ x m₃ m₄, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ x ∧
              (m₁.freeAll ((cact a L).retAll f)).ExposeClosure [v] m₃ ∧ m₃.RevealShared m₄
        · obtain ⟨⟨f', m₁, x, m₃, hT, hE⟩, hno⟩ := hrf
          exact .inr ⟨_, _, .retOutRefused hn hrv hT hE hno⟩
        · by_cases hT : ∃ f' m₁ x, Cfg.RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f') v m₁ x
          · obtain ⟨f', m₁, x, hT⟩ := hT
            obtain ⟨kk, mm, h1, -, hA, hB⟩ := hX v hrv
            refine .inl ⟨_, h1, by simp [Lc.lts], by simp [Lc.lts], by simp [Lc.lts], by simp [Lc.lts], by simp [Lc.lts], ?_⟩
            rintro l' ⟨s', lg'⟩ ⟨h, -⟩
            cases h with
            | retInternal => exact notInternal hstk hn _ _ _ _ rfl
            | retIndetUB => exact notInternal hstk hn _ _ _ _ rfl
            | retOut _ hT' hE' hrs' hsn' =>
              rw [htm, List.append_nil] at hE'
              obtain ⟨m₁', hT'', he⟩ := hB (fun _ => none) _ _ (by rwa [C.Mem.withAddrs_none])
              rw [C.Mem.withAddrs_none] at hT''
              exact hex ⟨m₁', _, _, _, _, hT'', by rw [Cfg.Act.retAll_of_tmps (a := cact a L) rfl, ← he]; exact hE', hrs', hsn'⟩
            | retOutRefused _ hT' hE' hno' =>
              rw [htm, List.append_nil] at hE' hno'
              obtain ⟨m₁', hT'', he⟩ := hB _ _ _ hT'
              refine hrf ⟨⟨_, m₁', _, _, hT'', by rw [Cfg.Act.retAll_of_tmps (a := cact a L) rfl, ← he]; exact hE'⟩, ?_⟩
              rintro ⟨m₁, x, m₃, m₄, h₁, h₂, h₃⟩
              obtain ⟨m₁'', h₁', he'⟩ := hA (fun _ => none) _ _ (by rwa [C.Mem.withAddrs_none])
              rw [C.Mem.withAddrs_none] at h₁'
              exact hno' ⟨m₁'', x, m₃, m₄, h₁', by rw [he']; rw [Cfg.Act.retAll_of_tmps (a := cact a L) rfl] at h₂; exact h₂, h₃⟩
            | retOutUB _ hno =>
              obtain ⟨m₁', hT', -⟩ := hA _ _ _ hT
              exact hno ⟨_, _, _, hT'⟩
          · exact .inr ⟨none, _, .retOutUB hn hrv hT⟩
  · exact .inr (code_progress hck L lg hsuf fun r f h => hret ⟨r, f, h⟩)

/-- The simulation relation on states with their traces: related states,
the same trace, `SV` and `LA`. -/
def PRel (i : Nat) (t : Cfg.State × List Event) (s : Lc.State × List Event) : Prop :=
  Rel us i t.1 s.1 ∧ s.2 = t.2 ∧ SV t.1 ∧ LA t.1

theorem Goal.weak {i : Nat} {s : Lc.State} {lg l c} (g : Goal us E i s lg l c) (hsv : SV c) (hla : LA c) :
    SilentBad (Lc.lts us E) (s, lg) ∨ ∃ i' s', PRel (us := us) i' (c, lg ++ l.toList) s' ∧
      (Plus (Lc.lts us E) (s, lg) l.toList s' ∨ (Star (Lc.lts us E) (s, lg) l.toList s' ∧ i' < i)) :=
  g.imp (·.1) fun ⟨i', s', hr, h⟩ => ⟨i', (s', lg ++ l.toList), ⟨hr, rfl, hsv, hla⟩, h⟩

/-- Every step from a related state reaches a related state (if the
`Lc` side goes wrong first, the step goes wrong or the environment
breaks its contract, which are related to themselves). -/
theorem Goal.rel {i : Nat} {s : Lc.State} {lg l c} (g : Goal us E i s lg l c) : ∃ i' s', Rel us i' c s' := by
  rcases g with ⟨-, rfl | rfl⟩ | ⟨i', s', hr, -⟩
  · exact ⟨0, _, .wrong⟩
  · exact ⟨0, _, .envWrong⟩
  · exact ⟨i', s', hr⟩

theorem step_goal (hok : ∀ U ∈ us, OkD U) {i t s lg l t'} (h : Rel us i t s) (hsv : SV t) (hla : LA t)
    (hs : Cfg.Step instrSem (us.map linearise) E lg t l t') : Goal us E i s lg l t' := by
  cases h with
  | run hck hds hsi hLR hax hsuf hstk htm =>
    exact step_run hok _ (Nat.lt_succ_self _) hck hds hsv.1 hla hsi hLR hax hsuf hstk htm hs
  | enter hck hds hj hl hfs hA hent hsuf hstk hLR hax hKb hnd hfr hdy htm =>
    exact step_enter hck hds hj hl hfs hA hent hsuf hstk hLR hax hKb hnd hfr hdy htm hla hsv.1 hs
  | chain hck hds hk hs' hd hLR hax hbb hbc _ hstk hcc hne hpre htm =>
    exact step_chain hck hsv.1.2 hds hk hs' hd hLR hax (LA.act hla).1 hbb hbc hstk htm hcc hne hpre hs
  | wait hstk => exact step_wait hok hstk hs
  | halted => cases hs
  | trapped => cases hs
  | refused => cases hs
  | envWrong => cases hs
  | wrong => cases hs

/-- **Every reachable state of the linearised units is related** to an
`Lc` state. -/
theorem reach (hok : ∀ U ∈ us, OkD U) {t t' : Cfg.State × List Event} {tr : List Event}
    (h : Sem.Star (Cfg.lts (us.map linearise) E) t tr t') :
    ∀ {i s}, Rel us i t.1 s → SV t.1 → LA t.1 → ∃ i' s', Rel us i' t'.1 s' := by
  induction h with
  | refl => exact fun hr _ _ => ⟨_, _, hr⟩
  | step h₁ _ ih =>
    intro i s hr hsv hla
    obtain ⟨i', s', hr'⟩ := (step_goal hok hr hsv hla h₁.1).rel
    exact ih hr' (sv_step h₁ hsv) (la_step h₁.1 hla)

/-- **The backward simulation** from the linearised units to the `Lc`
units. -/
def sim (hok : ∀ U ∈ us, OkD U) : BSim (Cfg.lts (us.map linearise) E) (Lc.lts us E) where
  R := PRel (us := us)
  final := by
    rintro i ⟨t, lg⟩ ⟨s, lg'⟩ ⟨h, h2, -, -⟩ hf
    dsimp only at h2; subst lg'
    cases h with
    | run | enter | chain => simp [Cfg.lts, Cfg.ltsWith] at hf
    | wait hs =>
      cases hs with
      | nil => exact .inr ⟨_, .refl _, trivial⟩
      | cons => simp [Cfg.lts, Cfg.ltsWith] at hf
    | halted => exact .inr ⟨_, .refl _, trivial⟩
    | trapped => simp [Cfg.lts, Cfg.ltsWith] at hf
    | refused => simp [Cfg.lts, Cfg.ltsWith] at hf
    | envWrong => simp [Cfg.lts, Cfg.ltsWith] at hf
    | wrong => simp [Cfg.lts, Cfg.ltsWith] at hf
  ub := by
    rintro i ⟨t, lg⟩ ⟨s, lg'⟩ ⟨h, h2, -, -⟩ hu
    dsimp only at h2; subst lg'
    cases h with
    | wrong => exact ⟨_, .refl _, .inl trivial⟩
    | _ => simp [Cfg.lts, Cfg.ltsWith] at hu
  envBad := by
    rintro i ⟨t, lg⟩ ⟨s, lg'⟩ ⟨h, h2, -, -⟩ he
    dsimp only at h2; subst lg'
    cases h with
    | envWrong => exact ⟨_, .refl _, .inr trivial⟩
    | _ => simp [Cfg.lts, Cfg.ltsWith] at he
  trap := by
    rintro i ⟨t, lg⟩ ⟨s, lg'⟩ ⟨h, h2, -, -⟩ ht
    dsimp only at h2; subst lg'
    cases h with
    | trapped => exact .inr ⟨_, .refl _, trivial⟩
    | _ => simp [Cfg.lts, Cfg.ltsWith] at ht
  progress := by
    rintro i ⟨t, lg⟩ ⟨s, lg'⟩ ⟨h, h2, -, hla⟩ hnf
    dsimp only at h2; subst lg'
    cases h with
    | run hck _ hsi hLR _ hsuf hstk htm =>
      rcases run_progress lg hck hsi hLR (LA.act hla) hsuf hstk htm with h | ⟨l, c, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr ⟨l, (c, lg ++ l.toList), h, rfl⟩)))
    | @enter _ _ a stk _ _ _ K _ _ _ rs σ₁ m₁ L LK _ hck _ _ _ _ _ _ hsuf =>
      obtain ⟨l, c, h⟩ := code_progress (us := us) (E := E) (a := { a with slots := σ₁ }) (stk := stk) (m := m₁)
        hck (L ++ LK) lg hsuf fun r f h => by simp [goto] at h
      exact .inr (.inr (.inr (.inr ⟨l, (c, lg ++ l.toList), h, rfl⟩)))
    | @chain w sg e body k a stk stk' m env kt st pre cs _ _ _ hck _ _ _ _ _ _ _ _ hsuf _ _ hne =>
      obtain ⟨c', tl, fl, hsh⟩ := chain_shape (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
        (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 (by simpa using hne)
      obtain ⟨l, c, h⟩ := code_progress (us := us) (E := E) hck _ lg hsuf fun r f h => by rw [hsh] at h; cases h
      exact .inr (.inr (.inr (.inr ⟨l, (c, lg ++ l.toList), h, rfl⟩)))
    | wait hs =>
      cases hs with
      | nil => exact absurd trivial hnf
      | @cons f f' stk₀ stk₀' hf hs' =>
        classical
        rename_i m₀
        by_cases hc : ∃ l c, Cfg.Step instrSem (us.map linearise) E lg (.wait (f :: stk₀) m₀) l c
        · obtain ⟨l, c, hc⟩ := hc
          exact .inr (.inr (.inr (.inr ⟨l, (c, lg ++ l.toList), hc, rfl⟩)))
        · refine .inr (.inl ⟨_, .refl _, by simp [Lc.lts], by simp [Lc.lts], by simp [Lc.lts], by simp [Lc.lts], by simp [Lc.lts],
            fun l s' h => ?_⟩)
          obtain ⟨c, hc'⟩ := wait_back (fun U hU => (hok U hU).1) (.cons hf hs') h.1
          exact hc ⟨l, c, hc'⟩
    | halted => exact absurd trivial hnf
    | trapped => exact .inr (.inr (.inr (.inl trivial)))
    | refused => exact .inr (.inr (.inl trivial))
    | envWrong => exact .inl ⟨_, .refl _, .inr trivial⟩
    | wrong => exact .inl ⟨_, .refl _, .inl trivial⟩
  step := by
    rintro i ⟨t, lg⟩ ⟨s, lg'⟩ l ⟨t', lg''⟩ ⟨h, h2, hsv, hla⟩ hst
    have hsv' := sv_step hst hsv
    obtain ⟨hs, h3⟩ := hst
    dsimp only at h2 h3 hsv hsv' hla; subst lg' lg''
    exact (step_goal hok h hsv hla hs).weak hsv' (la_step hs hla)

/-- **`Linearise.correct`**: the linearised units refine the `Lc` units,
from every startup memory, in every environment, if every unit is well
formed and dynamically scoped. -/
theorem correct (us : List Lc.Unit) (E : EnvSpec) (hok : ∀ U ∈ us, Lc.Ok U) (hds : ∀ U ∈ us, U.DynScoped)
    (m₀ : Mem) :
    Refines (Cfg.lts (us.map linearise) E) (.wait [] m₀, []) (Lc.lts us E) (.wait [] m₀, []) :=
  (sim fun U hU => ⟨hok U hU, hds U hU⟩).refines (i := 0) (show PRel (us := us) 0 (.wait [] m₀, []) (.wait [] m₀, []) from
    ⟨Rel.wait .nil, rfl, (fun _ h => by cases h), List.nodup_nil, fun _ h => by cases h⟩)

end VerifiedCC.Compile.Linearise
