/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Correctness

/-!
# How the main theorems compose from the per-pass lemmas

docs/design/COMPILER-ARCH.md, section 4, *How they compose*. With `lcs`
the lowered units, `gs = lcs.map linearise`, `ms = gs.map select`, the
objects `objs` and the layout `FL` emission gives the linked image:

```
Open.lts (image L st F)  ⊑  Mx.lts ms FL         Emit.correct      (lane E)
Mx.lts ms FL             ⊑  Cfg.flatLTS gs FL    Select.correct    (lane D)
Cfg.flatLTS gs FL        ⊑  Cfg.lts gs E         Bridge.correct    (lane C), FL.WF from Emit.correct,
                                                 InitRel and m₀ from Bridge.init
Cfg.lts gs E             ⊑  Lc.lts lcs E         Linearise.correct (lane B)
Lc.lts lcs E             ⊑  C.openLTS (srcOf units) E  Lower.correct (lane A)
```

The intermediate semantics do not exist yet, so this file states the
chain as a structure (`Chain`) whose fields are the intermediate
semantics, as parameters, and each lane's top-level lemma, as a
hypothesis with the statement of section 3; and it proves the theorems'
statements (`Main/Correctness.lean`) from any `Chain` (`Chain.refines`,
`Chain.noStuck`), and totality from the lanes' totality lemmas
(`total_of_passes`). Each lane instantiates its fields when its lemma is
proved; the chain is then one value, and `compile_refines` is
`chain.refines`. A field's statement may be refined when the owning lane
fixes it (COMPILER-ARCH.md: "each lemma's exact statement is fixed by the
owning lane's first PR and agreed with lane G"); the composition here
then changes with it. None of this is in the trusted base: it is proofs,
from hypotheses.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-! ## The pipeline of a list of units -/

/-- The units `units` lower to `lcs`, and emission of the selected
linearisations gives `objs`: what `compileUnit` does, pass by pass. -/
def Pipeline (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj) : Prop :=
  units.mapM (fun u => lower u.2) = .ok lcs ∧
    (units.zip lcs).mapM (fun p => X64.emit p.1.1 (X64.select (linearise p.2)) X64.spillAll) = .ok objs ∧
    units.length = lcs.length

theorem pipeline_of_compile :
    ∀ {units : List (Opts × Ast.Program)} {objs : List X64.Obj},
      units.mapM (fun u => compileUnit u.1 u.2) = .ok objs → ∃ lcs, Pipeline units lcs objs
  | [], objs, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h; cases h
    exact ⟨[], rfl, rfl, rfl⟩
  | u :: us, objs, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hu : compileUnit u.1 u.2 with
    | error e => rw [hu] at h; cases h
    | ok obj =>
      rw [hu] at h
      cases hus : us.mapM (fun u => compileUnit u.1 u.2) with
      | error e => rw [hus] at h; cases h
      | ok objs' =>
        rw [hus] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨lc, hlc, hem⟩ := compileUnit_ok.mp hu
        obtain ⟨lcs, h₁, h₂, h₃⟩ := pipeline_of_compile hus
        refine ⟨lc :: lcs, ?_, ?_, by simp [h₃]⟩
        · simp only [List.mapM_cons, bind, Except.bind, hlc, h₁, pure, Except.pure]
        · simp only [List.zip_cons_cons, List.mapM_cons, bind, Except.bind, hem, h₂, pure, Except.pure]

/-! ## The chain of per-pass lemmas -/

/-- **The milestone-3 chain**: the intermediate semantics, and each
lane's top-level lemma as a hypothesis (COMPILER-ARCH.md, section 3).
`Flat` is the type of the flat machine's initial memories, `flatOf` the
flat memory of a loaded machine state. -/
structure Chain where
  /-- `Lc` (lane A): states, `Lc.lts`, its initial state from a startup memory. -/
  σLc : Type
  lcLts : List Lc.Unit → C.EnvSpec → LTS σLc C.Event
  lcInit : C.Mem → σLc
  /-- `Cfg` over block memory (lane B). -/
  σCfg : Type
  cfgLts : List Cfg.Unit → C.EnvSpec → LTS σCfg C.Event
  cfgInit : C.Mem → σCfg
  /-- `Cfg` over flat memory (lane C), under a flat layout. -/
  Flat : Type
  σFlat : Type
  flatLts : List Cfg.Unit → Bridge.FlatLayout → LTS σFlat C.Event
  flatInit : Bridge.FlatLayout → Flat → σFlat
  flatOf : MachineState → Flat
  /-- `FlatLayout.WF` and the bridge's initial relation (lane C). -/
  WF : Bridge.FlatLayout → List Cfg.Unit → Prop
  InitRel : List Cfg.Unit → Bridge.FlatLayout → C.Mem → Flat → Prop
  /-- `Mx` (lane D). -/
  σMx : Type
  mxLts : List X64.Mx.Unit → Bridge.FlatLayout → LTS σMx C.Event
  mxInit : Bridge.FlatLayout → Flat → σMx
  /-- The layout emission gives a linked image (lane E, `Emit.layout`). -/
  layout : Link.Linked → List X64.Obj → Link.Linked.Stack → Bridge.FlatLayout
  /-- `Lower.correct` (lane A). -/
  lower_correct : ∀ (units : List (Opts × Ast.Program)) lcs E m₀,
    units.mapM (fun u => lower u.2) = .ok lcs → (srcOf units).WF → C.InitMem (srcOf units) m₀ →
    Refines (lcLts lcs E) (lcInit m₀) (C.openLTS (srcOf units) E) (.wait [] m₀)
  /-- `Linearise.correct` (lane B). -/
  linearise_correct : ∀ lcs E m₀, Refines (cfgLts (lcs.map linearise) E) (cfgInit m₀) (lcLts lcs E) (lcInit m₀)
  /-- `Bridge.correct` (lane C). -/
  bridge_correct : ∀ gs E FL m₀ f₀, WF FL gs → InitRel gs FL m₀ f₀ →
    Refines (flatLts gs FL) (flatInit FL f₀) (cfgLts gs E) (cfgInit m₀)
  /-- `Select.correct` (lane D). -/
  select_correct : ∀ gs FL f₀, Refines (mxLts (gs.map X64.select) FL) (mxInit FL f₀) (flatLts gs FL) (flatInit FL f₀)
  /-- `Emit.correct` (lane E): the loaded linked image of the emitted
  units refines `Mx` under the layout emission gives it, which is well
  formed. -/
  emit_correct : ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    WF (layout L objs st) (lcs.map linearise) ∧
      Refines (Open.lts (Open.image L st (ifaceOf units))) (Open.init s₀)
        (mxLts ((lcs.map linearise).map X64.select) (layout L objs st)) (mxInit (layout L objs st) (flatOf s₀))
  /-- `Bridge.init` (lane C, with lane E's `Emit.data`): a startup memory
  of the source related to the loaded image's flat memory. -/
  bridge_init : ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    ∃ m₀, C.InitMem (srcOf units) m₀ ∧ InitRel (lcs.map linearise) (layout L objs st) m₀ (flatOf s₀)

/-- **Theorem 2 from the chain.** -/
theorem Chain.refines (c : Chain) : RefinesStatement := by
  intro E units bases foreign envRet L st s₀ ⟨objs, hc, hb, hf, hl⟩ hwf hld
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hc
  obtain ⟨m₀, hm₀, hrel⟩ := c.bridge_init units lcs objs bases foreign envRet L st s₀ hp hb hf hl hwf hld
  obtain ⟨hWF, hE⟩ := c.emit_correct units lcs objs bases foreign envRet L st s₀ hp hb hf hl hwf hld
  refine ⟨m₀, hm₀, ?_⟩
  exact hE.trans <| (c.select_correct _ _ _).trans <| (c.bridge_correct _ E _ _ _ hWF hrel).trans <|
    (c.linearise_correct lcs E m₀).trans (c.lower_correct units lcs E m₀ hp.1 hwf hm₀)

/-- `C.progress1` (lane A), as the composition uses it: a startup memory
of linked units of the first slice has no stuck source behaviour. -/
def ProgressStatement : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) m₀,
    (∀ u ∈ units, Frontend.Slice1.InSlice1 u.2) → (srcOf units).WF → C.InitMem (srcOf units) m₀ →
    ∀ tr, ¬ Behaves (C.openLTS (srcOf units) E) (.wait [] m₀) (.stuck tr)

/-- **Theorem 2' from the chain and source progress.** -/
theorem Chain.noStuck (c : Chain) (hprog : ProgressStatement) : NoStuckStatement := by
  intro E units bases foreign envRet L st s₀ hL hwf hld hsl
  obtain ⟨m₀, hm₀, hr⟩ := c.refines E units bases foreign envRet L st s₀ hL hwf hld
  refine ⟨m₀, hm₀, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hi⟩ := hr bt hbt
  exact ⟨bs, hbs, hi, fun tr h => hprog E units m₀ hsl hwf hm₀ tr (h ▸ hbs)⟩

/-- A refinement into a safe source permits only source behaviours,
`envBad` extensions and faults after a source prefix. -/
theorem refines_safe {σ τ ε : Type} {T : LTS τ ε} {S : LTS σ ε} {t : τ} {s : σ}
    (hr : Refines T t S s) (hs : Safe S s) (bt : Beh ε) (hbt : Behaves T t bt) :
    ∃ bs, Behaves S s bs ∧
      (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr) := by
  obtain ⟨bs, hbs, hi⟩ := hr bt hbt
  refine ⟨bs, hbs, ?_⟩
  rcases hi with h | ⟨tr, (h | h), hp⟩ | h
  · exact .inl h
  · subst h; exact absurd hbs (hs tr)
  · exact .inr (.inl ⟨tr, h, hp⟩)
  · exact .inr (.inr h)

/-- **The safe-program corollary from Theorem 2.** -/
theorem safe_of_refines (h : RefinesStatement) : SafeStatement := by
  intro E units bases foreign envRet L st s₀ hL hwf hld hsafe
  obtain ⟨m₀, hm₀, hr⟩ := h E units bases foreign envRet L st s₀ hL hwf hld
  exact ⟨m₀, hm₀, refines_safe hr (hsafe m₀ hm₀)⟩

/-! ## Totality -/

/-- **Theorem 1 from the lanes' totality lemmas**: `Lower.total` (lane A,
with the lowering's invariant `LcOk`), `Linearise.ok` (lane B, `Cfg.Ok`),
`Select.ok` (lane D, `Mx.Ok`) and `Emit.total` (lane E). -/
theorem total_of_passes {Accepted : Ast.Program → Prop} {LcOk : Lc.Unit → Prop} {CfgOk : Cfg.Unit → Prop}
    {MxOk : X64.Mx.Unit → Prop}
    (lower_total : ∀ p, Accepted p → ∃ q, lower p = .ok q ∧ LcOk q)
    (linearise_ok : ∀ q, LcOk q → CfgOk (linearise q))
    (select_ok : ∀ g, CfgOk g → MxOk (X64.select g))
    (emit_total : ∀ o m, MxOk m → ∃ obj, X64.emit o m X64.spillAll = .ok obj) :
    TotalStatement Accepted := by
  intro o p hp
  obtain ⟨q, hq, hok⟩ := lower_total p hp
  obtain ⟨obj, hobj⟩ := emit_total o _ (select_ok _ (linearise_ok q hok))
  exact ⟨obj, compileUnit_ok.mpr ⟨q, hq, hobj⟩⟩

end VerifiedCC.Main
