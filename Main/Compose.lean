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

The source's initial state is `C.openInit`'s: `(.wait [] m₀, [])` (the
empty trace) for the startup memory `m₀` of `Bridge.init` if its static
initialisers are defined (`C.StartupOK`), and undefined behaviour from
startup otherwise, which permits every behaviour (`refines_of_ub`).

The compiler's checks between passes (`Compile.checkLowered`) give the
premises the lanes' lemmas take: `Typed1` and `Scoped1` of each unit
(`Lower.correct`, `C.progress1`), `Lc.Ok` of each lowered unit
(`Linearise.correct`). The bridge's premises (`Bridge.Correct`, lane C2)
are fields of the chain, each with the lemma that discharges it in the
composition (`prog_ok`, `names_unique`, `fresh_allocs`); see
COMPILER-ARCH.md, *Open points*. Selection's premise `ShapeExtra` (lane
D) is a field (`sel_ok`) until the pipeline checks it (**HOOK**,
`Compile.compileWith`).

The intermediate semantics do not exist yet, so this file states the
chain as a structure (`Chain`) whose fields are the intermediate
semantics, as parameters, and each lane's top-level lemma, as a
hypothesis with the statement of section 3; and it proves the theorems'
statements (`Main/Correctness.lean`) from any `Chain` (`Chain.refines`,
`Chain.noStuck`), and totality from the lanes' totality lemmas
(`total_of_passes`). Source progress is `C.progress1_units` (lane A),
which discharges `ProgressStatement` (`ProgressStatement.of_units`) once
it is restated for the open semantics with the trace (`Progress1Units`).
Each lane instantiates its fields when its lemma is proved; the chain is then one value, and `compile_refines` is
`chain.refines`. A field's statement may be refined when the owning lane
fixes it (COMPILER-ARCH.md: "each lemma's exact statement is fixed by the
owning lane's first PR and agreed with lane G"); the composition here
then changes with it. None of this is in the trusted base: it is proofs,
from hypotheses.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-! ## The pipeline of a list of units -/

/-- The units `units` lower to `lcs`, pass the checks after lowering
(`Typed1`, `Scoped1`, `Lc.Ok`), and emission of the selected
linearisations gives `objs`: what `compileUnit` does, pass by pass. -/
def Pipeline (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj) : Prop :=
  units.mapM (fun u => lower u.2) = .ok lcs ∧
    (units.zip lcs).mapM (fun p => X64.emit p.1.1 (X64.select (linearise p.2)) X64.spillAll) = .ok objs ∧
    units.length = lcs.length ∧
    (∀ u ∈ units, Frontend.Typed1 u.2 ∧ Proof.Progress.Scoped1 u.2) ∧ ∀ U ∈ lcs, Lc.Ok U

theorem pipeline_of_compile :
    ∀ {units : List (Opts × Ast.Program)} {objs : List X64.Obj},
      units.mapM (fun u => compileUnit u.1 u.2) = .ok objs → ∃ lcs, Pipeline units lcs objs
  | [], objs, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h; cases h
    exact ⟨[], rfl, rfl, rfl, (fun _ h => nomatch h), fun _ h => nomatch h⟩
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
        obtain ⟨lc, hlc, ht, hs, hok, hem⟩ := compileUnit_ok.mp hu
        obtain ⟨lcs, h₁, h₂, h₃, h₄, h₅⟩ := pipeline_of_compile hus
        refine ⟨lc :: lcs, ?_, ?_, by simp [h₃], ?_, ?_⟩
        · simp only [List.mapM_cons, bind, Except.bind, hlc, h₁, pure, Except.pure]
        · simp only [List.zip_cons_cons, List.mapM_cons, bind, Except.bind, hem, h₂, pure, Except.pure]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨ht, hs⟩
          · exact h₄ v hv
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact hok
          · exact h₅ V hV

/-- The emission of a pipeline in the form of lane E's
`EmitCorrectStatement` (`Proof/Emit/Correct.lean`, m3-laneE): the units'
options, zipped with the selected linearisations. -/
theorem emit_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) :
    ((units.map (·.1)).zip ((lcs.map linearise).map X64.select)).mapM
        (fun p => X64.emit p.1 p.2 X64.spillAll) = .ok objs ∧
      (units.map (·.1)).length = ((lcs.map linearise).map X64.select).length := by
  obtain ⟨-, he, hl, -⟩ := hp
  refine ⟨?_, by simp [hl]⟩
  have key : ∀ (us : List (Opts × Ast.Program)) (ls : List Lc.Unit),
      (us.map (·.1)).zip ((ls.map linearise).map X64.select) =
        (us.zip ls).map (fun p => (p.1.1, X64.select (linearise p.2))) := by
    intro us; induction us with
    | nil => intro ls; rfl
    | cons u us ih => intro ls; cases ls with
      | nil => rfl
      | cons l ls => simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [key, List.mapM_map]
  exact he

/-! ## Initial states -/

/-- A refinement into a state that is undefined behaviour holds: every
behaviour extends the empty trace, after which the source is undefined. -/
theorem refines_of_ub {σ τ ε : Type} {T : LTS τ ε} {S : LTS σ ε} {t : τ} {s : σ} (hs : S.ub s) :
    Refines T t S s := by
  intro bt _
  refine ⟨.ub [], .ub (.refl s) hs, .inr (.inl ⟨[], .inl rfl, ?_⟩)⟩
  cases bt <;> first | exact List.nil_prefix | rfl

/-- The startup memory `m₀` gives an initial state of the source: with the
environment in control and the empty trace if its static initialisers are
defined, undefined behaviour otherwise. -/
theorem openInit_of_initMem {S : C.Linked} {m₀ : C.Mem} (hwf : S.WF) (hm₀ : C.InitMem S m₀) :
    (C.StartupOK S m₀ ∧ C.openInit S (.wait [] m₀, [])) ∨ (¬ C.StartupOK S m₀ ∧ C.openInit S (.wrong, [])) := by
  by_cases h : C.StartupOK S m₀
  · exact .inl ⟨h, hwf, rfl, m₀, hm₀, .inl ⟨h, rfl⟩⟩
  · exact .inr ⟨h, hwf, rfl, m₀, hm₀, .inr ⟨h, rfl⟩⟩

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
  /-- The premises of `Bridge.Correct` on the linearised units (lane C2):
  `ProgOk` (the bridge's checks beyond `Cfg.Ok`), `FuncNamesUnique` (the
  environment calls in by name) and `FreshAllocs'` (an `alloc` names
  slots with no live instance, in every execution from `m₀`). -/
  ProgOk : List Cfg.Unit → Prop
  NamesUnique : List Cfg.Unit → Prop
  FreshAllocs : List Cfg.Unit → C.EnvSpec → C.Mem → Prop
  /-- `Mx` (lane D). -/
  σMx : Type
  mxLts : List X64.Mx.Unit → Bridge.FlatLayout → LTS σMx C.Event
  mxInit : Bridge.FlatLayout → Flat → σMx
  /-- Selection's premise on a linearised unit (lane D's `ShapeExtra`). -/
  SelOk : Cfg.Unit → Prop
  /-- The layout emission gives a linked image (lane E, `Emit.layout`). -/
  layout : Link.Linked → List X64.Obj → Link.Linked.Stack → Bridge.FlatLayout
  /-- `Lower.correct` (lane A), from a startup memory whose static
  initialisers are defined, with the empty trace. -/
  lower_correct : ∀ (units : List (Opts × Ast.Program)) lcs E m₀,
    units.mapM (fun u => lower u.2) = .ok lcs → (∀ u ∈ units, Frontend.Typed1 u.2 ∧ Proof.Progress.Scoped1 u.2) →
    (srcOf units).WF → C.InitMem (srcOf units) m₀ → C.StartupOK (srcOf units) m₀ →
    Refines (lcLts lcs E) (lcInit m₀) (C.openLTS (srcOf units) E) (.wait [] m₀, [])
  /-- `Linearise.correct` (lane B), for well-formed units. -/
  linearise_correct : ∀ lcs E m₀, (∀ U ∈ lcs, Lc.Ok U) →
    Refines (cfgLts (lcs.map linearise) E) (cfgInit m₀) (lcLts lcs E) (lcInit m₀)
  /-- `Bridge.correct` (lane C, `Bridge.Correct`). -/
  bridge_correct : ∀ gs E FL m₀ f₀, WF FL gs → InitRel gs FL m₀ f₀ → ProgOk gs → NamesUnique gs →
    FreshAllocs gs E m₀ → Refines (flatLts gs FL) (flatInit FL f₀) (cfgLts gs E) (cfgInit m₀)
  /-- The discharge of `ProgOk` (owed: from `Lc.Ok` and the lowering's
  types, through `Linearise.ok`). -/
  prog_ok : ∀ (units : List (Opts × Ast.Program)) lcs objs, Pipeline units lcs objs → ProgOk (lcs.map linearise)
  /-- The discharge of `FuncNamesUnique` (owed: from `C.Linked.WF` and
  `Typed1`'s distinct symbols, with the unit-qualified names of static
  functions). -/
  names_unique : ∀ (units : List (Opts × Ast.Program)) lcs objs, Pipeline units lcs objs → (srcOf units).WF →
    NamesUnique (lcs.map linearise)
  /-- The discharge of `FreshAllocs'` (owed: an invariant of linearised
  programs, lane B). -/
  fresh_allocs : ∀ (units : List (Opts × Ast.Program)) lcs objs E m₀, Pipeline units lcs objs →
    C.InitMem (srcOf units) m₀ → FreshAllocs (lcs.map linearise) E m₀
  /-- `Select.correct` (lane D). -/
  select_correct : ∀ gs FL f₀, (∀ g ∈ gs, SelOk g) →
    Refines (mxLts (gs.map X64.select) FL) (mxInit FL f₀) (flatLts gs FL) (flatInit FL f₀)
  /-- **HOOK (lane D)**: `ShapeExtra` of the linearised units, by the
  pipeline's check once `Compile.compileWith` makes it. -/
  sel_ok : ∀ (units : List (Opts × Ast.Program)) lcs objs, Pipeline units lcs objs → ∀ g ∈ lcs.map linearise, SelOk g
  /-- `Emit.correct` (lane E, `EmitCorrectStatement` of
  `Proof/Emit/Correct.lean` on m3-laneE, with `F := ifaceOf units`): the
  loaded linked image of the emitted units refines `Mx` under the layout
  emission gives it. Instantiated by `correct_of_sims`, with
  `mxLts := Mx.lts`, `mxInit := Mx.init`, `flatOf := Emit.flatOf`,
  `layout := Emit.layout` (the premise `FL.top = I.base.top` holds by
  `rfl`, `ctx_top`). Lane E's obligations also need `RetW` at each call in
  (the return width of `entriesOf` against the selected function's
  returns), owed by lane G (COMPILER-ARCH.md, *Open points*). -/
  emit_correct : ∀ (os : List Opts) (ms : List X64.Mx.Unit) (objs : List X64.Obj) (bases : List (List Nat))
    (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) (s₀ : MachineState),
    (os.zip ms).mapM (fun p => X64.emit p.1 p.2 X64.spillAll) = .ok objs →
    os.length = ms.length → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    Open.LinkLoaded L st F s₀ →
    Refines (Open.lts (Open.image L st F)) (Open.init s₀) (mxLts ms (layout L objs st)) (mxInit (layout L objs st) (flatOf s₀))
  /-- The layout emission gives the linked image is well formed for the
  linearised units (`FlatLayout.WF`; owed by lane C with lane E's
  layout facts). -/
  layout_wf : ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    WF (layout L objs st) (lcs.map linearise)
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
  rcases openInit_of_initMem hwf hm₀ with ⟨hok, hinit⟩ | ⟨-, hinit⟩
  · have hWF := c.layout_wf units lcs objs bases foreign envRet L st s₀ hp hb hf hl hwf hld
    have hE := c.emit_correct _ _ objs bases foreign envRet L st (ifaceOf units) s₀ (emit_of_pipeline hp).1
      (emit_of_pipeline hp).2 hb hf hl hld
    refine ⟨_, hinit, ?_⟩
    exact hE.trans <| (c.select_correct _ _ _ (c.sel_ok units lcs objs hp)).trans <|
      (c.bridge_correct _ E _ _ _ hWF hrel (c.prog_ok units lcs objs hp) (c.names_unique units lcs objs hp hwf)
        (c.fresh_allocs units lcs objs E m₀ hp hm₀)).trans <|
      (c.linearise_correct lcs E m₀ hp.2.2.2.2).trans
        (c.lower_correct units lcs E m₀ hp.1 hp.2.2.2.1 hwf hm₀ hok)
  · exact ⟨_, hinit, refines_of_ub (S := C.openLTS (srcOf units) E) trivial⟩

/-! ## Source progress -/

/-- `C.progress1` (lane A), as the composition uses it: no initial state
of linked units that pass the intake check has a stuck source
behaviour. -/
def ProgressStatement : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) c₀,
    (∀ u ∈ units, Intake u.2) → C.openInit (srcOf units) c₀ →
    ∀ tr, ¬ Behaves (C.openLTS (srcOf units) E) c₀ (.stuck tr)

/-- The statement of lane A's `C.progress1_units` (`Proof/Progress/Main.lean`
on m3-laneA-progress c18724c), for the open semantics with the trace
(m3-slice c38c71f): from a startup memory, with the empty trace. Lane A's
theorem is proved for the semantics before the trace was added, at
`.wait [] m₀`; restated as here when it is ported. -/
def Progress1Units : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (m₀ : C.Mem),
    (∀ u ∈ units, Frontend.Typed1 u.2) → (∀ u ∈ units, Proof.Progress.Scoped1 u.2) →
    C.InitMem { target := Target.x86_64_linux, units := units.map (·.2) } m₀ → ∀ tr,
    ¬ Behaves (C.openLTS { target := Target.x86_64_linux, units := units.map (·.2) } E) (.wait [] m₀, []) (.stuck tr)

/-- The undefined state of the open semantics has no step. -/
theorem wrong_no_step {S : C.Linked} {E : C.EnvSpec} {log : List C.Event} {l : Option C.Event} {s' : C.State} :
    ¬ C.Step S E log .wrong l s' := by
  intro h; cases h

/-- **`ProgressStatement` from lane A's `C.progress1_units`.** An initial
state is a startup memory with the empty trace, where progress applies,
or undefined behaviour, which is not stuck. -/
theorem ProgressStatement.of_units (h : Progress1Units) : ProgressStatement := by
  intro E units c₀ hin ⟨_, hlog, m₀, hm₀, hc⟩ tr hb
  obtain ⟨c, l⟩ := c₀
  cases hlog
  rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h E units m₀ (fun u hu => (hin u hu).2.1) (fun u hu => (hin u hu).2.2) hm₀ tr hb
  · cases hb with
    | stuck hst hstk =>
      cases hst with
      | refl => exact hstk.2.1 trivial
      | step hs _ => exact wrong_no_step hs.1

/-- **Theorem 2' from the chain and source progress.** -/
theorem Chain.noStuck (c : Chain) (hprog : ProgressStatement) : NoStuckStatement := by
  intro E units bases foreign envRet L st s₀ hL hwf hld hin
  obtain ⟨c₀, hc₀, hr⟩ := c.refines E units bases foreign envRet L st s₀ hL hwf hld
  refine ⟨c₀, hc₀, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hi⟩ := hr bt hbt
  exact ⟨bs, hbs, hi, fun tr h => hprog E units c₀ hin hc₀ tr (h ▸ hbs)⟩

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
  obtain ⟨c₀, hc₀, hr⟩ := h E units bases foreign envRet L st s₀ hL hwf hld
  exact ⟨c₀, hc₀, refines_safe hr (hsafe c₀ hc₀)⟩

/-! ## Totality -/

/-- **Theorem 1 from the lanes' totality lemmas**: `Lower.total` (lane A,
with the lowering's invariant `Lc.Ok`), the facts the pipeline checks
after lowering (`Typed1`, `Scoped1`: the frontend's `WellTyped` is to
imply them), `Linearise.ok` (lane B, `Cfg.Ok`), `Select.ok` (lane D,
`Mx.Ok`) and `Emit.total` (lane E: `Emit.total' hspec`, from the asm
library's `CheckSpec`, owed upstream, kim-em/lean-verified-asm#14, and
`NamesOk'` of the selected unit under the unit's options, here `NamesOk`,
which the source and the tag give: `names_ok`, owed). When the pipeline
checks `ShapeExtra` (**HOOK**, lane D), linearisation's totality owes it
too. -/
theorem total_of_passes {Accepted : Ast.Program → Prop} {CfgOk : Cfg.Unit → Prop} {MxOk : X64.Mx.Unit → Prop}
    {NamesOk : Opts → X64.Mx.Unit → Prop}
    (lower_total : ∀ p, Accepted p → ∃ q, lower p = .ok q ∧ Lc.Ok q)
    (intake : ∀ p, Accepted p → Frontend.Typed1 p ∧ Proof.Progress.Scoped1 p)
    (linearise_ok : ∀ q, Lc.Ok q → CfgOk (linearise q))
    (select_ok : ∀ g, CfgOk g → MxOk (X64.select g))
    (names_ok : ∀ o p q, o.TagOk → Accepted p → lower p = .ok q → NamesOk o (X64.select (linearise q)))
    (emit_total : ∀ o m, MxOk m → NamesOk o m → ∃ obj, X64.emit o m X64.spillAll = .ok obj) :
    TotalStatement Accepted := by
  intro o p ho hp
  obtain ⟨q, hq, hok⟩ := lower_total p hp
  obtain ⟨obj, hobj⟩ := emit_total o _ (select_ok _ (linearise_ok q hok)) (names_ok o p q ho hp hq)
  exact ⟨obj, compileUnit_ok.mpr ⟨q, hq, (intake p hp).1, (intake p hp).2, hok, hobj⟩⟩

end VerifiedCC.Main
