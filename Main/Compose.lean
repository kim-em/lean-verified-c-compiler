/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Correctness
import VerifiedCC.Bridge.TermLemmas
import VerifiedCC.Proof.Linearise.Corresp
import VerifiedCC.Proof.Lower.SymsUnique
import VerifiedCC.Proof.Emit.LayoutWF
import VerifiedCC.Target.LinkCheck

/-!
# How the main theorems compose from the per-pass lemmas

docs/design/COMPILER-ARCH.md, section 4, *How they compose*. With `lcs`
the lowered units, `gs = lcs.map linearise`, `ms = gs.map select`, the
objects `objs` and the layout `FL` emission gives the linked image:

```
Open.lts (image L st F)  ⊑  Mx.lts ms FL         Emit.correct      (lane E)
Mx.lts ms FL             ⊑  Cfg.flatLTS gs FL    Select.correct    (lane D)
Cfg.flatLTS gs FL        ⊑  Cfg.lts gs E         Bridge.correct    (lane C), FL.WF from layout_wf,
                                                 InitRel and m₀ from Bridge.init
Cfg.lts gs E             ⊑  Lc.lts lcs E         Linearise.correct (lane B)
Lc.lts lcs E             ⊑  C.openLTS (srcOf units) E  Lower.correct (lane A)
```

The source's initial state is `C.openInit`'s: `(.wait [] m₀, [])` (the
empty trace) for the startup memory `m₀` of `Bridge.init` if its static
initialisers are defined (`C.StartupOK`), and undefined behaviour from
startup otherwise, which permits every behaviour (`refines_of_ub`).

The compiler's checks between passes (`Compile.checkLowered`,
`Compile.checkLinearised`) give the premises the lanes' lemmas take:
`Typed1` and `Scoped1` of each unit (`Lower.correct`, `C.progress1`),
`Lc.Ok` of each lowered unit (`Linearise.correct`, `Linearise.ok`,
`Linearise.freshAllocs`), `ShapeExtra` and `progExtra` of each
linearised unit (`shapeExtra_of_pipeline`, `progOk_of_pipeline`). The
bridge's premises (`Bridge.Correct`, lane C) are `Bridge.ProgOk`
(`progOk_of_pipeline`) and fields of the chain, each with the lemma that
discharges it in the composition (`funcSymsUnique_of_pipeline`,
`fresh_allocs`); see
COMPILER-ARCH.md, *Open points*. Selection's premises (`Select.correct`,
lane D2) are `Cfg.Ok` of each linearised unit (`cfg_ok`,
`Linearise.ok`), `ShapeExtra` (`shapeExtra_of_pipeline`),
`FL.WF` (`layout_wf`) and the stack mapped in the initial flat memory
(`stack_mapped`, `InitRel.stackMapped`); emission's (lane E,
`EmitCorrectStatement`) is `Mx.Ok` of each selected unit (`mx_ok`,
`Select.ok_of_cfgOk`).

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

open CFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-! ## The pipeline of a list of units -/

/-- The units `units` lower to `lcs`, pass the checks after lowering
(`Typed1`, `Scoped1`, `Lc.Ok`) and after linearisation (`ShapeExtra`,
`progExtra`), and emission of the selected linearisations gives `objs`:
what `compileUnit` does, pass by pass. -/
def Pipeline (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj) : Prop :=
  units.mapM (fun u => lower u.2) = .ok lcs ∧
    (units.zip lcs).mapM (fun p => X64.emit p.1.1 (X64.select (linearise p.2)) X64.spillAll) = .ok objs ∧
    units.length = lcs.length ∧
    (∀ u ∈ units, Frontend.Typed1 u.2 ∧ Proof.Progress.Scoped1 u.2) ∧ (∀ U ∈ lcs, Lc.Ok U) ∧
    ∀ U ∈ lcs, X64.Select.ShapeExtra (linearise U) ∧ progExtra (linearise U) = true

theorem pipeline_of_compile :
    ∀ {units : List (Opts × Ast.Program)} {objs : List X64.Obj},
      units.mapM (fun u => compileUnit u.1 u.2) = .ok objs → ∃ lcs, Pipeline units lcs objs
  | [], objs, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h; cases h
    exact ⟨[], rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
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
        obtain ⟨lc, hlc, ht, hs, hok, hsh, hpx, hem⟩ := compileUnit_ok.mp hu
        obtain ⟨lcs, h₁, h₂, h₃, h₄, h₅, h₆⟩ := pipeline_of_compile hus
        refine ⟨lc :: lcs, ?_, ?_, by simp [h₃], ?_, ?_, ?_⟩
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
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact ⟨hsh, hpx⟩
          · exact h₆ V hV

/-! ## The checks after linearisation -/

/-- `ShapeExtra` of the linearised units, from the pipeline's check
(`Compile.checkLinearised`). -/
theorem shapeExtra_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : ∀ g ∈ lcs.map linearise, X64.Select.ShapeExtra g := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  exact (hp.2.2.2.2.2 q hq).1

theorem callTyped_of {i : Cfg.Inst} (h : callTypedB i = true) : Bridge.CallTyped i := by
  cases i with
  | op i =>
    cases i with
    | call dst f sig args =>
      simp only [callTypedB, Instr.sigOk, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨h.1, fun x hx => ?_⟩
      subst hx
      have h2 := h.2; simp at h2; exact h2.symm
    | _ => trivial
  | _ => trivial

theorem retTyped_of {fn : Cfg.Func} {t : Cfg.Term} (h : retTypedB fn t = true) : Bridge.RetTyped fn t := by
  cases t with
  | ret v =>
    cases v with
    | some e => simpa [retTypedB, Bridge.RetTyped] using h
    | none => trivial
  | _ => trivial

/-- **`Bridge.ProgOk` of checked linearised units**: `Cfg.Ok` is
`Linearise.ok`, the rest the pipeline's `progExtra`. -/
theorem progOk_of_checks {gs : List Cfg.Unit} (hok : ∀ g ∈ gs, Cfg.Ok g) (hx : ∀ g ∈ gs, progExtra g = true) :
    Bridge.ProgOk gs := by
  have key : ∀ u fn, (u, fn) ∈ Bridge.funcsOf gs →
      (∀ d ∈ fn.slots, 0 < d.size ∧ 0 < d.align ∧ 16 % d.align = 0) ∧ ∀ lb ∈ fn.blocks, (∀ i ∈ lb.2.body, callTypedB i = true) ∧
        retTypedB fn lb.2.term = true := by
    intro u fn hf
    obtain ⟨g, hg, hfn⟩ := Bridge.TermStep.mem_funcsOf hf
    have h := List.all_eq_true.mp (hx g hg) fn hfn
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun lb hlb => h.2 lb hlb⟩
  refine ⟨hok, fun u fn hf d hd => ((key u fn hf).1 d hd).1, ?_, ?_⟩
  · intro u fn hf l blk hb i hi
    exact callTyped_of (((key u fn hf).2 (l, blk) hb).1 i hi)
  · intro u fn hf l blk hb
    exact retTyped_of ((key u fn hf).2 (l, blk) hb).2

/-- **`prog_ok`**: the linearised units of a pipeline are `Bridge.ProgOk`. -/
theorem progOk_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : Bridge.ProgOk (lcs.map linearise) := by
  refine progOk_of_checks (fun g hg => ?_) (fun g hg => ?_) <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  · exact Linearise.ok (hp.2.2.2.2.1 q hq)
  · exact (hp.2.2.2.2.2 q hq).2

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
  simp only [Function.comp_def]
  exact he

/-- **The functions' symbols of the linearised units are distinct**
(`Bridge.FuncSymsUnique`, from `C.Linked.WF.oneDef`:
`Proof.Lower.funcSymsUnique`). -/
theorem funcSymsUnique_of_pipeline {units : List (Opts × Ast.Program)} {lcs objs}
    (hp : Pipeline units lcs objs) (hwf : (srcOf units).WF) : Bridge.FuncSymsUnique (lcs.map linearise) := by
  have h : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  exact Proof.Lower.funcSymsUnique h hwf

/-- **`layout_wf`**: the layout emission gives the linked image is well
formed for the linearised units, under `Proof.Emit.LayoutGaps`
(`Proof.Emit.layout_wf_of_gaps`). -/
theorem layout_wf {units : List (Opts × Ast.Program)} {lcs objs} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState} (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L)
    (hld : Open.LinkLoaded L st F s₀)
    (G : Proof.Emit.LayoutGaps (units.map (·.1)) (lcs.map linearise) objs L st) :
    (X64.Emit.layout L objs st).WF (lcs.map linearise) :=
  Proof.Emit.layout_wf_of_gaps (emit_of_pipeline hp).1 (emit_of_pipeline hp).2 hb hbs hL hld
    (fun g hg => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg; exact Linearise.ok (hp.2.2.2.2.1 q hq))
    (fun g hg => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg; exact (hp.2.2.2.2.2 q hq).2) G

/-- The bytes the bridge owns under the layout outside the stack (the
units' defined objects and functions, and every symbol's extent) lie in
the loaded image's footprint. -/
def SymsInFootprint (gs : List Cfg.Unit) (FL : Bridge.FlatLayout) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) : Prop :=
  ∀ x, Cfg.Owned gs FL x ∨ Bridge.InSym gs FL x → ¬ (FL.stackLo - 16 ≤ x ∧ x < FL.top) → Open.footprint L st F x

/-- **`Bridge.ImageAreaOK` from the statements' premise** that the
environment's image area covers the loaded image's footprint: the stack
part directly (the layout's stack is the loader's), the rest by
`SymsInFootprint`. -/
theorem imageAreaOK_of_footprint {gs : List Cfg.Unit} {E : C.EnvSpec} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {objs : List X64.Obj} (hA : ∀ x, Open.footprint L st F x → E.imageArea x)
    (hs : SymsInFootprint gs (X64.Emit.layout L objs st) L st F) : Bridge.ImageAreaOK gs E (X64.Emit.layout L objs st) := by
  intro x hx
  apply hA
  by_cases hst : (X64.Emit.layout L objs st).stackLo - 16 ≤ x ∧ x < (X64.Emit.layout L objs st).top
  · exact .inl hst
  · exact hs x hx hst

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

/-- Each section of each object is placed at a multiple of its alignment
(`LinkedFrom`'s second half of one base per section). -/
def BasesAligned (objs : List X64.Obj) (bases : List (List Nat)) : Prop :=
  ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
    ∀ (k : Nat) (s : X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base → base % s.align = 0

theorem alignErrors_nil {placed : List (Nat × Nat)} (h : Target.LinkCheck.alignErrors placed = []) :
    ∀ x ∈ placed, x.2 % x.1 = 0 := by
  intro x hx
  have := List.filterMap_eq_nil_iff.mp h x hx
  revert this
  by_cases hx' : x.2 % x.1 = 0 <;> simp [hx']

/-- **`BasesAligned` from the linked-image check of the alignment**
(`Target.LinkCheck.alignErrors` of the sections' placements). -/
theorem basesAligned_of_alignErrors {objs : List X64.Obj} {bases : List (List Nat)}
    (h : Target.LinkCheck.alignErrors (X64.Obj.placements objs bases) = []) : BasesAligned objs bases := by
  intro i o b ho hb k s base hs hbase
  have hmem : (s.align, base) ∈ X64.Obj.placements objs bases := by
    simp only [X64.Obj.placements, List.mem_flatMap, List.mem_map]
    refine ⟨(o, b), ?_, (s, base), ?_, rfl⟩
    · rw [List.mem_iff_getElem?]; exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨ho, hb⟩⟩
    · rw [List.mem_iff_getElem?]; exact ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨hs, hbase⟩⟩
  exact alignErrors_nil h _ hmem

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
  /-- The bridge's initial relation (lane C). The layout is emission's
  (`Emit.layout`) and its well-formedness `Bridge.FlatLayout.WF`. -/
  InitRel : List Cfg.Unit → Bridge.FlatLayout → C.Mem → Flat → Prop
  /-- The premises of `Bridge.Correct` on the linearised units (lane C)
  besides `Bridge.ProgOk` (the bridge's checks beyond `Cfg.Ok`, which the
  pipeline's checks give: `progOk_of_pipeline`) and `Bridge.FuncSymsUnique`
  (the functions' symbols are distinct: `funcSymsUnique_of_pipeline`):
  `FreshAllocs'` (an `alloc` names slots with no live instance, in every
  execution from `m₀`). -/
  FreshAllocs : List Cfg.Unit → C.EnvSpec → C.Mem → Prop
  /-- `Cfg.Ok` (lane B's `Linearise.ok` gives it). -/
  CfgOk : Cfg.Unit → Prop
  /-- The flat memory maps the stack (`Bridge.InitRel`'s `stackMapped`,
  in the form `Select.correct` takes: `∀ x, FL.stackLo ≤ x → x < FL.top →
  (f₀ x).isSome`). -/
  StackMapped : Bridge.FlatLayout → Flat → Prop
  /-- `Mx` (lane D). -/
  σMx : Type
  mxLts : List X64.Mx.Unit → Bridge.FlatLayout → LTS σMx C.Event
  mxInit : Bridge.FlatLayout → Flat → σMx
  /-- `Mx.Ok` (lane D's `Select.ok_of_cfgOk` gives it). -/
  MxOk : X64.Mx.Unit → Prop
  /-- `Lower.correct` (lane A), from a startup memory whose static
  initialisers are defined, with the empty trace. -/
  lower_correct : ∀ (units : List (Opts × Ast.Program)) lcs E m₀,
    units.mapM (fun u => lower u.2) = .ok lcs → (∀ u ∈ units, Frontend.Typed1 u.2 ∧ Proof.Progress.Scoped1 u.2) →
    (srcOf units).WF → C.InitMem (srcOf units) m₀ → C.StartupOK (srcOf units) m₀ →
    Refines (lcLts lcs E) (lcInit m₀) (C.openLTS (srcOf units) E) (.wait [] m₀, [])
  /-- `Linearise.correct` (lane B), for well-formed units. -/
  linearise_correct : ∀ lcs E m₀, (∀ U ∈ lcs, Lc.Ok U) →
    Refines (cfgLts (lcs.map linearise) E) (cfgInit m₀) (lcLts lcs E) (lcInit m₀)
  /-- `Linearise.ok` (lane B3, `Proof/Linearise/Corresp.lean` on
  m3-laneB3): a well-formed `Lc` unit linearises to a `Cfg.Ok` unit. -/
  cfg_ok : ∀ q, Lc.Ok q → CfgOk (linearise q)
  /-- `Bridge.correct` (lane C, `Bridge.Correct`, m3-laneC4 with no gap
  premise): its premises are those of `Bridge.Correct`, among them
  `Bridge.ImageAreaOK` (the environment's image area, `C.EnvSpec.imageArea`,
  covers the memory the bridge owns under the layout:
  `imageAreaOK_of_footprint`, from the statements' footprint premise). -/
  bridge_correct : ∀ gs E FL m₀ f₀, FL.WF gs → InitRel gs FL m₀ f₀ → Bridge.ImageAreaOK gs E FL →
    Bridge.ProgOk gs → Bridge.FuncSymsUnique gs →
    FreshAllocs gs E m₀ → Refines (flatLts gs FL) (flatInit FL f₀) (cfgLts gs E) (cfgInit m₀)
  /-- The discharge of `FreshAllocs'`: lane B3's `Linearise.freshAllocs`
  (`Proof/Linearise/Fresh.lean` on m3-laneB3), for `Lc.Ok` units. -/
  fresh_allocs : ∀ (lcs : List Lc.Unit) E m₀, (∀ U ∈ lcs, Lc.Ok U) → FreshAllocs (lcs.map linearise) E m₀
  /-- `InitRel.stackMapped` (lane C2, `Bridge/Start.lean`). -/
  stack_mapped : ∀ gs FL m₀ f₀, InitRel gs FL m₀ f₀ → StackMapped FL f₀
  /-- `Select.correct` (lane D2, `Proof/Select/Correct.lean` on
  m3-laneD2). -/
  select_correct : ∀ gs FL f₀, (∀ g ∈ gs, CfgOk g ∧ X64.Select.ShapeExtra g) → FL.WF gs → StackMapped FL f₀ →
    Refines (mxLts (gs.map X64.select) FL) (mxInit FL f₀) (flatLts gs FL) (flatInit FL f₀)
  /-- `Select.ok_of_cfgOk` (lane D): selection of a `Cfg.Ok` unit with
  `ShapeExtra` is `Mx.Ok`. -/
  mx_ok : ∀ g, CfgOk g → X64.Select.ShapeExtra g → MxOk (X64.select g)
  /-- `Emit.correct` (lane E, `EmitCorrectStatement` of
  `Proof/Emit/Correct.lean` on m3-laneE3, with `F := ifaceOf units` and
  the premises `Mx.Ok` of the selected units and `IfaceMx` of the
  interface, which `iface_lower` gives; integration round 3): the
  loaded linked image of the emitted units refines `Mx` under the layout
  emission gives it. Instantiated by `emitCorrect_of_hyps`
  (`Proof/Emit/Assemble.lean`), with
  `mxLts := Mx.lts`, `mxInit := Mx.init`, `flatOf := Emit.flatOf`,
  `layout := Emit.layout` (the premise `FL.top = I.base.top` holds by
  `rfl`, `ctx_top`). Of lane E's `EmitHyps`, `RetNotExt` is
  `Open.ForeignRet`'s second half (OpenTests `callIn_ra_not_ext`), and
  the guard of at least a page is `Open.Boundary.guard`; `EmitGaps.retW`
  (a selected function's returns have its result's width) is
  `Proof.Emit.retW_of_progOk` of `progOk_of_pipeline`. -/
  emit_correct : ∀ (os : List Opts) (ms : List X64.Mx.Unit) (objs : List X64.Obj) (bases : List (List Nat))
    (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) (s₀ : MachineState),
    (∀ m ∈ ms, MxOk m) →
    (os.zip ms).mapM (fun p => X64.emit p.1 p.2 X64.spillAll) = .ok objs →
    os.length = ms.length → bases.length = objs.length →
    (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
    (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    Open.LinkLoaded L st F s₀ → Proof.Emit.IfaceMx os ms F →
    Refines (Open.lts (Open.image L st F)) (Open.init s₀) (mxLts ms (X64.Emit.layout L objs st)) (mxInit (X64.Emit.layout L objs st) (flatOf s₀))
  /-- **The interface against the selected units** (owed by lane A, from
  the lowering): `Proof.Emit.IfaceMx` of `ifaceOf units`. Its entries
  (`Open.entriesOf`: every function a unit defines, at its label, with
  its parameters' widths as passed, `Param.incoming`, and its result's)
  are the selected units' functions (`Lower.func` keeps the name, the
  parameters as slots `0, 1, …` with `styOf?` of their types, and
  `sigOf?` of the function type; linearisation and selection keep all
  three); and every external function a selected unit declares and no
  unit defines (`Lower.unit`'s `decls`, `sigOf?` of its type) is in
  `Open.extOf` with the declaration's widths (`abiSig` and `sigOf?` agree
  on the slice's types; every declaration has a prototype, intake's
  `Slice1.checkFunType`). Gives `EmitGaps.entry`, with the functions'
  placement, and `ExtIntercepted.direct`'s interface half. -/
  iface_lower : ∀ (units : List (Opts × Ast.Program)) lcs objs, Pipeline units lcs objs → (srcOf units).WF →
    Proof.Emit.IfaceMx (units.map (·.1)) ((lcs.map linearise).map X64.select) (ifaceOf units)
  /-- What `layout_wf` does not derive yet of `FlatLayout.WF` of the
  layout emission gives the linked image (`Proof.Emit.LayoutGaps`: the
  symbols' fields; `Proof/Emit/LayoutWF.lean`). -/
  layout_gaps : ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length → BasesAligned objs bases → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    Proof.Emit.LayoutGaps (units.map (·.1)) (lcs.map linearise) objs L st
  /-- **The units' symbols lie in the loaded image's footprint** (lane E,
  owed: `Open.footprint`; the stack part of `Owned` is proved,
  `imageAreaOK_of_footprint`). The units' functions lie in the `.text`
  hull and their defined objects in our pieces (the link's placement,
  as lane E's `LinkGaps.symsCovered`), a declared foreign object in the
  symbol table's extent (`objsFit`), a declared foreign function at a
  label of the `.text` hull. -/
  syms_in_footprint : ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    SymsInFootprint (lcs.map linearise) (X64.Emit.layout L objs st) L st (ifaceOf units)
  /-- `Bridge.init` (lane C, with lane E's `Emit.data`): a startup memory
  of the source related to the loaded image's flat memory. -/
  bridge_init : ∀ (units : List (Opts × Ast.Program)) lcs objs bases foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    ∃ m₀, C.InitMem (srcOf units) m₀ ∧ InitRel (lcs.map linearise) (X64.Emit.layout L objs st) m₀ (flatOf s₀)

/-- **Theorem 2 from the chain.** -/
theorem Chain.refines (c : Chain) : RefinesStatement := by
  intro E units bases foreign envRet L st s₀ ⟨objs, hc, hb, hbsa, hf, hl⟩ hwf hld hA
  have hbs := fun i o b h1 h2 => (hbsa i o b h1 h2).1
  have hal : BasesAligned objs bases := fun i o b h1 h2 => (hbsa i o b h1 h2).2
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hc
  obtain ⟨m₀, hm₀, hrel⟩ := c.bridge_init units lcs objs bases foreign envRet L st s₀ hp hb hf hl hwf hld
  rcases openInit_of_initMem hwf hm₀ with ⟨hok, hinit⟩ | ⟨-, hinit⟩
  · have hWF := layout_wf hp hb hbs hl hld (c.layout_gaps units lcs objs bases foreign envRet L st s₀ hp hb hal hf hl hwf hld)
    have hsel : ∀ g ∈ lcs.map linearise, c.CfgOk g ∧ X64.Select.ShapeExtra g := fun g hg =>
      ⟨by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg; exact c.cfg_ok q (hp.2.2.2.2.1 q hq),
        shapeExtra_of_pipeline hp g hg⟩
    have hmx : ∀ m ∈ (lcs.map linearise).map X64.select, c.MxOk m := fun m hm => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      exact c.mx_ok g (hsel g hg).1 (hsel g hg).2
    have hE := c.emit_correct _ _ objs bases foreign envRet L st (ifaceOf units) s₀ hmx (emit_of_pipeline hp).1
      (emit_of_pipeline hp).2 hb hbs hf hl hld (c.iface_lower units lcs objs hp hwf)
    refine ⟨_, hinit, ?_⟩
    exact hE.trans <| (c.select_correct _ _ _ hsel hWF (c.stack_mapped _ _ _ _ hrel)).trans <|
      (c.bridge_correct _ E _ _ _ hWF hrel
        (imageAreaOK_of_footprint hA (c.syms_in_footprint units lcs objs bases foreign envRet L st s₀ hp hb hf hl hwf hld)) (progOk_of_pipeline hp) (funcSymsUnique_of_pipeline hp hwf)
        (c.fresh_allocs lcs E m₀ hp.2.2.2.2.1)).trans <|
      (c.linearise_correct lcs E m₀ hp.2.2.2.2.1).trans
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
  intro E units bases foreign envRet L st s₀ hL hwf hld hA hin
  obtain ⟨c₀, hc₀, hr⟩ := c.refines E units bases foreign envRet L st s₀ hL hwf hld hA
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
  intro E units bases foreign envRet L st s₀ hL hwf hld hA hsafe
  obtain ⟨c₀, hc₀, hr⟩ := h E units bases foreign envRet L st s₀ hL hwf hld hA
  exact ⟨c₀, hc₀, refines_safe hr (hsafe c₀ hc₀)⟩

/-! ## Totality -/

/-- **Theorem 1 from the lanes' totality lemmas**: `Lower.total` (lane A,
with the lowering's invariant `Lc.Ok`), the facts the pipeline checks
after lowering (`Typed1`, `Scoped1`: the frontend's `WellTyped` is to
imply them), `Linearise.ok` (lane B, `Cfg.Ok`), `Select.ok` (lane D,
`Mx.Ok`) and `Emit.total` (lane E: `Emit.total' hspec`, from the asm
library's `CheckSpec`, owed upstream, kim-em/lean-verified-asm#14, and
`NamesOk'` of the selected unit under the unit's options, here `NamesOk`,
which the source and the tag give: `names_ok`, owed). The checks after
linearisation are owed too (`lin_checks`: `ShapeExtra` and `progExtra`
of the linearisation of a lowered unit, from the lowering). -/
theorem total_of_passes {Accepted : Ast.Program → Prop} {CfgOk : Cfg.Unit → Prop} {MxOk : X64.Mx.Unit → Prop}
    {NamesOk : Opts → X64.Mx.Unit → Prop}
    (lower_total : ∀ p, Accepted p → ∃ q, lower p = .ok q ∧ Lc.Ok q)
    (intake : ∀ p, Accepted p → Frontend.Typed1 p ∧ Proof.Progress.Scoped1 p)
    (linearise_ok : ∀ q, Lc.Ok q → CfgOk (linearise q))
    (lin_checks : ∀ p q, Accepted p → lower p = .ok q →
      X64.Select.ShapeExtra (linearise q) ∧ progExtra (linearise q) = true)
    (select_ok : ∀ g, CfgOk g → MxOk (X64.select g))
    (names_ok : ∀ o p q, o.TagOk → Accepted p → lower p = .ok q → NamesOk o (X64.select (linearise q)))
    (emit_total : ∀ o m, MxOk m → NamesOk o m → ∃ obj, X64.emit o m X64.spillAll = .ok obj) :
    TotalStatement Accepted := by
  intro o p ho hp
  obtain ⟨q, hq, hok⟩ := lower_total p hp
  obtain ⟨obj, hobj⟩ := emit_total o _ (select_ok _ (linearise_ok q hok)) (names_ok o p q ho hp hq)
  exact ⟨obj, compileUnit_ok.mpr ⟨q, hq, (intake p hp).1, (intake p hp).2, hok, (lin_checks p q hp hq).1,
    (lin_checks p q hp hq).2, hobj⟩⟩

end VerifiedCC.Main
