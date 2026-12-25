/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import Main.Iface
import VerifiedCC.Compile.X64
import VerifiedCC.Proof.Prune.Pipeline
import VerifiedCC.Bridge.TermLemmas
import VerifiedCC.Proof.Linearise.Corresp
import VerifiedCC.Proof.Lower.SymsUnique
import VerifiedCC.Proof.Lower.Final
import VerifiedCC.Proof.Lower.CommonsAt
import VerifiedCC.Proof.Emit.LayoutWF
import VerifiedCC.Proof.Iface.MxAt
import VerifiedCC.Proof.Emit.GlobalAlign
import VerifiedCC.Target.LinkCheck
import VerifiedCC.Proof.Emit.Gaps
import VerifiedCC.Proof.Iface.Mx
import VerifiedCC.Bridge.Main
import VerifiedCC.Bridge.Start
import VerifiedCC.Proof.Linearise.Correct
import VerifiedCC.Proof.Linearise.Fresh
import VerifiedCC.Proof.Select.Correct
import VerifiedCC.Proof.Destruct.Prepare
import VerifiedCC.Proof.Lower.LinChecks
import VerifiedCC.Proof.Ssa.Fresh
import VerifiedCC.Proof.Ssa.Preserve
import VerifiedCC.Proof.Opt.Middle
import VerifiedCC.Proof.Opt.Post
import VerifiedCC.Proof.Opt.Slots
import VerifiedCC.Proof.Opt.StartMem
import VerifiedCC.Proof.Opt.X64Schedule
import VerifiedCC.Proof.Opt.Schedule
import VerifiedCC.C.RetainedFacts
import VerifiedCC.Proof.Lower.VolFree
import VerifiedCC.Proof.Prune.Sim

/-!
# How the main theorems compose from the per-pass lemmas

docs/design/COMPILER-ARCH.md, section 4, *How they compose*, and
docs/design/OPT.md, section 2.1, *How a pass joins the chain*. With
`lcs` the lowered units, `os = units.map (·.1)` their options,
`ls = lcs.map linearise`, the middle end's units
`gs = lcs.map middle = (ls.map prune).map ssa`, the passes' outputs `rs`
(`Opt.run` at each unit's level) and the units after them
`gs₁ = rs.map prune = middles os lcs` (`middleAt`),
`ms = Select.selUnits (rulesOf os) gs₁` (unit `u` selected with the
optional rules and compare-and-branch mode of its options, `rulesOf`), the allocated, destructed
units `as = ms.map prepare`, the objects `objs` and the layout `FL`
emission gives the linked image (each `Mx.lts` with today's share of the
stack for the environment, `Mx.EnvStack.windows FL`):

```
Open.lts (image L st F)  ⊑  Mx.lts as FL         Emit.correct      (lane E: a RefinesBy up to
                                                 the ABI event relation, Abi.EvMatch)
Mx.lts as FL             ⊑  Mx.lts ms FL         Destruct.prepare_correct
                                                 (Destruct.correct, then Alloc.correct)
Mx.lts ms FL             ⊑  Cfg.flatLTS gs₁ FL   Select.correct_units (lane D)
Cfg.flatLTS gs₁ FL       ⊑  Cfg.lts gs₁ E        Bridge.correct    (lane C), FL.WF from layout_wf,
                                                 FL.prof.addrBound ≤ C.Mem.addrBound by
                                                 x86-64's profile (Nat.le_refl),
                                                 m₀ = pin units S L m, m from piece 1
                                                 (StartMemPiece); InitRel of m₀ from Bridge.init
                                                 (bridgeInit_of_pieces)
Cfg.lts gs₁ E            ⊑  Cfg.lts rs E         Prune.prune_refines
Cfg.lts rs E             ⊑  Cfg.lts gs E         Opt.run_refines   (its Sem.Refines conjunct)
Cfg.lts gs E             ⊑  Cfg.lts (ls.map prune) E  Ssa.correct
Cfg.lts (ls.map prune) E ⊑  Cfg.lts ls E         Prune.prune_refines
Cfg.lts ls E             ⊑  Lc.lts lcs E         Linearise.correct (lane B)
Lc.lts lcs E             ⊑  C.openLTS S E      Lower.correct (lane A, at srcAt:
                                                 chain_form_at)
```

The source `S` is the one the statements read, the units as the link
resolves them (`srcAt .x86_64_linux units foreign`), and `F` its
interface (`ifaceAt`), at which the startup memory and the interface
facts (`Chain.bridge_init`, `iface_lower`, `commEnv_lower`, `vols_in`)
are stated too. The commons' facts read the link's at most one strong
contribution of each name (`Proof.Iface.OneStrong`) and the commons'
storage of each common the source keeps (`CommonsStored`), which
`Chain.links` gives from the link (`Main/OneStrong.lean`).

The chain is generic in the schedule: no proof of it reads the passes,
only their contract (`Opt.Pass.Correct`) and the checks the compiler
makes of their output (`ShapeExtra`, `progExtra`), through `Opt.run_refines`,
`Opt.pre_middleAt` and the headers the passes keep (`middleAt_unit`,
`postFunc_name`, `heads_middles`, `Proof/Opt/Post.lean`).

The source's initial states are `ImageStart`'s
(`VerifiedCCSpec/Correctness.lean`): `(.wait [] m₀, [])` (the empty
trace) for `m₀ = pin units S L m`, a startup memory `m` of
the source (`C.InitMem`) that matches the loaded image (`ImageMem`: the
environment's objects hold the loaded bytes; piece 1, `StartMemPiece`,
gives one, and `bridgeInit_of_pieces` reads `ImageMem` from its
`StartShape`) with the image's placement of its blocks recorded (`pin`), if `m₀`'s static
initialisers are defined (`C.StartupOK` of `m₀`), and undefined behaviour
from startup otherwise, which permits every behaviour
(`refinesBy_of_ub`). Under `C.StartupOK` of `m₀`, `Bridge.init` relates
`m₀` to the loaded image (`bridgeInit_of_pieces`).

The compiler's checks between passes (`Compile.checkLowered`,
`Compile.checkLinearised`) give the premises the lanes' lemmas take:
`Typed` and `Scoped` of each unit (`Lower.correct`, `C.progress`),
`Lc.Ok` of each lowered unit (`Linearise.correct`, `Linearise.ok`),
`ShapeExtra` and `progExtra` of each unit after the passes
(`shapeExtra_of_pipeline`, `progOk_of_pipeline`).
SSA construction's (`Ssa.correct`) are `Cfg.Ok` of each pruned
linearised unit and its blocks' distinct parameters (`Linearise.noParams`,
`Prune.prune_ok`, `Opt.noParams_prune`); the prunes' refinement has no
premise. The passes'
(`Opt.run_refines`) are `Opt.Pre` of each of the middle end's units
(`pre_passInputs`: `Proof.Opt.pre_middle` from `Lc.Ok` and `progExtra`'s
slot sizes through the headers), `Cfg.SsaInt` of each of them
(`ssaInt_passInputs`: `Proof.Opt.ssaInt_middle`, from `Lc.Ok`) and the startup facts `Opt.Start`
(`start_of_initRel`, from `InitRel` and `C.InitMem`). The
bridge's premises (`Bridge.Correct`, lane C), on the units after the
passes, are `Bridge.ProgOk`
(`progOk_of_pipeline`: `Pre.ok` and `progExtra`), `FuncSymsUnique`
(`funcSymsUnique_at`, through the headers), `FreshAllocs'`
(`Proof.Opt.freshAllocs_of_slotDisc`, from `Pre.slots`), `ImageAreaOK`
(`imageAreaOK_of_footprint`), `FL.WF` (`layout_wf`) and `InitRel`.
Selection's premises (`Select.correct_units`, lane D2) are `Cfg.Ok` of each
unit after the passes (`Pre.ok`, `pre_middles`), `ShapeExtra` (`shapeExtra_of_pipeline`),
`FL.WF` and the stack mapped in the initial flat memory
(`InitRel.stackMapped`); the allocator's (`Proof.Alloc.correct`) are
none, SSA destruction's (`Proof.Destruct.correct`) `Mx.Ok` of each
allocated unit (`Alloc.unit_ok`); emission's (lane E, `Proof.Emit.emitCorrect`)
are `Mx.Ok` of each allocated unit (`Select.ok_of_cfgOk`, kept by
allocation and destruction, `Destruct.prepare_ok`) and the
interface (`iface_lower`, and `commEnv_lower` for the commons).

**Totality is generic in the schedule too** (docs/design/OPT.md,
section 2.4). `total_of_passes`, `Main/Total.lean` and `Main/Links.lean`
read the units after the passes, `middleAt o q` (`Links.mOf`), through
the contract only: `Pre` of them (`Opt.run_pre`, `Opt.pre_middleAt`;
`pre_middle_of_checks` for its input), emission's body-dependent facts
over the references, which no pass adds to (`Opt.run_refs`,
`Opt.refs_middleAt`; `Proof.Emit.post_good`), the checks after the
middle end through x86-64's `Opt.X64Keeps` (`Opt.middleAt_x64`), and
placeability of every emitted unit (`Placeable.emitUnit_placeable'`).

The intermediate semantics are fixed (`Lc.lts`, `Cfg.lts`, `Cfg.flatLTS`,
`Mx.lts`) and every lane's top-level lemma is a theorem, except the
startup memory and its bridge relation (`Bridge.init` for a loaded linked
image), the one field of the structure `Chain` (`bridge_init`). The
theorems' statements (`VerifiedCCSpec/Correctness.lean`) are proved from any
`Chain` (`Chain.refines`, `Chain.noStuck`), and totality from the lanes'
totality lemmas (`total_of_passes`). `Main/Start.lean` splits
`bridge_init` in three pieces and proves it from them. Source progress is
`C.progress` (lane A), which, at `srcAt` (`Proof.Lower.unitsAt_srcAt`), for
the open semantics with the trace (`ProgressUnits`, `Main.progressUnits`), discharges
`ProgressStatement` (`ProgressStatement.of_units`). None of this is in the trusted base:
it is proofs, from hypotheses.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-! ## The pipeline of a list of units -/

/-- The units `units` lower to `lcs`, pass the checks after lowering
(`Typed`, `Scoped`, `Lc.Ok`) and after the middle end and the passes of
each unit's level (`ShapeExtra`, `progExtra` of `middles`), and emission
of the allocated selected outputs after the passes gives `objs`: what
`compileBare` does (`compileUnit`, the outcome counts dropped), pass by
pass, for any schedule. -/
def Pipeline (units : List (Opts × Ast.Program)) (lcs : List Lc.Unit) (objs : List X64.Obj) : Prop :=
  units.mapM (fun u => lower u.2) = .ok lcs ∧
    (units.zip lcs).mapM (fun p => X64.emit p.1.1 (X64.prepare (X64.selectFor p.1.1 (middleAt p.1.1 p.2))) X64.place) = .ok objs ∧
    units.length = lcs.length ∧
    (∀ u ∈ units, Frontend.Typed u.2 ∧ Proof.Progress.Scoped u.2) ∧
    (∀ U ∈ lcs, Lc.Ok U ∧ U.DynScoped) ∧
    ∀ g ∈ middles (units.map (·.1)) lcs, X64.Select.ShapeExtra g ∧ progExtra g = true

/-- The optional rules and the compare-and-branch mode unit `u` of a link
with options `os` is selected with: `X64.rulesFor` and `X64.cmpBrFor` of
its options (`X64.selectFor`). -/
def rulesOf (os : List Opts) (u : Nat) : List X64.Rules.Rule × Bool :=
  (X64.rulesFor (Proof.Emit.optsOf os u), X64.cmpBrFor (Proof.Emit.optsOf os u))

/-- The selected units of a link, unit `u` selected with `rulesOf os u`:
what `X64.selectFor` of each unit's options gives. -/
theorem zip_selUnits (us : List (Opts × Ast.Program)) (ls : List Lc.Unit) :
    (us.map (·.1)).zip ((X64.Select.selUnits (rulesOf (us.map (·.1))) (middles (us.map (·.1)) ls)).map X64.prepare) =
      (us.zip ls).map (fun p => (p.1.1, X64.prepare (X64.selectFor p.1.1 (middleAt p.1.1 p.2)))) := by
  apply List.ext_getElem
  · simp [X64.Select.selUnits]
  · intro n h₁ h₂
    have hn : n < us.length := by simp at h₂; omega
    simp [X64.Select.selUnits, rulesOf, Proof.Emit.optsOf, X64.selectFor, middles, optsAt,
      List.getElem?_eq_getElem hn]

theorem map_middle (lcs : List Lc.Unit) : lcs.map middle = ((lcs.map linearise).map Cfg.prune).map ssa := by
  simp [middle, List.map_map, Function.comp_def]

theorem funcIn_middle (lcs : List Lc.Unit) (u : Nat) (sym : String) :
    Cfg.funcIn (lcs.map middle) u sym = (Lc.funcIn lcs u sym).map middleFunc := by
  rw [map_middle, Proof.Ssa.funcIn_ssa, Proof.Prune.funcIn_prune, Linearise.funcIn_linearise, Option.map_map,
    Option.map_map]; rfl

theorem pipeline_of_compile :
    ∀ {units : List (Opts × Ast.Program)} {objs : List X64.Obj},
      units.mapM (fun u => compileBare u.1 u.2) = .ok objs → ∃ lcs, Pipeline units lcs objs
  | [], objs, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h; cases h
    exact ⟨[], rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
  | u :: us, objs, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hu : compileBare u.1 u.2 with
    | error e => rw [hu] at h; cases h
    | ok obj =>
      rw [hu] at h
      cases hus : us.mapM (fun u => compileBare u.1 u.2) with
      | error e => rw [hus] at h; cases h
      | ok objs' =>
        rw [hus] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨lc, hlc, ht, hs, hok, hsh, hpx, hem⟩ := compileBare_ok.mp hu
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
          · exact ⟨hok, Proof.Lower.lower_dynScoped hlc⟩
          · exact h₅ V hV
        · intro V hV
          rw [List.map_cons, middles_cons] at hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact ⟨hsh, hpx⟩
          · exact h₆ V hV

/-! ## The compiler the statements are about -/

/-- `LinkedFrom` of the compiler's own output (`X64.Obj`, with the frames
and tag that the proofs read): the units compile by `compileBare`
(`compileUnit`, the middle end's outcome counts dropped). The
statements' premise `LinkedFrom compileObj` gives it
(`linkedFromObj_of`). -/
def LinkedFromObj (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (commons : List (_root_.Label × Nat))
    (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked) (prof : Link.Profile) : Prop :=
  ∃ objs : List X64.Obj, units.mapM (fun u => compileBare u.1 u.2) = .ok objs ∧ bases.length = objs.length ∧
    (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0) ∧
    (∀ c ∈ foreign, c.foreign = true) ∧
    Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L

theorem mapM_map_ok {α β γ ε : Type} {f : α → Except ε β} {g : β → γ} :
    ∀ {l : List α} {cs : List γ}, l.mapM (fun a => (f a).map g) = .ok cs → ∃ bs, l.mapM f = .ok bs ∧ cs = bs.map g
  | [], cs, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h; cases h; exact ⟨[], rfl, rfl⟩
  | a :: l, cs, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok b =>
      rw [hf] at h
      cases hl : l.mapM (fun a => (f a).map g) with
      | error e => rw [hl] at h; cases h
      | ok cs' =>
        rw [hl] at h
        cases h
        obtain ⟨bs, hbs, rfl⟩ := mapM_map_ok hl
        refine ⟨b :: bs, ?_, rfl⟩
        rw [List.mapM_cons, hf, hbs]; rfl

/-- `compileObj` of a list of units is `compileBare`'s objects, the
compiler-side fields forgotten (`compileObj_bare`). -/
theorem mapM_compileObj (units : List (Opts × Ast.Program)) :
    units.mapM (fun u => compileObj u.1 u.2) = units.mapM (fun u => (compileBare u.1 u.2).map X64.Obj.toObject) := by
  congr 1; funext u; exact compileObj_bare u.1 u.2

/-- **The statements' premise for `compileObj`** gives the compiler-side
one: the objects are `compileBare`'s, with their frames. -/
theorem linkedFromObj_of {units : List (Opts × Ast.Program)} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    (h : LinkedFrom compileObj units bases commons foreign envRet L prof) :
    LinkedFromObj units bases commons foreign envRet L prof := by
  obtain ⟨objs', hc, hb, hbsa, hf, hl⟩ := h
  obtain ⟨objs, hc', rfl⟩ := mapM_map_ok (f := fun u : Opts × Ast.Program => compileBare u.1 u.2)
    (g := X64.Obj.toObject) (mapM_compileObj units ▸ hc)
  refine ⟨objs, hc', by simpa using hb, fun i o b h1 h2 => hbsa i o.toObject b (by simp [h1]) h2, hf, ?_⟩
  rw [← hl, List.zip_map_left, List.map_map]
  rfl

/-- `ShapeExtra` of the units after the passes, from the pipeline's check
(`Compile.checkLinearised`). -/
theorem shapeExtra_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : ∀ g ∈ middles (units.map (·.1)) lcs, X64.Select.ShapeExtra g :=
  fun g hg => (hp.2.2.2.2.2 g hg).1

/-- **`Pre` of the passes' input** (`Proof.Opt.pre_middle`): `Lc.Ok` of the
lowered unit, and positive slot sizes, which the check after the passes
(`progExtra`) gives through the headers the passes keep. -/
theorem pre_middle_of_checks {o : Opts} {U : Lc.Unit} (hok : Lc.Ok U)
    (hx : progExtra (middleAt o U) = true) : Proof.Opt.Pre (middle U) := by
  refine Proof.Opt.pre_middle hok fun fn hfn d hd => ?_
  rw [middle_eq] at hfn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  simp only [progExtra, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  rw [middleFunc_slots] at hd
  exact ((hx _ (mem_middleAt_of hf)).1 d (by rw [postFunc_slots]; exact hd)).1

/-- `Pre` of the passes' input of a pipeline's unit (`pre_middle_of_checks`). -/
theorem pre_middle_of {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {u : Nat} {U : Lc.Unit} (hU : lcs[u]? = some U) : Proof.Opt.Pre (middle U) :=
  by
    have hm := List.mem_of_getElem? (middles_get (os := units.map (·.1)) hU)
    have hx := (hp.2.2.2.2.2 _ hm).2
    exact pre_middle_of_checks (hp.2.2.2.2.1 U (List.mem_of_getElem? hU)).1 hx

/-- `Pre` of the passes' inputs of a pipeline (`passInputs`). -/
theorem pre_passInputs {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : ∀ p ∈ passInputs (units.map (·.1)) lcs, Proof.Opt.Pre p.2 := by
  intro p hp'
  obtain ⟨u, U, hU, rfl⟩ := mem_passInputs hp'
  exact pre_middle_of hp hU

/-- `Cfg.SsaInt` of the passes' inputs of a pipeline (`passInputs`). -/
theorem ssaInt_passInputs {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : ∀ p ∈ passInputs (units.map (·.1)) lcs, Cfg.SsaInt p.2 := by
  intro p hp'
  obtain ⟨u, U, hU, rfl⟩ := mem_passInputs hp'
  exact Proof.Opt.ssaInt_middle (hp.2.2.2.2.1 U (List.mem_of_getElem? hU)).1

/-- `Pre` of the units after the passes (`Proof.Opt.pre_middleAt`). -/
theorem pre_middles {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : ∀ g ∈ middles (units.map (·.1)) lcs, Proof.Opt.Pre g := by
  intro g hg
  obtain ⟨u, U, hU, rfl⟩ := mem_middles hg
  exact Proof.Opt.pre_middleAt _ (pre_middle_of hp hU)

/-- A function of a unit with `ShapeExtra` has no dynamic allocation
form of milestone 9 (`Bridge.ProgOk.static`): `FuncExtra.dyns`, and
`instExtra` and `termExtra` refuse the allocations and a nonempty
`first`. -/
theorem static_of_funcExtra {fn : Cfg.Func} (h : X64.Select.FuncExtra fn) : Bridge.StaticFn fn := by
  refine ⟨h.dyns, fun l blk hb => ⟨fun i hi => ?_, ?_⟩⟩
  · have hx := h.insts (l, blk) hb i hi
    cases i with
    | op i | alloc | free => trivial
    | dynAlloc | alloca => simp [X64.Select.instExtra] at hx
  · have hx := h.terms (l, blk) hb
    cases ht : blk.term <;> simp_all [X64.Select.termExtra, Bridge.StaticTerm]

/-- Units with `ShapeExtra` have no dynamic allocation form
(`static_of_funcExtra`). -/
theorem staticProg_of_shapeExtra {gs : List Cfg.Unit} (hs : ∀ g ∈ gs, X64.Select.ShapeExtra g) :
    Bridge.StaticProg gs := by
  intro u fn hf
  obtain ⟨g, hg, hfn⟩ := Bridge.TermStep.mem_funcsOf hf
  exact static_of_funcExtra ((hs g hg).funcs fn hfn)

/-- **A lowered variadic function's offsets are its parameters'**
(`IR.fvaFixed`, `Bridge.ProgOk.vaFix`): Lower's `vaOf` is `C.vaFixed`
over the named parameters' received types from `(0, vaGpEnd, 0)`, an
enumerated one at its compatible integer type (`C.vaTy`), each of the
class of the parameter's lowered IR type (`Slice.checkFunction`: the
received type is the declared one up to typedef names, or of its
floating type, `Proof.Lower.vaClass_vaTy_incoming`). -/
theorem func_vaFix {P : Ast.Program} {f : Ast.FunctionDecl} {b : Ast.FunctionBody} {fl vo : Bool} {fn : Lc.Func}
    (hf : Lower.func Target.x86_64_linux P.view f b fl = .ok fn)
    (htf : Frontend.Typed.func Target.x86_64_linux P f b fl false vo = true)
    (hinc : ∀ q ∈ b.params.toList, q.incoming.ty.erase = q.var.type.ty.erase ∧
      (fl = true → Frontend.Slice.QualType.flt? q.incoming = Frontend.Slice.QualType.flt? q.var.type)) :
    ∀ v, fn.va = some v → v = fvaFixed fn.params := by
  intro v hv
  -- `funcMem` records no variadic entry.
  cases hm : C.retInMem Target.x86_64_linux P.composites P.enums f.type.ret.ty
  rotate_left
  · rw [Proof.Lower.func_eq_mem hm] at hf
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hva, -⟩ := Proof.Lower.funcMem_inv hf
    rw [hva] at hv; cases hv
  have h := Proof.Lower.func_va hf
  rw [hv] at h
  unfold Lower.vaOf at h
  split at h
  · split at h
    · rename_i r hr
      cases h
      have hpsl := (Proof.Lower.SF.typedFunc_facts htf).2.2.2
      have hlen := Proof.Lower.SF.params_length hf
      refine Proof.Lower.vaFixed_fvaFix (Proof.Lower.SF.pw_of_index (by simp [hlen]) fun i c t hc ht => ?_) hr
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hc ht
      obtain ⟨q, hq, rfl⟩ := hc
      obtain ⟨⟨j, t'⟩, hj, rfl⟩ := ht
      obtain ⟨t₀, ht₀, hst⟩ := Proof.Lower.SF.func_param hf hq
      rw [hj] at ht₀; cases ht₀
      have hmem := List.mem_of_getElem? hq
      exact Proof.Lower.vaClass_vaTy_incoming (hinc q hmem).1 (hinc q hmem).2 (hpsl q hmem) hst
    · cases h
  · cases h

/-- **A lowered unit's variadic functions' offsets are their
parameters'** (`func_vaFix`, with `Typed` and `Slice.checkFunction` of
the unit `lower` accepts). -/
theorem vaFix_of_lower {p : Ast.Program} {U : Lc.Unit} (h : lower p = .ok U) :
    ∀ fn ∈ U.funcs, ∀ v, fn.va = some v → v = fvaFixed fn.params := by
  intro fn hfn
  obtain ⟨hsrc, ht, hunit⟩ := Proof.Lower.lower_ok h
  have hc := (Proof.Lower.SliceCheck.isEmpty_append.1 (Proof.Lower.SliceCheck.isEmpty_append.1 hsrc).1).1
  obtain ⟨f, hf, b, hb, hfb⟩ := Proof.Iface.funcsOf_mem_right (Proof.Lower.unit_funcs hunit) fn hfn
  have htf : Frontend.Typed.func Target.x86_64_linux p f b true false true = true := by
    have := ht.funcs f hf; rw [hb] at this; exact this
  exact func_vaFix hfb htf fun q hq =>
    have hcf := Proof.Lower.SliceCheck.check_functionAt hc hf (by simp [hb])
    ⟨Proof.Lower.SliceCheck.checkFunction_paramsErase hb hcf q hq,
      (Proof.Lower.SliceCheck.checkFunction_paramsAt hb hcf q hq).2.2⟩

/-- The units of a pipeline after the passes keep the lowering's
variadic offsets and parameters (`vaFix_of_lower`; the passes keep
`Cfg.Func.va` and `Cfg.Func.params`, `Proof.Opt.postFunc_va`,
`Proof.Opt.postFunc_params`). -/
theorem vaFix_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) :
    ∀ u fn, (u, fn) ∈ Bridge.funcsOf (middles (units.map (·.1)) lcs) → ∀ v, fn.va = some v → v = fvaFixed fn.params := by
  intro u fn hf
  obtain ⟨g, hg, hfn⟩ := Bridge.TermStep.mem_funcsOf hf
  obtain ⟨u', U, hU, rfl⟩ := mem_middles hg
  obtain ⟨fn₀, hfn₀, rfl⟩ := mem_middleAt_funcs.1 hfn
  rw [postFunc_va, postFunc_params]
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  obtain ⟨P, -, hlow⟩ := Proof.Iface.lower_get_right hl hU
  exact vaFix_of_lower hlow fn₀ hfn₀

/-- **A lowered unit's slots have no volatile bit**: slot `i` of a
function has the type of the function's object `i` (`SF.func_slot`),
a parameter or local of a definition of a unit in the slice, so `Good`
(`VolFree.def_vars_good`: `Slice.checkLocal`, and `checkComps`'
`compFunction` and `checkCompObj`), and so with no volatile bit
(`VolFree.noVolTy_good`), whatever unit's tables it is read with. -/
theorem slotNoVol_of_lower {p : Ast.Program} {U : Lc.Unit} (h : lower p = .ok U) :
    ∀ fn ∈ U.funcs, ∀ u : Nat, ∀ d ∈ fn.slots, IR.NoVolTy (fn.tables.declTy u d.type) := by
  intro fn hfn u d hd
  obtain ⟨hsrc, -, hunit⟩ := Proof.Lower.lower_ok h
  have hc := (Proof.Lower.SliceCheck.isEmpty_append.1 (Proof.Lower.SliceCheck.isEmpty_append.1 hsrc).1).1
  obtain ⟨f, hf, b, hb, hfb⟩ := Proof.Iface.funcsOf_mem_right (Proof.Lower.unit_funcs hunit) fn hfn
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
  have hlt : i < (Proof.Lower.funcVars b).length := by
    rw [← Proof.Lower.SF.slots_length hfb]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨d', hd', -, -, -, -, hty⟩ := Proof.Lower.SF.func_slot hfb (List.getElem?_eq_getElem hlt)
  rw [hi] at hd'; cases hd'
  have hg := Proof.Lower.VolFree.def_vars_good hc hf hb _ (List.getElem_mem hlt)
  rw [Proof.Lower.func_tables hfb, hty]
  exact fun n j k => Proof.Lower.VolFree.noVolTy_good hg _ _ _ n j k

/-- The units of a pipeline after the passes keep the lowering's slots
and tables, so their slots have no volatile bit (`slotNoVol_of_lower`;
`Proof.Opt.postFunc_slots`, `Proof.Opt.postFunc_tables`): the proof of
`Bridge.ProgOk.slotNoVol`, not a check the compiler runs. -/
theorem slotNoVol_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) :
    ∀ u fn, (u, fn) ∈ Bridge.funcsOf (middles (units.map (·.1)) lcs) → ∀ d ∈ fn.slots,
      IR.NoVolTy (fn.tables.declTy u d.type) := by
  intro u fn hf
  obtain ⟨g, hg, hfn⟩ := Bridge.TermStep.mem_funcsOf hf
  obtain ⟨u', U, hU, rfl⟩ := mem_middles hg
  obtain ⟨fn₀, hfn₀, rfl⟩ := mem_middleAt_funcs.1 hfn
  rw [postFunc_slots, postFunc_tables]
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  obtain ⟨P, -, hlow⟩ := Proof.Iface.lower_get_right hl hU
  exact slotNoVol_of_lower hlow fn₀ hfn₀ u

/-- **`Bridge.ProgOk` of checked units**: `Cfg.Ok`, `progExtra`, no
dynamic allocation form (`Bridge.StaticProg`, milestone 9's interim), no
slot with a volatile bit (`Bridge.ProgOk.slotNoVol`), and the variadic
functions' offsets their parameters' (`Bridge.ProgOk.vaFix`). -/
theorem progOk_of_checks {gs : List Cfg.Unit} (hok : ∀ g ∈ gs, Cfg.Ok g) (hx : ∀ g ∈ gs, progExtra g = true)
    (hs : Bridge.StaticProg gs)
    (hsv : ∀ u fn, (u, fn) ∈ Bridge.funcsOf gs → ∀ d ∈ fn.slots, IR.NoVolTy (fn.tables.declTy u d.type))
    (hvf : ∀ u fn, (u, fn) ∈ Bridge.funcsOf gs → ∀ v, fn.va = some v → v = fvaFixed fn.params) :
    Bridge.ProgOk gs := by
  have key : ∀ u fn, (u, fn) ∈ Bridge.funcsOf gs →
      (∀ d ∈ fn.slots, 0 < d.size ∧ 0 < d.align ∧ 16 % d.align = 0) ∧ ∀ lb ∈ fn.blocks, (∀ i ∈ lb.2.body, callTypedB i = true) ∧
        retTypedB fn lb.2.term = true := by
    intro u fn hf
    obtain ⟨g, hg, hfn⟩ := Bridge.TermStep.mem_funcsOf hf
    have h := List.all_eq_true.mp (hx g hg) fn hfn
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun lb hlb => h.2 lb hlb⟩
  refine ⟨hok, fun u fn hf d hd => ((key u fn hf).1 d hd).1, ?_, ?_, hs, hsv, hvf⟩
  · intro u fn hf l blk hb i hi
    exact Proof.Opt.callTyped_of (((key u fn hf).2 (l, blk) hb).1 i hi)
  · intro u fn hf l blk hb
    exact Proof.Opt.retTyped_of ((key u fn hf).2 (l, blk) hb).2

/-- **`prog_ok`**: the units of a pipeline after the passes are
`Bridge.ProgOk` (`Cfg.Ok` is `Pre.ok`; call and return typing and slot
sizes the pipeline's `progExtra`; no dynamic allocation form, `ProgOk.static`, its
`ShapeExtra`, `staticProg_of_shapeExtra`; no slot with a volatile bit,
`ProgOk.slotNoVol`, `slotNoVol_of_pipeline`; the variadic functions'
offsets their parameters', `ProgOk.vaFix`, `vaFix_of_pipeline`). -/
theorem progOk_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) : Bridge.ProgOk (middles (units.map (·.1)) lcs) :=
  progOk_of_checks (fun g hg => (pre_middles hp g hg).ok) (fun g hg => (hp.2.2.2.2.2 g hg).2)
    (staticProg_of_shapeExtra (shapeExtra_of_pipeline hp)) (slotNoVol_of_pipeline hp) (vaFix_of_pipeline hp)

/-- The emission of a pipeline in the form of lane E's
`EmitCorrectStatement` (`Proof/Emit/Correct.lean`, m3-laneE): the units'
options, zipped with the allocated selected units after the passes
(`middles`),
each selected with the rules and mode of its options (`rulesOf`). -/
theorem emit_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) :
    ((units.map (·.1)).zip ((X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map X64.prepare)).mapM
        (fun p => X64.emit p.1 p.2 X64.place) = .ok objs ∧
      (units.map (·.1)).length =
        ((X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map X64.prepare).length := by
  obtain ⟨-, he, hl, -⟩ := hp
  refine ⟨?_, by simp [X64.Select.selUnits, hl]⟩
  rw [zip_selUnits, List.mapM_map]
  simp only [Function.comp_def]
  exact he

/-- **What the emission proofs read of the link** (`Proof.Emit.LinkOut`)
of the pipeline's objects with foreign components, from `Link.linkWith`
with any common bases: the emitted units' definition rows are nonweak
(`Proof.Emit.oursStrong_compsOf`). -/
theorem linkOut_of_pipeline {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    {bases : List (List Nat)} {commons : List (_root_.Label × Nat)} {foreign : List Link.Component}
    {envRet : _root_.Label} {L : Link.Linked} (hp : Pipeline units lcs objs) (hf : ∀ c ∈ foreign, c.foreign = true)
    (hl : Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L) :
    Proof.Emit.LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L :=
  Proof.Emit.linkOut_of_linkWith hl (Proof.Emit.oursStrong_compsOf (emit_of_pipeline hp).1 (emit_of_pipeline hp).2 hf)

/-- **The functions' symbols of the units after the passes are distinct**
(`Bridge.FuncSymsUnique`), from the well-formedness of the source the
link resolves (`srcAt`, `C.Linked.WF.oneDef`): its units' function definitions are
the units' (the commons' rewrites change only globals,
`Proof.Lower.defSyms_srcAt`). -/
theorem funcSymsUnique_at {units : List (Opts × Ast.Program)} {foreign : List Link.Component} {lcs objs}
    (hp : Pipeline units lcs objs) (hwf : (srcAt .x86_64_linux units foreign).WF) :
    Bridge.FuncSymsUnique (middles (units.map (·.1)) lcs) := by
  have h : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  refine funcSymsUnique_middles ?_
  unfold Bridge.FuncSymsUnique
  rw [Proof.Lower.flatMap_funcsOf_map, Proof.Lower.funcSyms_lower (Proof.Lower.forall₂_of_mapM h) 0,
    ← Proof.Lower.defSyms_srcAt units foreign]
  exact Proof.Lower.defSyms_nodup hwf

/-- **`layout_wf`**: the layout emission gives the linked image is well
formed for the units after the passes (`middles`), under `Proof.Emit.LayoutGaps`
(`Proof.Emit.layout_wf_of_gaps`). -/
theorem layout_wf {units : List (Opts × Ast.Program)} {lcs objs} {bases : List (List Nat)}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {s₀ : MachineState} (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hL : Proof.Emit.LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L)
    (hld : Open.LinkLoaded L st F s₀ prof)
    (G : Proof.Emit.LayoutGaps (units.map (·.1)) (middles (units.map (·.1)) lcs) objs L st F) :
    (X64.Emit.layout L objs st F).WF (middles (units.map (·.1)) lcs) :=
  Proof.Emit.layout_wf_of_gaps (emit_of_pipeline hp).1 (emit_of_pipeline hp).2 hb hbs hL hld
    (fun g hg => (pre_middles hp g hg).ok) (fun g hg => (hp.2.2.2.2.2 g hg).2)
    (fun u f hf => (staticProg_of_shapeExtra (shapeExtra_of_pipeline hp) u f hf).headerSize .x86_64) G

/-- The bytes `Bridge.ImageAreaOK` asks the image's area to cover lie in
the loaded image's footprint, for either profile: the bytes the flat
machine owns (`Cfg.Owned`: the 16 bytes below the stack, the units'
initialised objects, and their functions' entry addresses), and every
placed symbol's modelled extent (`Bridge.InSym`, a function's of size
one; it includes the foreign objects the units declare, outside
`Owned`). For the linked layout none lies in the stack above
the margin (`Bridge.FlatLayout.WF.sym`), the stack term a shared
object's footprint leaves out. -/
def SymsInFootprint (gs : List Cfg.Unit) (FL : Bridge.FlatLayout) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) : Prop :=
  ∀ x, Cfg.Owned gs FL x ∨ Bridge.InSym gs FL x → Open.footprint L st F x

/-- **`Bridge.ImageAreaOK` from the statements' premise** that the
environment's image area covers the loaded image's footprint
(`SymsInFootprint`). -/
theorem imageAreaOK_of_footprint {gs : List Cfg.Unit} {E : C.EnvSpec} {L : Link.Linked} {st : Link.Linked.Stack}
    {F : Open.Iface} {objs : List X64.Obj} (hA : ∀ x, Open.footprint L st F x → E.imageArea x)
    (hs : SymsInFootprint gs (X64.Emit.layout L objs st F) L st F) : Bridge.ImageAreaOK gs E (X64.Emit.layout L objs st F) :=
  fun x hx => hA x (hs x hx)

/-! ## Initial states -/

/-- A refinement into a state that is undefined behaviour holds, through
any event relation: every behaviour extends the empty trace, after which
the source is undefined. -/
theorem refinesBy_of_ub {σ τ α ε : Type} {EM : α → List ε → Prop} {T : LTS τ α} {S : LTS σ ε} {t : τ} {s : σ}
    (hs : S.ub s) : RefinesBy EM T t S s := by
  intro bt _
  refine ⟨.ub [], .ub (.refl s) hs, .inr (.inl ⟨[], .inl rfl, [], [], ?_, .nil, List.nil_prefix⟩)⟩
  cases bt <;> first | exact List.nil_prefix | rfl

/-- The startup memory `m₀` gives an initial state of the source: with the
environment in control and the empty trace if its static initialisers are
defined, undefined behaviour otherwise. -/
theorem openInit_of_initMem {S : C.Linked} {m₀ : C.Mem} (hwf : S.WF) (hm₀ : C.InitMem S m₀) :
    (C.StartupOK S m₀ ∧ C.openInit S (.wait [] m₀, [])) ∨ (¬ C.StartupOK S m₀ ∧ C.openInit S (.wrong, [])) := by
  by_cases h : C.StartupOK S m₀
  · exact .inl ⟨h, hwf, rfl, m₀, hm₀, .inl ⟨h, rfl⟩⟩
  · exact .inr ⟨h, hwf, rfl, m₀, hm₀, .inr ⟨h, rfl⟩⟩

/-- As `openInit_of_initMem`, for a startup memory matching the image
(`ImageStart`), whose initial state records the image's placement
(`pin`). -/
theorem imageStart_of_initMem {units : List (Opts × Ast.Program)} {S : C.Linked} {L : Link.Linked} {s₀ : MachineState}
    {m₀ : C.Mem} (hwf : S.WF) (hm₀ : C.InitMem S m₀) (hi : ImageMem units S L s₀ m₀) :
    (C.StartupOK S (pin units S L m₀) ∧
        ImageStart units S L s₀ (.wait [] (pin units S L m₀), [])) ∨
      (¬ C.StartupOK S (pin units S L m₀) ∧ ImageStart units S L s₀ (.wrong, [])) := by
  by_cases h : C.StartupOK S (pin units S L m₀)
  · exact .inl ⟨h, hwf, rfl, m₀, hm₀, hi, .inl ⟨h, rfl⟩⟩
  · exact .inr ⟨h, hwf, rfl, m₀, hm₀, hi, .inr ⟨h, rfl⟩⟩

/-- **The initial states as the per-pass lemmas take them**: undefined
behaviour from startup, or the environment in control of a startup
memory up to recorded placement facts (`Proof.Progress.InitMemUpTo`,
which the pinned memory of `ImageStart` is once its placement facts are
known to be consistent), with the empty trace. -/
def StartState (S : C.Linked) (c : C.State × List C.Event) : Prop :=
  c = (.wrong, []) ∨ ∃ m, Proof.Progress.InitMemUpTo S m ∧ c = (.wait [] m, [])

/-- The pinned startup memory is one up to recorded placement facts when
some placement respects them. -/
theorem initMemUpTo_pin {units : List (Opts × Ast.Program)} {S : C.Linked} {L : Link.Linked} {m₀ : C.Mem}
    (hm₀ : C.InitMem S m₀) {pl : C.BlockId → Nat}
    (hpl : C.Mem.Consistent (pin units S L m₀) pl) :
    Proof.Progress.InitMemUpTo S (pin units S L m₀) :=
  ⟨(Proof.Progress.InitMemUpTo.of_initMem hm₀).1, pl, hpl⟩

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

/-- The bridge's initial relation on the middle end's units
(`Bridge.InitRel`, with each symbol's block its index among the units'
symbols, `Bridge.genvOf`). -/
def InitRel (gs : List Cfg.Unit) (FL : Bridge.FlatLayout) (m₀ : C.Mem) (f₀ : X64.Mx.FMem) : Prop :=
  Bridge.InitRel (Bridge.genvOf gs) gs FL m₀ f₀

/-- **The passes' startup facts** (`Opt.Start`, docs/design/OPT.md,
section 2.1) of the middle end's units, from the bridge's initial
relation on the units after the passes (each symbol's block, and each
function block's kind), `C.InitMem.noOther`, and two facts derived from
`C.InitMem`: `NoFuture` (`Proof.Opt.noFuture_of_initMem`) and the
function blocks' size (`Proof.Opt.funSmall_of_initMem`). `Opt.Start` reads only
the headers, which the passes keep (`heads_middles`). -/
theorem start_of_initRel {os : List Opts} {lcs : List Lc.Unit} {FL : Bridge.FlatLayout} {m : C.Mem}
    {f₀ : X64.Mx.FMem} (hrel : InitRel (middles os lcs) FL m f₀) (hno : ∀ b, m.next ≤ b → m.blocks b = none)
    (hfut : Proof.Opt.NoFuture m) (hsm : ∀ b blk, m.blocks b = some blk → blk.isObject = false → blk.size ≤ 1) :
    Proof.Opt.Start (lcs.map middle) m := by
  obtain ⟨ta, hta⟩ := hrel
  refine ⟨fun s b hs => ?_, hno, fun b blk uo x hb hk => ?_, hfut, hsm⟩
  · rw [← heads_middles os lcs, Proof.Opt.genvOf_heads] at hs
    have h1 := (hta.sym s b hs).1
    refine ⟨h1, Nat.lt_of_not_le fun hle => ?_⟩
    rw [hno b hle] at h1; cases h1
  · obtain ⟨-, -, s, hs, -, -, hk'⟩ := hta.funcs b blk uo x hb hk
    refine ⟨s, by rw [← heads_middles os lcs, Proof.Opt.genvOf_heads]; exact hs, ?_⟩
    rw [← heads_middles os lcs]; exact Proof.Opt.funKindOK_heads hk'

/-- **The commons of the resolved source are the link's common storage**:
each common definition `srcAt` keeps (one no foreign regular definition
provides) has the link's resolution `commonStorage`. -/
def CommonsStored (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (L : Link.Linked) : Prop :=
  ∀ s ∈ (srcAt .x86_64_linux units foreign).syms, ∀ x ∈ (srcAt .x86_64_linux units foreign).objDefs s,
    x.2.isCommonDef = true → ∃ sz al, L.resolution x.2.symbol = some (.commonStorage sz al)

/-- **The milestone-3 chain**: the one premise of the composition
(COMPILER-ARCH.md, section 3), proved by `Main.chain`
(`Chain.ofPieces`, `Main/Theorems.lean`). The intermediate semantics are
fixed: `Lc.lts` (lane A), `Cfg.lts` (lane B), `Cfg.flatLTS` (lane C) and
`Mx.lts` (lane D), each started from the startup memory with the empty
trace; and each lane's top-level lemma is a theorem, used in
`Chain.refines`: `Proof.Lower.correct`, `Linearise.correct`,
`Linearise.ok`, `Prune.prune_refines`, `Ssa.correct`, `Ssa.ssa_ok`, `Opt.run_refines`, `Opt.freshAllocs_of_slotDisc`, `Bridge.correct`,
`InitRel.stackMapped`, `Select.correct_units`, `Select.ok_of_cfgOk`,
`Proof.Destruct.prepare_correct` (`Proof.Alloc.correct` and
`Proof.Destruct.correct`), `Proof.Destruct.prepare_ok`, `Proof.Emit.emitCorrect`
and `Proof.Iface.ifaceMx_at`. -/
structure Chain where
  /-- `Bridge.init` (lane C, with lane E's `Emit.data`): a startup memory
  of the source (`C.InitMem`) and, if its static initialisers are
  defined (`C.StartupOK`), its relation to the loaded image's flat memory.
  The relation is asked only then: an initialiser out of its object
  (`int a[2]; int *p = a + 3;`) has no flat counterpart (`ByteRel` relates
  a pointer within its block, one past the end included), and makes the
  program undefined from startup (`refinesBy_of_ub`). The premises are
  `RefinesStatement`'s (`LinkedFrom`): the relation is of the memory with
  the image's placement recorded (`pin`), the statements' initial memory;
  one base per section of each
  object, each a multiple of its section's alignment, so that no section
  (the `.data` of an unreferenced `static int x = 1;`, say) is left out of
  the link and each is placed aligned. -/
  bridge_init : ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L st s₀,
    Pipeline units lcs objs → bases.length = objs.length →
    (∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
    BasesAligned objs bases → (∀ c ∈ foreign, c.foreign = true) →
    Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L →
    (srcAt .x86_64_linux units foreign).WF → Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof →
    Proof.Iface.OneStrong units foreign → CommonsStored units foreign L →
    ∃ m₀, C.InitMem (srcAt .x86_64_linux units foreign) m₀ ∧ ImageMem units (srcAt .x86_64_linux units foreign) L s₀ m₀ ∧
      (C.StartupOK (srcAt .x86_64_linux units foreign) (pin units (srcAt .x86_64_linux units foreign) L m₀) →
        InitRel (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign))
          (pin units (srcAt .x86_64_linux units foreign) L m₀) (Proof.Emit.flatOf s₀))
  /-- The link's facts on the commons (`Main/OneStrong.lean`, after the
  emission lemmas this module precedes): at most one strong contribution
  of each name (`Proof.Iface.OneStrong`, from the multiple-definition
  check `Link.linkWith` runs) and the commons' storage of each common the
  resolved source keeps (`CommonsStored`). -/
  links : ∀ (prof : Link.Profile) (units : List (Opts × Ast.Program)) lcs objs bases commons foreign envRet L,
    Pipeline units lcs objs → bases.length = objs.length →
    Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L →
    (srcAt .x86_64_linux units foreign).WF →
    Proof.Iface.OneStrong units foreign ∧ CommonsStored units foreign L

/-- **The interface against the allocated selected units** (lane A22,
`Proof.Iface.ifaceMx_at`): `Proof.Emit.IfaceMx` of the interface of the
source the link resolves (`ifaceAt`). Every external function a selected
unit declares and no unit defines (`Lower.unit`'s `decls`, the used
declarations) is in `Open.extNamesOf`; a direct external call has a
declaration in its unit (emission's `callDeclared`); and the lowered
globals, the objects a unit defines or declares and uses, satisfy
`C.Linked.WF`'s declaration consistency. Gives `EmitGaps.extDirect` and
`.extIndirect` their interface half (`IfaceFacts`). -/
theorem iface_lower : ∀ (units : List (Opts × Ast.Program)) (foreign : List Link.Component) lcs objs,
    Pipeline units lcs objs → (srcAt .x86_64_linux units foreign).WF →
    Proof.Emit.IfaceMx (units.map (·.1))
      ((X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map X64.prepare)
      (ifaceAt .x86_64_linux units foreign) := by
  intro units foreign lcs objs hp hwf
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  exact Proof.Iface.ifaceMx_at hl (emit_of_pipeline hp).1 (emit_of_pipeline hp).2 hwf _

/-- **The interface of the commons** (`Proof.Emit.CommEnv`: the rows of
a name a foreign definition preempts, `env`, and the alignments under
common storage, `storageAlign`) of the allocated selected units, at the
interface of the source the link resolves (`ifaceAt`), from the link's
at most one strong contribution of each name (`Proof.Iface.commEnv_at`). -/
theorem commEnv_lower {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List X64.Obj}
    (hp : Pipeline units lcs objs) {foreign : List Link.Component} (hos : Proof.Iface.OneStrong units foreign)
    (hwf : (srcAt .x86_64_linux units foreign).WF) :
    Proof.Emit.CommEnv
      ((X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map X64.prepare) foreign
      (ifaceAt .x86_64_linux units foreign) := by
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  exact Proof.Iface.commEnv_at hl hos hwf (emit_of_pipeline hp).1 (emit_of_pipeline hp).2 _

/-! ### The volatile ranges of the lowered units

The emission proof is general in the link's volatile ranges
(`Open.volRangesOf`, which `X64.Emit.layout` takes as its `vols`); the
layout's well-formedness and the startup memory use two facts about
them, `vols_in` (below) and `vols_correspond` (`Main/StartVols.lean`),
which are proved for any volatile entries of the units'
interface: since the units lower, each entry is a kept global with a
volatile part that the lowering admitted, of its type's size, which
is the lowered global's (`Proof.Iface.volsOf_mem`), and each
range is its extent at its label's linked address, which is the
address the layout gives the global's symbol (`volEntry_of`).
`vols_correspond` needs the startup blocks' sizes (`startSize_at`),
hence its later module. The lowering admits a volatile object of
static storage duration of the shape `Compile.volScopeB` accepts
(volatile part (c), c-2c, issue #998) and refuses the rest, the one
fact (`Proof.Iface.global_volScope`) that `Main.volsCovered` reads
(c-2b-ii). -/

/-- **The lowered units' symbols are `srcAt`'s startup symbols**
(`C.Linked.statics`: its objects, functions and string literals):
the units of `srcAt` lower to the compiler's lowered units with the
commons' rewrites (`Proof.Lower.lowersAt_srcAt`), which keep the
symbols (`Lc.syms_rewriteCommons`). -/
theorem lcSyms_at {units : List (Opts × Ast.Program)} (foreign : List Link.Component) {lcs : List Lc.Unit}
    (hl : units.mapM (fun u => lower u.2) = .ok lcs) :
    Lc.syms lcs = (srcAt .x86_64_linux units foreign).statics := by
  have h := Proof.Lower.lower_symsAt (T := .x86_64_linux) (pf := (srcAt .x86_64_linux units foreign).profile)
    (Proof.Lower.lowersAt_srcAt (foreign := foreign) hl)
  rw [Lc.syms_rewriteCommons, Lc.syms_rewriteCommons] at h
  exact h

/-- **A declaration `srcAt` retains is one of a common**: the names its
two rewrites retain in a unit are those of the unit's common definitions
(`C.commonsOf`) and a lowered unit's globals have distinct symbols. -/
theorem commonDef_of_retained {units : List (Opts × Ast.Program)} {foreign : List Link.Component} {u : Nat}
    {P : Ast.Program} {g : Ast.GlobalVar} (hP : (units.map (·.2))[u]? = some P)
    (hn : (P.globals.toList.map (·.symbol)).Nodup) (hg : g ∈ P.globals.toList)
    (h : ((srcAt .x86_64_linux units foreign).retained u).contains g.symbol = true) : g.isCommonDef = true := by
  have hP' : ((units.map (·.2)).map (Proof.Lower.rewriteProg (Proof.Lower.shadowedAt units)))[u]? =
      some (Proof.Lower.rewriteProg (Proof.Lower.shadowedAt units) P) := by
    rw [List.getElem?_map, hP]; rfl
  rw [Proof.Lower.srcAt_retained, hP, hP'] at h
  simp only [Option.map_some, Option.getD_some, List.nil_append, List.contains_append, Bool.or_eq_true,
    List.contains_iff_mem, C.commonsOf, List.mem_map, List.mem_filter] at h
  rcases h with ⟨g₂, ⟨hg₂, hc⟩, he⟩ | ⟨g₂, ⟨hg₂, hc⟩, he⟩
  · rw [Proof.Iface.eq_of_nodup_map hn hg₂ hg he, Bool.and_eq_true] at hc
    exact hc.1
  · simp only [Proof.Lower.rewriteProg, Array.toList_map, List.mem_map] at hg₂
    obtain ⟨g₃, hg₃, rfl⟩ := hg₂
    rw [(Proof.Iface.entryRw_rewriteCommon _).symbol] at he
    rw [Proof.Iface.eq_of_nodup_map hn hg₃ hg he, Bool.and_eq_true] at hc
    have hc' := hc.1
    cases hcg : g.isCommonDef
    · simp [C.rewriteCommon, hcg] at hc'
    · rfl

/-- **An entry `srcAt` keeps is one its unit keeps** (`Proof.Iface.kept`):
a rewritten entry is a common definition, an unrewritten one is kept by
its status or a use, which the rewrite does not change, or retained,
which only a common definition is (`commonDef_of_retained`). -/
theorem kept_at {units : List (Opts × Ast.Program)} {foreign : List Link.Component} {u : Nat}
    {P : Ast.Program} {g : Ast.GlobalVar} (hP : (units.map (·.2))[u]? = some P)
    (hn : (P.globals.toList.map (·.symbol)).Nodup) (hg : g ∈ P.globals.toList)
    (hc : ((Proof.Iface.srcAtRw units foreign g).status != .declaration ||
      (C.usedSyms (Proof.Iface.progRw (Proof.Iface.srcAtRw units foreign) P)).contains
        (Proof.Iface.srcAtRw units foreign g).symbol ||
      ((srcAt .x86_64_linux units foreign).retained u).contains (Proof.Iface.srcAtRw units foreign g).symbol) = true) :
    Proof.Iface.kept P g = true := by
  have hS := Proof.Iface.linkRw_srcAt units foreign
  unfold Proof.Iface.kept
  rcases hS.rw.keep g with e | ⟨hcd, -⟩
  · rw [e] at hc
    simp only [Proof.Iface.usedSyms_progRw hS.rw, Bool.or_eq_true] at hc
    rcases hc with (h1 | h1) | h1
    · rw [h1]; rfl
    · rw [h1, Bool.or_true]
    · have h2 := Proof.Iface.tentative_of_commonDef (commonDef_of_retained hP hn hg h1)
      revert h2; cases g.status <;> intro h2 <;> first | rfl | exact absurd rfl h2
  · have h2 := Proof.Iface.tentative_of_commonDef hcd
    revert h2; cases g.status <;> intro h2 <;> first | rfl | exact absurd rfl h2

/-- **An object the interface of `srcAt` lists as volatile** is, as for
the units as elaborated (`Proof.Iface.volsOf_mem`), a kept global `g`
of a unit `u` with a volatile part, lowered to a global `y` of the
unit's lowering, at its label, with size `y.size`: `srcAt`'s entries are
the units' with some commons made retained declarations, of the same
symbol, linkage and type (`Proof.Iface.linkRw_srcAt`), and a retained
declaration is one of a common definition (`commonDef_of_retained`),
which the unit keeps. -/
theorem volsOf_mem_at {units : List (Opts × Ast.Program)} {foreign : List Link.Component} {lcs : List Lc.Unit}
    (hl : (units.map (·.2)).mapM lower = .ok lcs) {tags : List String} {l : String} {x : Nat}
    (h : (l, x) ∈ (Open.ifaceOf (srcAt .x86_64_linux units foreign) tags).vols) :
    ∃ (u : Nat) (P : Ast.Program) (tag : String) (U : Lc.Unit) (g : Ast.GlobalVar) (y : Lc.Global),
      (units.map (·.2))[u]? = some P ∧ tags[u]? = some tag ∧ lcs[u]? = some U ∧ g ∈ P.globals.toList ∧
      C.hasVolatile g.type = true ∧ Proof.Iface.kept P g = true ∧
      Lower.global Target.x86_64_linux P.composites P.enums g = .ok y ∧ y ∈ U.globals ∧
      l = (if g.linkage == .external then g.symbol else Open.localLabel tag g.symbol) ∧ x = y.size := by
  have hS := Proof.Iface.linkRw_srcAt units foreign
  simp only [Open.ifaceOf, Open.volsOf, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨⟨P', tag⟩, u⟩, hz, g', hg', he⟩ := h
  have hu := List.mem_zipIdx_iff_getElem?.1 hz
  rw [List.getElem?_zip_eq_some] at hu
  obtain ⟨hP', ht⟩ := hu
  rw [hS.get] at hP'
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hP'
  simp only [Proof.Iface.progRw, Array.toList_map, List.mem_map] at hg'
  obtain ⟨g, hg, rfl⟩ := hg'
  obtain ⟨U, hU, hlow⟩ := Proof.Iface.lower_get_left hl hP
  have hn : (P.globals.toList.map (·.symbol)).Nodup := by
    have h' : Proof.Lower.lowerKAt true [] P true = .ok U := hlow
    exact Proof.Lower.globals_nodup_of_lowerKAt h'
  split at he
  · next hc =>
    rw [Bool.and_eq_true] at hc
    have hk : Proof.Iface.kept P g = true := kept_at hP hn hg hc.2
    obtain ⟨y, hy, hgy⟩ := Proof.Iface.mem_of_global (Proof.Lower.lower_ok hlow).2.2 hg hk
    obtain ⟨-, hsz, -, -⟩ := Proof.Iface.global_ok hgy
    have hcomp : (srcAt .x86_64_linux units foreign).target = Target.x86_64_linux := hS.target
    have hs : C.objSize Target.x86_64_linux (Proof.Iface.progRw (Proof.Iface.srcAtRw units foreign) P).composites (Proof.Iface.progRw (Proof.Iface.srcAtRw units foreign) P).enums g.type.ty =
        some y.size := hsz
    rw [hcomp, hS.rw.type, hs, hS.rw.linkage, hS.rw.symbol] at he
    cases he
    exact ⟨u, P, tag, U, g, y, hP, ht, hU, hg, hS.rw.type g ▸ hc.1, hk, hgy, hy, rfl, rfl⟩
  · cases he

/-- **A volatile byte of the layout is in a volatile global's extent**:
for the pipeline's emitted units, linked and loaded with the units'
interface, a byte of a volatile range (`Open.volRangesOf`) lies in the
extent of the symbol of a kept global `g` of unit `u` with a volatile
part, lowered to `y`, at the address the layout gives that symbol: the
range is `g`'s label's linked address and `y.size` bytes
(`Proof.Iface.volsOf_mem`), the label is the symbol's linked name
(`Emit.symName`, `Proof.Emit.symName_some`, with the unit's tag,
`emit_tag`), and the symbol has an address (`Proof.Emit.symClass_of`). -/
theorem volEntry_of {prof : Link.Profile} {units : List (Opts × Ast.Program)} {lcs objs} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {s₀ : MachineState} (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L)
    (hwf : (srcAt .x86_64_linux units foreign).WF) (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hos : Proof.Iface.OneStrong units foreign)
    {x : Nat} (h : (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).volB x = true) :
    ∃ (u : Nat) (P : Ast.Program) (U : Lc.Unit) (g : Ast.GlobalVar) (y : Lc.Global) (a : Nat),
      (units.map (·.2))[u]? = some P ∧ lcs[u]? = some U ∧ g ∈ P.globals.toList ∧
      C.hasVolatile g.type = true ∧ Proof.Iface.kept P g = true ∧
      Lower.global Target.x86_64_linux P.composites P.enums g = .ok y ∧ y ∈ U.globals ∧
      (C.symOf u g.symbol g.linkage, y.size) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) ∧
      (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).symAddr (C.symOf u g.symbol g.linkage) = some a ∧
      a ≤ x ∧ x < a + y.size := by
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hI := iface_lower units foreign lcs objs hp hwf
  have hlo := linkOut_of_pipeline hp hf hL
  -- The range, and the interface's entry it is the extent of.
  obtain ⟨r, hr, hx⟩ := List.any_eq_true.1 h
  simp only [decide_eq_true_eq] at hx
  obtain ⟨⟨l, ext⟩, hm, hra⟩ := List.mem_filterMap.1 hr
  obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 hra
  obtain ⟨u, P, tag, U, g, y, hP, htag, hU, hg, hv, hk, hgy, hy, rfl, rfl⟩ :=
    volsOf_mem_at hl (tags := units.map (·.1.unitTag)) hm
  obtain ⟨hname, -, -, -⟩ := Proof.Iface.global_ok hgy
  -- The global's symbol, of the global's size.
  have hmem : (C.symOf u g.symbol g.linkage, y.size) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) := by
    have := Proof.Emit.symsOf_global (middles_get (os := units.map (·.1)) hU) (y := y)
      (by rw [middleAt_globals]; exact hy)
    rwa [hname, Proof.Iface.cfg_symOfRef_refOf] at this
  -- Its address.
  have hm' := hmem
  rw [← X64.Select.symsOf_selUnits (O := rulesOf (units.map (·.1))), ← Proof.Destruct.symsOf_prepare] at hm'
  obtain ⟨a, ha, -⟩ := Proof.Emit.symClass_of (st := st) he hlen hb hbs hf hlo hld hI (commEnv_lower hp hos hwf) hm'
  refine ⟨u, P, U, g, y, a, hP, hU, hg, hv, hk, hgy, hy, hmem, ha, ?_⟩
  -- The layout's address is the label's.
  have hu : u < lcs.length := (List.getElem?_eq_some_iff.1 hU).1
  obtain ⟨un, hun⟩ : ∃ un, ((X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map
      X64.prepare)[u]? = some un :=
    ⟨_, List.getElem?_eq_getElem (by simp [X64.Select.selUnits, middles, hu])⟩
  rw [← Proof.Iface.cfg_symOfRef_refOf, ← hname, Proof.Emit.layout_symAddr] at ha
  obtain ⟨n, hn, hna⟩ := Option.bind_eq_some_iff.1 ha
  have hn' := Proof.Emit.symName_some he hlen hun y.name hn
  obtain ⟨p, hpu, -⟩ : ∃ p, units[u]? = some p ∧ p.2 = P :=
    Option.map_eq_some_iff.1 (by rw [← List.getElem?_map]; exact hP)
  have ht : tag = p.1.unitTag := by simp [hpu] at htag; exact htag.symm
  have ho : Proof.Emit.optsOf (units.map (·.1)) u = p.1 := by simp [Proof.Emit.optsOf, hpu]
  have hlab : (if g.linkage == .external then g.symbol else Open.localLabel tag g.symbol) = n := by
    rw [hn', hname, ho, ht]
    cases g.linkage <;> rfl
  rw [hlab] at ha₀
  have : a = a₀.toBitVec.toNat := by
    have h' : (L.addr n).map (·.toBitVec.toNat) = some a := hna
    rw [← L.addr_eq] at h'
    exact (Option.some.inj (h'.symm.trans (by rw [show L.exe.labels.label? n = some a₀ from ha₀]; rfl)))
  subst this
  exact hx

/-- **A kept volatile declaration's extent is in the layout's volatile
bytes** (the converse of `volEntry_of`): for the pipeline's emitted
units, linked and loaded with the units' interface, a global `g'` of
unit `u` of `srcAt` with a volatile part that `Open.volsOf` lists (its
unit defines it, or declares and uses it, or retains it) is, as a kept
global of the unit as elaborated (`kept_at`), lowered to a global `y`
of its symbol and of size `y.size` (`Proof.Iface.global_ok`), and every
byte of the `y.size` bytes at the address the layout gives the symbol
is in a volatile range (`Open.volRangesOf`): the interface lists the
label and `y.size`, and the label is the symbol's linked name
(`Proof.Emit.symName_some`, as in `volEntry_of`). -/
theorem volEntry_at {units : List (Opts × Ast.Program)} {lcs objs}
    {foreign : List Link.Component} {L : Link.Linked} {st : Link.Linked.Stack} (hp : Pipeline units lcs objs)
    {u : Nat} {P' : Ast.Program} (hP' : (srcAt .x86_64_linux units foreign).units[u]? = some P') {g' : Ast.GlobalVar}
    (hg' : g' ∈ P'.globals.toList) (hv : C.hasVolatile g'.type = true)
    (hc : (g'.status != .declaration || (C.usedSyms P').contains g'.symbol ||
      ((srcAt .x86_64_linux units foreign).retained u).contains g'.symbol) = true)
    {a : Nat}
    (ha : (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).symAddr (C.symOf u g'.symbol g'.linkage) = some a) :
    ∃ n, (C.symOf u g'.symbol g'.linkage, n) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) ∧
      ∀ x, a ≤ x → x < a + n → (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).volB x = true := by
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hS := Proof.Iface.linkRw_srcAt units foreign
  have hP'₀ := hP'
  rw [hS.get] at hP'₀
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hP'₀
  have hg'₀ := hg'
  simp only [Proof.Iface.progRw, Array.toList_map, List.mem_map] at hg'₀
  obtain ⟨g, hg, rfl⟩ := hg'₀
  obtain ⟨U, hU, hlow⟩ := Proof.Iface.lower_get_left hl hP
  have hn : (P.globals.toList.map (·.symbol)).Nodup := by
    have h' : Proof.Lower.lowerKAt true [] P true = .ok U := hlow
    exact Proof.Lower.globals_nodup_of_lowerKAt h'
  have hk : Proof.Iface.kept P g = true := kept_at hP hn hg hc
  obtain ⟨y, hy, hgy⟩ := Proof.Iface.mem_of_global (Proof.Lower.lower_ok hlow).2.2 hg hk
  obtain ⟨hname, hsz, -, -⟩ := Proof.Iface.global_ok hgy
  rw [hS.rw.symbol, hS.rw.linkage] at ha ⊢
  have hmem : (C.symOf u g.symbol g.linkage, y.size) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) := by
    have := Proof.Emit.symsOf_global (middles_get (os := units.map (·.1)) hU) (y := y)
      (by rw [middleAt_globals]; exact hy)
    rwa [hname, Proof.Iface.cfg_symOfRef_refOf] at this
  refine ⟨y.size, hmem, fun x h1 h2 => ?_⟩
  -- The label the layout gives the symbol's address.
  have hu : u < lcs.length := (List.getElem?_eq_some_iff.1 hU).1
  obtain ⟨un, hun⟩ : ∃ un, ((X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map
      X64.prepare)[u]? = some un :=
    ⟨_, List.getElem?_eq_getElem (by simp [X64.Select.selUnits, middles, hu])⟩
  rw [← Proof.Iface.cfg_symOfRef_refOf, ← hname, Proof.Emit.layout_symAddr] at ha
  obtain ⟨n, hn₁, hna⟩ := Option.bind_eq_some_iff.1 ha
  have hn' := Proof.Emit.symName_some he hlen hun y.name hn₁
  obtain ⟨p, hpu, hp2⟩ : ∃ p, units[u]? = some p ∧ p.2 = P :=
    Option.map_eq_some_iff.1 (by rw [← List.getElem?_map]; exact hP)
  have ho : Proof.Emit.optsOf (units.map (·.1)) u = p.1 := by simp [Proof.Emit.optsOf, hpu]
  have hlab : (if g.linkage == .external then g.symbol else Open.localLabel p.1.unitTag g.symbol) = n := by
    rw [hn', hname, ho]
    cases g.linkage <;> rfl
  have h' : (L.addr n).map (·.toBitVec.toNat) = some a := hna
  rw [← L.addr_eq] at h'
  obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 h'
  -- The interface's entry of the global.
  have hentry : (n, y.size) ∈ (ifaceAt .x86_64_linux units foreign).vols := by
    simp only [Open.ifaceOf, Open.volsOf, List.mem_flatMap, List.mem_filterMap]
    refine ⟨((Proof.Iface.progRw (Proof.Iface.srcAtRw units foreign) P, p.1.unitTag), u),
      List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨hP', by simp [hpu]⟩), _, hg', ?_⟩
    have hcomp : (srcAt .x86_64_linux units foreign).target = Target.x86_64_linux := hS.target
    have hs : C.objSize Target.x86_64_linux (Proof.Iface.progRw (Proof.Iface.srcAtRw units foreign) P).composites
        (Proof.Iface.progRw (Proof.Iface.srcAtRw units foreign) P).enums g.type.ty = some y.size := hsz
    rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨hv, hc⟩), hcomp, hS.rw.type, hs, hS.rw.linkage, hS.rw.symbol, ← hlab]
    rfl
  simp only [X64.Emit.layout, Bridge.FlatLayout.volB, Open.volRangesOf, List.any_eq_true, List.mem_filterMap,
    decide_eq_true_eq]
  refine ⟨(a₀.toBitVec.toNat, a₀.toBitVec.toNat + y.size), ⟨(n, y.size), hentry, ?_⟩, h1, h2⟩
  show (L.exe.labels.label? n).map _ = _
  rw [ha₀]; rfl

/-- **The layout's volatile bytes lie in the units' objects**
(`Proof.Emit.LayoutGaps.vols`, `Bridge.FlatLayout.WF.vols`): for the
pipeline's emitted units, linked and loaded with the units' interface,
each byte of a volatile range lies in the extent of a symbol of the
units after the passes: the symbol of the volatile global whose extent
the range is (`volEntry_of`). -/
theorem vols_in {prof : Link.Profile} {units : List (Opts × Ast.Program)} {lcs objs} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack}
    {s₀ : MachineState} (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    (hbs : ∀ (i : Nat) (o : X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length)
    (hf : ∀ c ∈ foreign, c.foreign = true)
    (hL : Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L)
    (hwf : (srcAt .x86_64_linux units foreign).WF) (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hos : Proof.Iface.OneStrong units foreign) :
    ∀ x, (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).volB x = true →
      ∃ s n a, (s, n) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) ∧
        (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).symAddr s = some a ∧ a ≤ x ∧ x < a + n := by
  intro x h
  obtain ⟨u, -, -, g, y, a, -, -, -, -, -, -, -, hmem, ha, h1, h2⟩ := volEntry_of hp hb hbs hf hL hwf hld hos h
  exact ⟨_, _, a, hmem, ha, h1, h2⟩

/-- **`Lower.correct`, proved** (lane A, `Proof.Lower.correct`, with no
hypothesis), for `Lc.lts` started in `(.wait [] m₀, [])`, at the source
the link resolves (`srcAt`, `Proof.Lower.chain_form_at`): a theorem,
not a `Chain` field (whose fields are `bridge_init` and `links`), which
`Chain.refines'` uses. -/
theorem lower_correct_proved : ∀ (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (lcs : List Lc.Unit) (E : C.EnvSpec) (m₀ : C.Mem), units.mapM (fun u => lower u.2) = .ok lcs →
    (srcAt .x86_64_linux units foreign).WF → Proof.Progress.InitMemUpTo (srcAt .x86_64_linux units foreign) m₀ →
    Refines (Lc.lts lcs E) (.wait [] m₀, []) (C.openLTS (srcAt .x86_64_linux units foreign) E) (.wait [] m₀, []) :=
  Proof.Lower.chain_form_at Proof.Lower.correct

/-- **Theorem 2 from the chain**, with the chosen initial state's shape
(`StartState`), which `Chain.noStuck` reads. -/
theorem Chain.refines' (c : Chain) : ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compileObj units bases commons foreign envRet L prof → (srcAt .x86_64_linux units foreign).WF →
    Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof →
    (∀ x, Open.footprint L st (ifaceAt .x86_64_linux units foreign) x → E.imageArea x) →
    ∃ c₀, ImageStart units (srcAt .x86_64_linux units foreign) L s₀ c₀ ∧ StartState (srcAt .x86_64_linux units foreign) c₀ ∧
      RefinesBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) (Open.lts (Open.image L st (ifaceAt .x86_64_linux units foreign))) (Open.init s₀)
        (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ := by
  intro prof E units bases commons foreign envRet L st s₀ hL hwf hld hA
  obtain ⟨objs, hc, hb, hbsa, hf, hl⟩ := linkedFromObj_of hL
  have hbs := fun i o b h1 h2 => (hbsa i o b h1 h2).1
  have hal : BasesAligned objs bases := fun i o b h1 h2 => (hbsa i o b h1 h2).2
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hc
  obtain ⟨hos, hcs⟩ := c.links prof units lcs objs bases commons foreign envRet L hp hb hl hwf
  obtain ⟨m₀, hm₀, himg, hrel'⟩ := c.bridge_init prof units lcs objs bases commons foreign envRet L st s₀ hp hb hbs hal hf hl hwf hld hos hcs
  have hlo := linkOut_of_pipeline hp hf hl
  have hI := iface_lower units foreign lcs objs hp hwf
  have hvi := vols_in hp hb hbs hf hl hwf hld hos
  have hce := commEnv_lower hp hos hwf
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  rcases imageStart_of_initMem hwf hm₀ himg with ⟨hok, hinit⟩ | ⟨-, hinit⟩
  · have hrel := hrel' hok
    obtain ⟨ta, hta⟩ := hrel
    have hup := initMemUpTo_pin hm₀ (Bridge.MemInv.consistent hta.mem)
    have hrel : InitRel (middles (units.map (·.1)) lcs) (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)) (pin units (srcAt .x86_64_linux units foreign) L m₀)
        (Proof.Emit.flatOf s₀) := ⟨ta, hta⟩
    have hWF := layout_wf hp hb hbs hlo hld
      (Proof.Emit.layoutGaps_of he hlen hb hbs hf hlo hld hI hce (Proof.Emit.globalAlign_of he hlen hb hbs hal hlo hld hI hce)
      hvi)
    have hsel : ∀ g ∈ middles (units.map (·.1)) lcs, Cfg.Ok g ∧ X64.Select.ShapeExtra g := fun g hg =>
      ⟨(pre_middles hp g hg).ok, shapeExtra_of_pipeline hp g hg⟩
    have hms : ∀ m ∈ X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs), m.Ok :=
        fun m hm => by
      obtain ⟨u, g, hg, rfl⟩ := X64.Select.mem_selUnits hm
      exact X64.Select.Select.ok_of_cfgOk (hsel g hg).1 (hsel g hg).2
    have hmx : ∀ m ∈ (X64.Select.selUnits (rulesOf (units.map (·.1))) (middles (units.map (·.1)) lcs)).map X64.prepare, m.Ok :=
        fun m hm => by
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
      exact Proof.Destruct.prepare_ok (hms m' hm')
    have hE := Proof.Emit.emitCorrect prof _ _ _ objs bases foreign L st (ifaceAt .x86_64_linux units foreign) s₀ (emit_of_pipeline hp).1 hmx
      (fun _ _ f _ => X64.place_valid f) (emit_of_pipeline hp).2 hb hbs hf hlo hld hI hce
      (fun x h1 h2 => hWF.volB_stack (Nat.le_trans (Nat.sub_le _ _) h1) h2)
    have hlok : ∀ g ∈ (lcs.map linearise).map Cfg.prune, Cfg.Ok g := fun g hg => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact Proof.Prune.prune_ok (Linearise.ok (hp.2.2.2.2.1 q hq).1)
    have hlnd : ∀ g ∈ (lcs.map linearise).map Cfg.prune, ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup :=
        fun g hg => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact Proof.Opt.noParams_prune (Linearise.noParams (hp.2.2.2.2.1 q hq).1)
    -- The bridge's `FreshAllocs'`, from the slot discipline of every unit
    -- after the passes (`Pre.slots`).
    have hfresh : Bridge.FreshAllocs' (middles (units.map (·.1)) lcs) E (pin units (srcAt .x86_64_linux units foreign) L m₀) :=
      Proof.Opt.freshAllocs_of_slotDisc (fun g hg => (pre_middles hp g hg).ok) (fun g hg => (pre_middles hp g hg).slots) E _
    -- The passes' link (`Opt.run_refines`, its `Sem.Refines` conjunct), for
    -- each unit at its own level.
    have hst : Proof.Opt.Start ((passInputs (units.map (·.1)) lcs).map (·.2)) (pin units (srcAt .x86_64_linux units foreign) L m₀) := by
      rw [passInputs_snd]; exact start_of_initRel hrel (fun b hb => hm₀.noOther b hb) (fun b blk i p k b' => Proof.Opt.noFuture_of_initMem hm₀ b blk i p k b')
        (fun b blk hb ho => Proof.Opt.funSmall_of_initMem hm₀ b blk hb ho)
    have hrun := (Proof.Opt.run_refines (passInputs (units.map (·.1)) lcs) E (pin units (srcAt .x86_64_linux units foreign) L m₀)
      (pre_passInputs hp) (ssaInt_passInputs hp) hst).2.1
    rw [passInputs_snd] at hrun
    -- The prunes' links (`Prune.prune_refines`), after the passes and
    -- after linearisation.
    have hpr₂ := Proof.Prune.prune_refines (gs := (passInputs (units.map (·.1)) lcs).map (fun p => (Opt.run p.1 p.2).1))
      E (pin units (srcAt .x86_64_linux units foreign) L m₀)
    rw [passInputs_run] at hpr₂
    have hssa := Proof.Ssa.correct ((lcs.map linearise).map Cfg.prune) E hlok hlnd (pin units (srcAt .x86_64_linux units foreign) L m₀)
    rw [← map_middle] at hssa
    have hpr₁ := Proof.Prune.prune_refines (gs := lcs.map linearise) E (pin units (srcAt .x86_64_linux units foreign) L m₀)
    refine ⟨_, hinit, .inr ⟨_, hup, rfl⟩, ?_⟩
    exact hE.trans_refines <| (Proof.Destruct.prepare_correct hms _ _).trans <|
      (X64.Select.correct_units _ hsel hWF (Bridge.InitRel.stackMapped hrel)).trans <|
      (Bridge.correct _ _ _ hWF (Nat.le_refl _) hrel
        (imageAreaOK_of_footprint hA (Proof.Emit.symsInFootprint_of he hlen hb hbs hf hlo hld hI hce)) (progOk_of_pipeline hp) (funcSymsUnique_at hp hwf)
        hfresh).trans <| hpr₂.trans <| hrun.trans <| hssa.trans <| hpr₁.trans <|
      (Linearise.correct lcs E (fun U hU => (hp.2.2.2.2.1 U hU).1)
        (fun U hU => (hp.2.2.2.2.1 U hU).2) _).trans
        (lower_correct_proved units foreign lcs E _ hp.1 hwf hup)
  · exact ⟨_, hinit, .inl rfl, refinesBy_of_ub (S := C.openLTS (srcAt .x86_64_linux units foreign) E) trivial⟩

/-- **Theorem 2 from the chain.** -/
theorem Chain.refines (c : Chain) : RefinesStatement compileObj := by
  intro prof E units bases commons foreign envRet L st s₀ hL hwf F hld hA
  obtain ⟨c₀, hc₀, -, hr⟩ := c.refines' prof E units bases commons foreign envRet L st s₀ hL hwf hld hA
  exact ⟨c₀, hc₀, hr⟩

/-! ## Source progress -/

/-- `C.progress` (lane A), as the composition uses it: no initial state
of linked units that pass the intake check, as the link resolves them
(`srcAt`, for any foreign components) (`StartState`, a premise
broader than the statements' choice: it includes the pinned states
`Chain.refines'` gives) has a stuck source behaviour. -/
def ProgressStatement : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) c₀,
    (∀ u ∈ units, Intake u.2) → StartState (srcAt .x86_64_linux units foreign) c₀ →
    ∀ tr, ¬ Behaves (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ (.stuck tr)

/-- Lane A's progress (`C.progress`, `Proof/Progress/Main.lean`) at the
source the link resolves (`srcAt`), for the open semantics with the
trace: from a startup memory, with the empty trace, at `.wait [] m₀`, for
units with `Typed`, `Scoped`, `Proof.Progress.IncomingOK` and
`Proof.Progress.MemResOK`. `Intake` gives `Typed` and `Scoped` (`InSlice`
alone does not give `Scoped`: `ScopeTests.checkGap`), and its `InSlice`
conjunct the other two (`Lower.SliceCheck.incomingOK_of_inSlice` and
`Lower.SliceCheck.memRes_of_check`). `Main.progressUnits` (`Main/Theorems.lean`) proves it from
`C.progress`: the commons' rewrites keep each of the four
(`Proof.Lower.unitsAt_srcAt`). The startup memory is
one up to recorded placement facts (`Proof.Progress.InitMemUpTo`), as the
statements' pinned initial memory is. -/
def ProgressUnits : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (m₀ : C.Mem),
    (∀ u ∈ units, Frontend.Typed u.2) → (∀ u ∈ units, Proof.Progress.Scoped u.2) →
    (∀ u ∈ units, Proof.Progress.IncomingOK u.2) →
    (∀ u ∈ units, Proof.Progress.MemResOK Target.x86_64_linux u.2) →
    Proof.Progress.InitMemUpTo (srcAt .x86_64_linux units foreign) m₀ →
    ∀ tr, ¬ Behaves (C.openLTS (srcAt .x86_64_linux units foreign) E) (.wait [] m₀, []) (.stuck tr)

/-- The undefined state of the open semantics has no step. -/
theorem wrong_no_step {S : C.Linked} {E : C.EnvSpec} {log : List C.Event} {l : Option C.Event} {s' : C.State} :
    ¬ C.Step S E log .wrong l s' := by
  intro h; cases h

/-- **`ProgressStatement` from lane A's progress** (`ProgressUnits`). An initial
state is a startup memory with the empty trace, where progress applies,
or undefined behaviour, which is not stuck. -/
theorem ProgressStatement.of_units (h : ProgressUnits) : ProgressStatement := by
  intro E units foreign c₀ hin hc tr hb
  rcases hc with rfl | ⟨m₀, hm₀, rfl⟩
  · cases hb with
    | stuck hst hstk =>
      cases hst with
      | refl => exact hstk.2.1 trivial
      | step hs _ => exact wrong_no_step hs.1
  · exact h E units foreign m₀ (fun u hu => (hin u hu).2.1) (fun u hu => (hin u hu).2.2)
      (fun u hu => Proof.Lower.SliceCheck.incomingOK_of_inSlice (hin u hu).1)
      (fun u hu => Proof.Lower.SliceCheck.memRes_of_check (hin u hu).1) hm₀ tr hb

/-- **Theorem 2' from the chain and source progress.** Like
`Chain.refines`, proved for any schedule whose passes meet the contract
(totality, `total_of_passes`, is too, with x86-64's `Opt.X64Keeps` of
each pass besides: docs/design/OPT.md, section 2.4). -/
theorem Chain.noStuck (c : Chain) (hprog : ProgressStatement) : NoStuckStatement compileObj := by
  intro prof E units bases commons foreign envRet L st s₀ hL hwf F hld hA hin
  obtain ⟨c₀, hc₀, hst, hr⟩ := c.refines' prof E units bases commons foreign envRet L st s₀ hL hwf hld hA
  refine ⟨c₀, hc₀, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hi⟩ := hr bt hbt
  exact ⟨bs, hbs, hi, fun tr h => hprog E units foreign c₀ hin hst tr (h ▸ hbs)⟩

/-- A refinement through `EM` into a safe source permits only source
behaviours, `envBad` extensions and faults after a source prefix, through
`EM`. -/
theorem refinesBy_safe {σ τ α ε : Type} {EM : α → List ε → Prop} {T : LTS τ α} {S : LTS σ ε} {t : τ} {s : σ}
    (hr : RefinesBy EM T t S s) (hs : Safe S s) (bt : Beh α) (hbt : Behaves T t bt) :
    ∃ bs, Behaves S s bs ∧
      (bt.SameBy EM bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy EM tr) ∨
        ∃ tt tr, bt = .fault tt ∧ Chop EM tt tr ∧ bs.HasPrefix tr) := by
  obtain ⟨bs, hbs, hi⟩ := hr bt hbt
  refine ⟨bs, hbs, ?_⟩
  rcases hi with h | ⟨tr, (h | h), hp⟩ | h
  · exact .inl h
  · subst h; exact absurd hbs (hs tr)
  · exact .inr (.inl ⟨tr, h, hp⟩)
  · exact .inr (.inr h)

/-- **The safe-program corollary from Theorem 2.** -/
theorem safe_of_refines {compile : Compiler} (h : RefinesStatement compile) : SafeStatement compile := by
  intro prof E units bases commons foreign envRet L st s₀ hL hwf F hld hA hsafe
  obtain ⟨c₀, hc₀, hr⟩ := h prof E units bases commons foreign envRet L st s₀ hL hwf hld hA
  exact ⟨c₀, hc₀, refinesBy_safe hr (hsafe c₀ hc₀)⟩

/-! ## Totality -/

/-- **`Cfg.Ok` after the passes** of any level, for an `Lc.Ok` unit
whose check after the passes (`progExtra`) passes: `Pre.ok` of
`Opt.pre_middleAt` (`Opt.run_pre`) of `pre_middle_of_checks`. -/
theorem middleAt_cfgOk {o : Opts} {q : Lc.Unit} (hok : Lc.Ok q)
    (hx : progExtra (middleAt o q) = true) : Cfg.Ok (middleAt o q) :=
  (Proof.Opt.pre_middleAt o (pre_middle_of_checks hok hx)).ok

/-- **Theorem 1's first conjunct (every unit compiles) from the lanes'
totality lemmas**, for the units after the passes of the unit's level
(`middleAt o q`): `Lower.total` (lane A,
with the lowering's invariant `Lc.Ok`), the facts the pipeline checks
after lowering (`Typed`, `Scoped`: the frontend's `WellTyped` is to
imply them), `middle_ok` (`Cfg.Ok` after the passes, `middleAt_cfgOk`:
`Linearise.ok`, lane B, `Ssa.ssa_ok`, and `Opt.run_pre`), `Select.ok_of_cfgOk` (lane D,
`Mx.Ok` from `Cfg.Ok` and `ShapeExtra`, which `lin_checks` gives: `Cfg.Ok`
alone does not give it, a function returning the address of an
undeclared slot passes `Lc.check` but not `ShapeExtra.check`) and `Emit.total` (lane E: `Emit.total' hspec`, from the asm
library's `CheckSpec`, which `Proof/Asm/CheckSpec.lean` proves for the
pinned checker (`checkSpec`), and `NamesOk'` of the selected unit under
the unit's options, here `NamesOk`, which the source and the tag give:
`names_ok`; `total_intake` (`Main/Total.lean`) discharges every premise,
with `checkSpec` and `namesOk'_of`), of the selected
unit's allocation and destruction (`prepare`, as the back end emits it). The checks after
the middle end are owed too (`lin_checks`: `ShapeExtra` and `progExtra`
of the units after the passes for a lowered unit, from the lowering and
x86-64's `Opt.X64Keeps`, `lin_checks_of_slice`); these
owed premises are discharged for the intake by `Main.total_intake`
(`Main/Total.lean`), for any schedule whose passes meet the contract
and x86-64's `Opt.X64Keeps` (docs/design/OPT.md, section 2.4). -/
theorem total_of_passes {Accepted : Ast.Program → Prop} {CfgOk : Cfg.Unit → Prop} {MxOk : X64.Mx.Unit → Prop}
    {NamesOk : Opts → X64.Mx.Unit → Prop}
    (lower_total : ∀ p, Accepted p → ∃ q, lower p = .ok q ∧ Lc.Ok q)
    (intake : ∀ p, Accepted p → Frontend.Typed p ∧ Proof.Progress.Scoped p)
    (middle_ok : ∀ o q, Lc.Ok q → progExtra (middleAt o q) = true → CfgOk (middleAt o q))
    (lin_checks : ∀ o p q, Accepted p → lower p = .ok q →
      X64.Select.ShapeExtra (middleAt o q) ∧ progExtra (middleAt o q) = true)
    (select_ok : ∀ o g, CfgOk g → X64.Select.ShapeExtra g → MxOk (X64.selectFor o g))
    (names_ok : ∀ o p q, o.TagOk → Accepted p → lower p = .ok q → NamesOk o (X64.selectFor o (middleAt o q)))
    (emit_total : ∀ o m, MxOk m → NamesOk o m → ∃ obj, X64.emit o (X64.prepare m) X64.place = .ok obj) :
    ∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compileObj o p = .ok obj := by
  intro o p ho hp
  obtain ⟨q, hq, hok⟩ := lower_total p hp
  have hl := lin_checks o p q hp hq
  obtain ⟨obj, hobj⟩ := emit_total o _ (select_ok o _ (middle_ok o q hok hl.2) hl.1) (names_ok o p q ho hp hq)
  have hc : compileBare o p = .ok obj :=
    compileBare_ok.mpr ⟨q, hq, (intake p hp).1, (intake p hp).2, hok, hl.1, hl.2, hobj⟩
  exact ⟨obj.toObject, by rw [compileObj_bare, hc]; rfl⟩

/-- `total_of_passes`'s selection premise is discharged by lane D's
theorem as it stands (`Select.ok_of_cfgOk`), with `CfgOk := Cfg.Ok` and
`MxOk := Mx.Unit.Ok`, and its premise `middle_ok` by `middleAt_cfgOk`:
the remaining premises are the owed ones, which
`Main.total_intake` discharges for the intake. -/
example {Accepted : Ast.Program → Prop} {NamesOk : Opts → X64.Mx.Unit → Prop}
    (lower_total : ∀ p, Accepted p → ∃ q, lower p = .ok q ∧ Lc.Ok q)
    (intake : ∀ p, Accepted p → Frontend.Typed p ∧ Proof.Progress.Scoped p)
    (lin_checks : ∀ o p q, Accepted p → lower p = .ok q →
      X64.Select.ShapeExtra (middleAt o q) ∧ progExtra (middleAt o q) = true)
    (names_ok : ∀ o p q, o.TagOk → Accepted p → lower p = .ok q → NamesOk o (X64.selectFor o (middleAt o q)))
    (emit_total : ∀ o (m : X64.Mx.Unit), m.Ok → NamesOk o m →
      ∃ obj, X64.emit o (X64.prepare m) X64.place = .ok obj) :
    ∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compileObj o p = .ok obj :=
  total_of_passes lower_total intake (fun _ _ h hx => middleAt_cfgOk h hx) lin_checks
    (fun _ _ h hx => X64.Select.Select.ok_of_cfgOk h hx) names_ok emit_total

/-- `total_of_passes`'s premise `lin_checks`, for any totality premise
that implies the first slice: `ShapeExtra` and `progExtra` of the middle
end's output (`Proof.Lower.lin_checks_of_lower`, kept by SSA
construction), kept by the passes of every level (x86-64's
`Opt.X64Keeps`, `Opt.middleAt_x64`). -/
theorem lin_checks_of_slice {Accepted : Ast.Program → Prop} (h : ∀ p, Accepted p → Frontend.Slice.InSlice p) :
    ∀ o p q, Accepted p → lower p = .ok q →
      X64.Select.ShapeExtra (middleAt o q) ∧ progExtra (middleAt o q) = true :=
  fun o p _ hp hq => let h := Proof.Lower.lin_checks_of_lower (h p hp) hq
    Proof.Opt.middleAt_x64 o (Proof.Ssa.ssa_shapeExtra (Proof.Opt.shapeExtra_prune h.1))
      (Proof.Ssa.ssa_progExtra (Proof.Opt.progExtra_prune h.1 h.2))

end VerifiedCC.Main
