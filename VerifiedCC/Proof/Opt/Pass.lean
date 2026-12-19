/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Proof.Opt.Refines
import VerifiedCC.IR.Cfg.Lts
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.Bridge.Inv

/-!
# The pass contract

docs/design/OPT.md, section 2.1. What a middle-end pass (`Opt.Pass`,
`VerifiedCC/Compile/Opt/Pass.lean`) must prove to join the schedule
(`Pass.Correct`), and the schedule's guarantee from it
(`run_refines`).

* `Pre`: what every pass may assume of each unit and must keep: `Cfg.Ok`,
  the blocks' parameters without duplicates, `ProgCommon`, the
  target-independent part of `Bridge.ProgOk`, and the slot discipline
  (`SlotDisc`, section 2.2, `Compile/Opt/Slots.lean`), which gives
  `Bridge.FreshAllocs'` (`Proof/Opt/Slots.lean`).
* `Header`: a function's name, signature, slots and parameters (F7),
  which a pass keeps.
* `Refs` and `Foreign`: the references a unit's blocks make, which a pass
  may not add to (emission's totality reads them), and the foreign
  symbols among them, which a pass keeps (the link's imports).
* `Start`: the startup memory's facts a pass may use.
* `ModelOnly`: the failures `Opt.Refines`' escapes may not use
  (`Proof/Opt/Refines.lean`). Until the classification of the model's
  failures lands (PR 1b-ii), every failure counts as model-only, so a
  pass's proof may not use the source's undefined behaviour as an escape
  (a target behaviour differing from the source's after a prefix where
  the source reaches undefined behaviour). An exact match, a target
  `ub tr` matched by the source's own `ub tr`, is no escape and stays
  allowed; it may also drop a source behaviour ending in undefined
  behaviour when the target's behaviours have other permitted witnesses.
* `Some`: a pass applied to some of the units of a link (mixed levels).
* `Pass.Correct`: the contract. `schedule_correct`: every pass of the
  schedule meets it. `run_refines`: the schedule, each unit at its own
  level, refines its input: `Sem.Refines` unconditionally (the conjunct
  `Main/Compose.lean` consumes), and `Opt.Refines ModelOnly` under
  `NoModelOnly` of the input.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-! ## The headers (F7) -/

/-- A function's header: its name, signature, slots and parameters. -/
def Header (f : Func) : SymRef × Sig × List SlotDecl × List (SlotId × Sty) :=
  (f.name, f.sig, f.slots, f.params)

/-! ## What every pass may assume and must keep -/

/-- The target-independent part of `Bridge.ProgOk` for one unit: slots
of positive size, calls agreeing with their signatures, and returned
values of the function's result type. (The x86-64 frame's alignment
restriction is `progExtra`'s, the back end's.) -/
structure ProgCommon (g : Cfg.Unit) : Prop where
  slotPos : ∀ fn ∈ g.funcs, ∀ d ∈ fn.slots, 0 < d.size
  calls : ∀ fn ∈ g.funcs, ∀ l blk, (l, blk) ∈ fn.blocks → ∀ i ∈ blk.body, Bridge.CallTyped i
  rets : ∀ fn ∈ g.funcs, ∀ l blk, (l, blk) ∈ fn.blocks → Bridge.RetTyped fn blk.term

/-- **What every pass may assume of its input and must establish of its
output**: the target-independent facts the rest of the chain and
totality need. -/
structure Pre (g : Cfg.Unit) : Prop where
  ok : Cfg.Ok g
  nodup : ∀ f ∈ g.funcs, ∀ lb ∈ f.blocks, lb.2.params.Nodup
  prog : ProgCommon g
  /-- The slot discipline (section 2.2): no `alloc` finds one of its
  slots live (`freshAllocs_of_slotDisc`). -/
  slots : SlotDisc g

/-! ## References -/

/-- A reference a unit's blocks make: a call, direct (`some f`) or
indirect (`none`), with its signature; a symbol named; a slot named,
with the function naming it. -/
inductive RefKey where
  | call (callee : Option SymRef) (sig : Sig)
  | sym (g : SymRef)
  | slot (fn : SymRef) (s : SlotId)
  deriving DecidableEq, Repr

/-- The references of an expression, its slots named by function `fn`. -/
def exprRefs (fn : SymRef) : {t : Sty} → Expr t → List RefKey
  | _, .temp _ => []
  | _, .const _ => []
  | _, .bin _ a b => exprRefs fn a ++ exprRefs fn b
  | _, .shift _ a n => exprRefs fn a ++ exprRefs fn n
  | _, .un _ a => exprRefs fn a
  | _, .cmp _ a b => exprRefs fn a ++ exprRefs fn b
  | _, .lnot a => exprRefs fn a
  | _, .conv a => exprRefs fn a
  | _, .sym g => [.sym g]
  | _, .slot s => [.slot fn s]
  | _, .null => []
  | _, .fconst _ => []
  | _, .fneg a => exprRefs fn a
  | _, .fcmp _ a b => exprRefs fn a ++ exprRefs fn b
  | _, .ftruth a => exprRefs fn a
  | _, .itof a => exprRefs fn a
  | _, .ftoi a => exprRefs fn a

/-- The references of an instruction. -/
def instrRefs (fn : SymRef) : Instr → List RefKey
  | .set _ e => exprRefs fn e
  | .load _ p _ _ => exprRefs fn p
  | .store p v _ => exprRefs fn p ++ exprRefs fn v
  | .init p v _ => exprRefs fn p ++ exprRefs fn v
  | .ptrAdd _ p k _ _ => exprRefs fn p ++ exprRefs fn k
  | .ptrCmp _ _ p q => exprRefs fn p ++ exprRefs fn q
  | .ptrDiff _ p q _ => exprRefs fn p ++ exprRefs fn q
  | .ptrToInt _ p => exprRefs fn p
  | .intToPtr _ e => exprRefs fn e
  | .ptrTruth _ p => exprRefs fn p
  | .copy d s _ => exprRefs fn d ++ exprRefs fn s
  | .call _ (.direct f) sig args => .call (some f) sig :: args.flatMap fun a => exprRefs fn a.2
  | .call _ (.indirect p) sig args => .call none sig :: exprRefs fn p ++ args.flatMap fun a => exprRefs fn a.2
  | .farith _ _ a b => exprRefs fn a ++ exprRefs fn b
  | .fconv _ a => exprRefs fn a

/-- The references of a block instruction: `alloc` and `free` name
slots. -/
def instRefs (fn : SymRef) : Inst → List RefKey
  | .op i => instrRefs fn i
  | .alloc ss => ss.map (.slot fn)
  | .free ss => ss.map (.slot fn)

/-- The references of an edge's arguments. -/
def edgeRefs (fn : SymRef) (e : Edge) : List RefKey := e.args.flatMap fun a => exprRefs fn a.2

/-- The references of a terminator: return values, branch conditions,
edge arguments. -/
def termRefs (fn : SymRef) : Term → List RefKey
  | .jump e => edgeRefs fn e
  | .branch c t f => exprRefs fn c ++ edgeRefs fn t ++ edgeRefs fn f
  | .ret (some v) => exprRefs fn v.2
  | .ret none => []
  | .trap => []

/-- The references of a function's blocks. -/
def funcRefs (f : Func) : List RefKey :=
  f.blocks.flatMap fun lb => lb.2.body.flatMap (instRefs f.name) ++ termRefs f.name lb.2.term

/-- **The references a unit's blocks make.** -/
def Refs (g : Cfg.Unit) (k : RefKey) : Prop := ∃ f ∈ g.funcs, k ∈ funcRefs f

/-- How a foreign symbol is referred to: called directly (`call`, from a
`call` key), or its address named in an expression (`addr`, from a `sym`
key). They are kept apart because, on the supported PLT path, a direct
call's relocation is what makes the linker give a shared-library
function its PLT entry, and an address use need not (a direct call
beside a foreign GOT use, which gives `.plt.got`, is a documented linker
restriction: docs/design/LINKING.md). -/
inductive ForeignKind where
  | call
  | addr
  deriving DecidableEq, Repr

/-- Unit `g` defines the symbol `r`: a function or an object definition
(an object declaration, `init = none`, is not one). The symbol is the
whole reference, linkage included: an internal-linkage definition of
one spelling does not define the external symbol of that spelling. -/
def Defines (g : Cfg.Unit) (r : SymRef) : Prop :=
  (∃ f ∈ g.funcs, f.name = r) ∨ ∃ y ∈ g.globals, y.name = r ∧ y.init.isSome

/-- **The foreign references of a unit**: each symbol its blocks refer
to that it does not define, with the kind of reference. -/
def Foreign (g : Cfg.Unit) : SymRef × ForeignKind → Prop
  | (r, .call) => (∃ sig, Refs g (.call (some r) sig)) ∧ ¬ Defines g r
  | (r, .addr) => Refs g (.sym r) ∧ ¬ Defines g r

instance (g : Cfg.Unit) (r : SymRef) : Decidable (Defines g r) := by unfold Defines; infer_instance
instance (g : Cfg.Unit) (k : RefKey) : Decidable (Refs g k) := by unfold Refs; infer_instance
instance (g : Cfg.Unit) (r : SymRef) : Decidable (Foreign g (r, .addr)) := by unfold Foreign; infer_instance

/-- `Foreign g (r, .call)`, decided. -/
def foreignCallB (g : Cfg.Unit) (r : SymRef) : Bool :=
  g.funcs.any (fun f => (funcRefs f).any fun | .call (some r') _ => r' == r | _ => false) && !decide (Defines g r)

theorem foreignCallB_iff (g : Cfg.Unit) (r : SymRef) :
    foreignCallB g r = true ↔ Foreign g (r, .call) := by
  simp only [foreignCallB, Foreign, Refs, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨f, hf, k, hk, hm⟩, hd⟩
    refine ⟨?_, hd⟩
    match k, hm with
    | .call (some r') sig, hm =>
      simp only [beq_iff_eq] at hm
      subst hm
      exact ⟨sig, f, hf, hk⟩
  · rintro ⟨⟨sig, f, hf, hk⟩, hd⟩
    exact ⟨⟨f, hf, .call (some r) sig, hk, by simp⟩, hd⟩

/-! ## The startup memory -/

/-- A function with its blocks dropped: its header (`Header`) and an
entry label of 0. -/
def funcHead (f : Func) : Func := { f with entry := 0, blocks := [] }

/-- A unit with its functions' blocks dropped. -/
def unitHead (g : Cfg.Unit) : Cfg.Unit := { g with funcs := g.funcs.map funcHead }

theorem funcHead_eq {f f' : Func} (h : Header f = Header f') : funcHead f = funcHead f' := by
  cases f; cases f'
  simp only [Header, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The startup facts** a pass may use, which `Main/Compose.lean`
derives from the bridge's initial relation and `C.InitMem` when it links
the chain over `run_refines` (`Main.start_of_initRel`): each symbol's block has an entry in the block
table, below `m₀.next` (an entry, not a live block: `Mem.free` keeps it), no block exists at or above it (so no `alloc` reuses a
symbol's block), and a function block's kind names its unit and
function, or no unit for a foreign function (`Bridge.FunKindOK`). They
are stated of the units' headers (`unitHead`), which every pass
keeps, so they hold of every pass's input (`Start.of_some`). -/
structure Start (gs : List Cfg.Unit) (m₀ : C.Mem) : Prop where
  sym : ∀ s b, Bridge.genvOf (gs.map unitHead) s = some b → (m₀.blocks b).isSome ∧ b < m₀.next
  noOther : ∀ b, m₀.next ≤ b → m₀.blocks b = none
  funs : ∀ b blk uo x, m₀.blocks b = some blk → blk.kind = .function uo x →
    ∃ s, Bridge.genvOf (gs.map unitHead) s = some b ∧ Bridge.FunKindOK (gs.map unitHead) s uo x

/-! ## Model-only failures -/

/-- **The model-only failures**, as the states their failing step is
taken from: every one, until the classification of the model's
failures against the admitted source profile lands (PR 1b-ii, before the
first pass whose proof escapes through a source failure;
docs/design/OPT.md, section 2.1). So `Opt.Refines ModelOnly` permits no
escape through undefined behaviour of the source, only through an
environment contract violation. -/
def ModelOnly (_ : Cfg.State × List C.Event) : Prop := True

/-! ## The contract -/

/-- **A pass applied to some of the units of a link**: each unit is
either left as it is or transformed (mixed levels). -/
inductive _root_.VerifiedCC.Compile.Opt.Pass.Some (P : Pass) : List Cfg.Unit → List Cfg.Unit → Prop
  | nil : P.Some [] []
  | keep {g gs gs'} : P.Some gs gs' → P.Some (g :: gs) (g :: gs')
  | apply {g gs gs'} : P.Some gs gs' → P.Some (g :: gs) (P.unit g :: gs')

/-- **The pass contract** (docs/design/OPT.md, section 2.1). -/
structure _root_.VerifiedCC.Compile.Opt.Pass.Correct (P : Pass) : Prop where
  /-- F7: the header of every function is kept. -/
  header : ∀ g f, Header (P.func g f) = Header f
  /-- `Pre` is kept. -/
  pre : ∀ g, Pre g → Pre (P.unit g)
  /-- Emission's checks read only references the input already had. -/
  refs : ∀ g k, Refs (P.unit g) k → Refs g k
  /-- The foreign references present in the input are kept. -/
  imports : ∀ g k, Foreign g k → Foreign (P.unit g) k
  /-- No pass assumes SSA of the non-floating temporaries until M2
  defines it (`Cfg.SsaInt`) and the contract takes it. -/
  noSsa : P.needsSsa = false
  /-- **The new link of the chain**, for every mixture of levels. -/
  correct : ∀ gs gs' E m₀, (∀ g ∈ gs, Pre g) → Start gs m₀ → P.Some gs gs' →
    Opt.Refines ModelOnly (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])

/-- **Every pass of the schedule meets the contract.** -/
theorem schedule_correct : ∀ P ∈ schedule, P.Correct := by
  intro P h; simp [schedule] at h

/-! ## The schedule's guarantee -/

/-- A pass keeps the units' headers. -/
theorem _root_.VerifiedCC.Compile.Opt.Pass.unitHead_unit {P : Pass} (hP : P.Correct) (g : Cfg.Unit) :
    unitHead (P.unit g) = unitHead g := by
  simp only [unitHead, Pass.unit, List.map_map]
  congr 2
  funext f
  exact funcHead_eq (hP.header g f)

theorem _root_.VerifiedCC.Compile.Opt.Pass.headers_some {P : Pass} (hP : P.Correct) {gs gs' : List Cfg.Unit} (h : P.Some gs gs') :
    gs'.map unitHead = gs.map unitHead := by
  induction h with
  | nil => rfl
  | keep _ ih => simp [ih]
  | apply _ ih => simp [ih, Pass.unitHead_unit hP]

/-- The startup facts hold of every pass's input. -/
theorem Start.of_some {P : Pass} (hP : P.Correct) {gs gs' : List Cfg.Unit} {m₀ : C.Mem}
    (h : P.Some gs gs') (hs : Start gs m₀) : Start gs' m₀ := by
  have := Pass.headers_some hP h
  exact ⟨by rw [this]; exact hs.sym, hs.noOther, by rw [this]; exact hs.funs⟩

/-- The units the passes `ps` give for a unit at options `o`: those of
`o`'s level, in order. -/
def runOn (ps : List Pass) (o : Opts) (g : Cfg.Unit) : Cfg.Unit :=
  (passesAt ps o.optLevel).foldl (fun g P => P.unit g) g

theorem run_eq_runOn (o : Opts) (g : Cfg.Unit) : (Opt.run o g).1 = runOn schedule o g :=
  runPasses_fst _ g

theorem runOn_nil (o : Opts) (g : Cfg.Unit) : runOn [] o g = g := rfl

theorem runOn_append (qs : List Pass) (P : Pass) (o : Opts) (g : Cfg.Unit) :
    runOn (qs ++ [P]) o g = if P.levels.contains o.optLevel then P.unit (runOn qs o g) else runOn qs o g := by
  unfold runOn passesAt
  rw [List.filter_append, List.foldl_append]
  by_cases h : P.levels.contains o.optLevel <;> simp [h]

/-- One more pass, on the units of its level: a pass applied to some of
them. -/
theorem some_runOn (qs : List Pass) (P : Pass) :
    ∀ us : List (Opts × Cfg.Unit),
      P.Some (us.map fun p => runOn qs p.1 p.2) (us.map fun p => runOn (qs ++ [P]) p.1 p.2)
  | [] => .nil
  | (o, g) :: us => by
    simp only [List.map_cons]
    rw [runOn_append qs P o g]
    split
    · exact .apply (some_runOn qs P us)
    · exact .keep (some_runOn qs P us)

/-- **The schedule's guarantee**, for passes `ps` that meet the contract
and units `us`, each at its own level: the passes' output refines their
input (`Sem.Refines`), and, when no model-only failure is reachable from
the input, with genuine escapes (`Opt.Refines`). `Pre` holds of every
output unit. -/
theorem runOn_refines (ps : List Pass) (hps : ∀ P ∈ ps, P.Correct) (us : List (Opts × Cfg.Unit))
    (E : C.EnvSpec) (m₀ : C.Mem) (hpre : ∀ p ∈ us, Pre p.2) (hst : Start (us.map (·.2)) m₀) :
    (∀ p ∈ us, Pre (runOn ps p.1 p.2)) ∧
      Sem.Refines (Cfg.lts (us.map fun p => runOn ps p.1 p.2) E) (.wait [] m₀, [])
        (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) ∧
      (NoModelOnly (Cfg.lts (us.map (·.2)) E) ModelOnly (.wait [] m₀, []) →
        Opt.Refines ModelOnly (Cfg.lts (us.map fun p => runOn ps p.1 p.2) E) (.wait [] m₀, [])
          (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, [])) := by
  obtain ⟨rs, rfl⟩ : ∃ rs, ps = rs.reverse := ⟨ps.reverse, by simp⟩
  induction rs with
  | nil =>
    simp only [List.reverse_nil, runOn_nil]
    exact ⟨hpre, Sem.Refines.refl _ _, fun _ => Opt.Refines.refl _ _ _⟩
  | cons P rs ih =>
    rw [List.reverse_cons] at hps ⊢
    generalize rs.reverse = qs at ih hps ⊢
    have hP : P.Correct := hps P (by simp)
    obtain ⟨hpre', hr, ho⟩ := ih fun Q hQ => hps Q (by simp [hQ])
    have hsome := some_runOn qs P us
    -- The pass's input: `Pre` of every unit, and the startup facts.
    have hpreIn : ∀ g ∈ us.map (fun p => runOn qs p.1 p.2), Pre g := by
      intro g hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      exact hpre' p hp
    have hstIn : Start (us.map fun p => runOn qs p.1 p.2) m₀ := by
      -- The headers of the units are the input's through every pass.
      have hh : ∀ (rs : List Pass), (∀ Q ∈ rs, Q.Correct) →
          (us.map fun p => runOn rs p.1 p.2).map unitHead = (us.map (·.2)).map unitHead := by
        intro rs hrs
        obtain ⟨ts, rfl⟩ : ∃ ts, rs = ts.reverse := ⟨rs.reverse, by simp⟩
        induction ts with
        | nil => simp [runOn_nil]
        | cons Q ts ihr =>
          rw [List.reverse_cons] at hrs ⊢
          generalize ts.reverse = rs at ihr hrs ⊢
          rw [← ihr fun R hR => hrs R (by simp [hR])]
          exact Pass.headers_some (hrs Q (by simp)) (some_runOn rs Q us)
      have := hh qs fun Q hQ => hps Q (by simp [hQ])
      exact ⟨by rw [this]; exact hst.sym, hst.noOther, by rw [this]; exact hst.funs⟩
    have hc := hP.correct _ _ E m₀ hpreIn hstIn hsome
    refine ⟨?_, hc.refines.trans hr, fun hn => hc.trans (ho hn) hn⟩
    intro p hp
    rw [runOn_append]
    split
    · exact hP.pre _ (hpre' p hp)
    · exact hpre' p hp

/-- **`Opt.run_refines`**: the schedule, each unit at its own level
(`Opt.run`), refines its input. -/
theorem run_refines (us : List (Opts × Cfg.Unit)) (E : C.EnvSpec) (m₀ : C.Mem)
    (hpre : ∀ p ∈ us, Pre p.2) (hst : Start (us.map (·.2)) m₀) :
    (∀ p ∈ us, Pre (Opt.run p.1 p.2).1) ∧
      Sem.Refines (Cfg.lts (us.map fun p => (Opt.run p.1 p.2).1) E) (.wait [] m₀, [])
        (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) ∧
      (NoModelOnly (Cfg.lts (us.map (·.2)) E) ModelOnly (.wait [] m₀, []) →
        Opt.Refines ModelOnly (Cfg.lts (us.map fun p => (Opt.run p.1 p.2).1) E) (.wait [] m₀, [])
          (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, [])) := by
  simp only [run_eq_runOn]
  exact runOn_refines schedule schedule_correct us E m₀ hpre hst

end VerifiedCC.Proof.Opt
