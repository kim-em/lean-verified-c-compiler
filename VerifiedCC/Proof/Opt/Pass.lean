/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Schedule
import VerifiedCC.Compile.Opt.Refs
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Proof.Opt.Refines
import VerifiedCC.Proof.Opt.ModelOnly
import VerifiedCC.IR.Cfg.Lts
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.Ssa
import VerifiedCC.Bridge.Inv

/-!
# The pass contract

docs/design/OPT.md, section 2.1. What a middle-end pass (`Opt.Pass`,
`VerifiedCC/Compile/Opt/Pass.lean`) must prove to join the schedule
(`Pass.Correct`), and the guarantee of passes that meet it
(`runOn_refines`; for the schedule, `run_refines` in
`Proof/Opt/Schedule.lean`).

* `Pre`: what every pass may assume of each unit and must keep: `Cfg.Ok`,
  the blocks' parameters without duplicates, `ProgCommon`, the
  target-independent part of `Bridge.ProgOk`, and the slot discipline
  (`SlotDisc`, section 2.2, `Compile/Opt/Slots.lean`), which gives
  `Bridge.FreshAllocs'` (`Proof/Opt/Slots.lean`).
* `Header`: a function's name, signature, slots, dynamic slots, object
  tables, parameters, temp entry parameter, size of a result returned
  in memory and variadic record (F7),
  which a pass keeps.
* `Refs` and `Foreign`: the references a unit's blocks make, which a pass
  may not add to (emission's totality reads them), and the foreign
  symbols among them with the unit's import witnesses
  (`Cfg.Unit.imports`), which a pass keeps (the link's imports): the
  references' pairs by the witness plan (`Opt.ForeignRef`,
  `Proof/Opt/Plan.lean`), the import witnesses by carrying the unit's
  field (`Pass.unit_imports`).
* `Start`: the startup memory's facts a pass may use.
* `ModelOnly gs`: the states from which a step into undefined behaviour
  is one `Opt.Refines`' escapes may not use (`Proof/Opt/Refines.lean`):
  every state but the genuine ones (`Proof/Opt/ModelOnly.lean`), those
  with an operand in a listed case among the operands a successful step
  of their next instruction or terminator needs (for a branch, its
  condition, or the taken edge's arguments once it has a truth value),
  whatever else fails in the step,
  selected integer operators' undefined cases on determinate operands
  within their types' ranges (signed `INT_MIN % -1`, among others, is
  left out). An exact match, a target `ub tr`
  matched by the source's own `ub tr`, is no escape and is always
  allowed.
* `Some`: a pass applied to some of the units of a link (mixed levels);
  `Some.apply` asks that the input unit it transforms be in SSA of its
  non-floating temporaries (`Cfg.SsaInt`) if the pass needs it
  (`needsSsa`).
* `Pass.Correct`: the contract. `runOn_refines`: passes that meet it,
  each unit at its own level, refine their input: `Sem.Refines`
  unconditionally, and `Opt.Refines (ModelOnly gs)` under `NoModelOnly`
  of the input, for `gs` the input units. The schedule's instances
  (`schedule_correct`, `run_refines`, the conjunct `Main/Compose.lean`
  consumes) are in `Proof/Opt/Schedule.lean`, which imports each pass's
  proof.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-! ## The headers (F7) -/

/-- A function's header: its name, signature, slots, object tables (`Func.tables`, the
slots' declared types' tables), dynamic slots, parameters, temp entry
parameter (`Func.resParam`), size of a result returned in memory
(`Func.resBytes`) and variadic record (`Func.va`). -/
def Header (f : Func) :
    SymRef × Sig × List SlotDecl × ObjTables × List DynDecl × List (SlotId × Sty) × Option ATemp × Option Nat ×
      Option (Nat × Nat × Nat) :=
  (f.name, f.sig, f.slots, f.tables, f.dyns, f.params, f.resParam, f.resBytes, f.va)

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

/-! ## References

The references of code (`RefKey`, `exprRefs`, `instRefs`, `termRefs`,
`funcRefs`) are in `Compile/Opt/Refs.lean`, which the passes' code uses. -/

/-- **The references a unit's blocks make.** -/
def Refs (g : Cfg.Unit) (k : RefKey) : Prop := ∃ f ∈ g.funcs, k ∈ funcRefs f

/-- Unit `g` defines the symbol `r`: a function or an object definition
(an object declaration, `init = none`, is not one). The symbol is the
whole reference, linkage included: an internal-linkage definition of
one spelling does not define the external symbol of that spelling. -/
def Defines (g : Cfg.Unit) (r : SymRef) : Prop :=
  (∃ f ∈ g.funcs, f.name = r) ∨ ∃ y ∈ g.globals, y.name = r ∧ y.init.isSome

/-- **The foreign references of a unit**: each symbol its blocks refer
to that it does not define, with the kind of reference, and each pair of
its import witnesses (`Cfg.Unit.imports`, a reference only blocks a
prune removed made, docs/design/VLA.md section 4.3) to a symbol it does
not define. A pass keeps them all (`Pass.Correct.imports`). -/
def Foreign (g : Cfg.Unit) : SymRef × ForeignKind → Prop
  | (r, .call) => ((∃ sig, Refs g (.call (some r) sig)) ∨ (r, .call) ∈ g.imports) ∧ ¬ Defines g r
  | (r, .addr) => (Refs g (.sym r) ∨ (r, .addr) ∈ g.imports) ∧ ¬ Defines g r

instance (g : Cfg.Unit) (r : SymRef) : Decidable (Defines g r) := by unfold Defines; infer_instance
instance (g : Cfg.Unit) (k : RefKey) : Decidable (Refs g k) := by unfold Refs; infer_instance
instance (g : Cfg.Unit) (r : SymRef) : Decidable (Foreign g (r, .addr)) := by unfold Foreign; infer_instance

/-- `Foreign g (r, .call)`, decided. -/
def foreignCallB (g : Cfg.Unit) (r : SymRef) : Bool :=
  (g.funcs.any (fun f => (funcRefs f).any fun | .call (some r') _ => r' == r | _ => false) ||
    g.imports.contains (r, .call)) && !decide (Defines g r)

theorem foreignCallB_iff (g : Cfg.Unit) (r : SymRef) :
    foreignCallB g r = true ↔ Foreign g (r, .call) := by
  simp only [foreignCallB, Foreign, Refs, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨f, hf, k, hk, hm⟩ | hi, hd⟩
    · refine ⟨.inl ?_, hd⟩
      match k, hm with
      | .call (some r') sig, hm =>
        simp only [beq_iff_eq] at hm
        subst hm
        exact ⟨sig, f, hf, hk⟩
    · exact ⟨.inr hi, hd⟩
  · rintro ⟨⟨sig, f, hf, hk⟩ | hi, hd⟩
    · exact ⟨.inl ⟨f, hf, .call (some r) sig, hk, by simp⟩, hd⟩
    · exact ⟨.inr hi, hd⟩

/-! ## The startup memory -/

/-- A function with its blocks dropped: its header (`Header`) without
its dynamic slots, which a prune (`Cfg.prune`) may drop with the blocks
that named them, and an entry label of 0, without its source positions
(`pos`, `declPos`: annotations `Header` leaves out). What the startup
facts read (`Start`): symbols and function blocks. -/
def funcHead (f : Func) : Func := { f with dyns := [], entry := 0, blocks := [], pos := [], declPos := none }

/-- A unit with its functions' blocks dropped, and its import witnesses,
which a prune adds. -/
def unitHead (g : Cfg.Unit) : Cfg.Unit := { g with funcs := g.funcs.map funcHead, imports := [] }

/-- The units' symbols are their headers'. -/
theorem syms_heads (gs : List Cfg.Unit) : Cfg.syms (gs.map unitHead) = Cfg.syms gs := by
  simp only [Cfg.syms, List.zipIdx_map, List.flatMap_map]; rfl

theorem funcHead_eq {f f' : Func} (h : Header f = Header f') : funcHead f = funcHead f' := by
  cases f; cases f'
  simp only [Header, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- No byte of a startup object, below its size, holds a fragment of a
pointer to a block not yet allocated (at or above `m₀.next`): an `alloc`
takes a block identifier there, so no startup byte aliases a block the
program allocates later (#1578(i); slot promotion's privacy). Bytes past
an environment object's end and a function block's bytes are not
constrained (`C.InitMem.fragsWhole` admits any `.whole` fragment
there; a unit object's or string's whole contents are its
initialiser's): no `Cfg`
rule reads them (`Proof/Opt/PromotePriv.lean`,
`Proof/Opt/PromotePrivState.lean`; docs/design/OPT.md, M3). The C
level's inline-assembly precondition can see them, through its view
(`Mem.envView`, `AsmContract.pre`); `Cfg` has no such rule. -/
def NoFuture (m₀ : C.Mem) : Prop :=
  ∀ b blk i p k b', m₀.blocks b = some blk → blk.isObject = true → i < blk.size →
    blk.contents i = .frag p k → C.Mem.PtrBlock p b' → b' < m₀.next

/-- **The startup facts** a pass may use, which `Main/Compose.lean`
derives from the bridge's initial relation and `C.InitMem` when it links
the chain over `run_refines` (`Main.start_of_initRel`): each symbol's block has an entry in the block
table, below `m₀.next` (an entry, not a live block: `Mem.free` keeps it), no block exists at or above it (so no `alloc` reuses a
symbol's block), and a function block's kind names its unit and
function, or no unit for a foreign function (`Bridge.FunKindOK`), and
no startup object's byte in range points to a block not yet allocated
(`NoFuture`, from `C.InitMem`: `noFuture_of_initMem`), and a function
block has size at most 1 (`funSmall`, from `C.InitBlock`:
`funSmall_of_initMem`; no word of 8 bytes in range is in one, so the
sharing closure reads none of its bytes). They
are stated of the units' headers (`unitHead`), which every pass
keeps, so they hold of every pass's input (`Start.of_some`). -/
structure Start (gs : List Cfg.Unit) (m₀ : C.Mem) : Prop where
  sym : ∀ s b, Bridge.genvOf (gs.map unitHead) s = some b → (m₀.blocks b).isSome ∧ b < m₀.next
  noOther : ∀ b, m₀.next ≤ b → m₀.blocks b = none
  funs : ∀ b blk uo x, m₀.blocks b = some blk → blk.kind = .function uo x →
    ∃ s, Bridge.genvOf (gs.map unitHead) s = some b ∧ Bridge.FunKindOK (gs.map unitHead) s uo x
  noFuture : NoFuture m₀
  funSmall : ∀ b blk, m₀.blocks b = some blk → blk.isObject = false → blk.size ≤ 1

/-! ## The contract -/

/-- **A pass applied to some of the units of a link**: each unit is
either left as it is or transformed (mixed levels), and a unit selected
for transformation is in SSA of its non-floating temporaries
(`Cfg.SsaInt`) if the pass needs it. -/
inductive _root_.VerifiedCC.Compile.Opt.Pass.Some (P : Pass) : List Cfg.Unit → List Cfg.Unit → Prop
  | nil : P.Some [] []
  | keep {g gs gs'} : P.Some gs gs' → P.Some (g :: gs) (g :: gs')
  | apply {g gs gs'} : P.Some gs gs' → (P.needsSsa = true → Cfg.SsaInt g) → P.Some (g :: gs) (P.unit g :: gs')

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
  /-- SSA of the non-floating temporaries (`Cfg.SsaInt`) of an input with
  `Pre` is kept, by every pass, including those that do not need it. -/
  keepsSsa : ∀ g, Pre g → Cfg.SsaInt g → Cfg.SsaInt (P.unit g)
  /-- **The new link of the chain**, for every mixture of levels. -/
  correct : ∀ gs gs' E m₀, (∀ g ∈ gs, Pre g) → Start gs m₀ → P.Some gs gs' →
    Opt.Refines (ModelOnly gs) (Cfg.lts gs' E) (.wait [] m₀, []) (Cfg.lts gs E) (.wait [] m₀, [])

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
  | apply _ _ ih => simp [ih, Pass.unitHead_unit hP]

/-- The startup facts hold of every pass's input. -/
theorem Start.of_some {P : Pass} (hP : P.Correct) {gs gs' : List Cfg.Unit} {m₀ : C.Mem}
    (h : P.Some gs gs') (hs : Start gs m₀) : Start gs' m₀ := by
  have := Pass.headers_some hP h
  exact ⟨by rw [this]; exact hs.sym, hs.noOther, by rw [this]; exact hs.funs, hs.noFuture, hs.funSmall⟩

/-- The units the passes `ps` give for a unit at options `o`: those of
`o`'s level, in order. -/
def runOn (ps : List Pass) (o : Opts) (g : Cfg.Unit) : Cfg.Unit :=
  (passesAt ps o.optLevel).foldl (fun g P => P.unit g) g

theorem run_eq_runOn (o : Opts) (g : Cfg.Unit) : (Opt.run o g).1 = runOn schedule o g :=
  runPasses_fst _ g

/-- **Every pass of the schedule keeps every function's header**, from
the passes' definitions alone (`Pass.Correct.header` of each pass gives
it too). It supplies `header_runFunc_middle` (`Proof/Opt/Post.lean`) and
the header facts of the passes' output that depend on it, apart from
each pass's proof, so that a pass's proof may use those facts and the
schedule's guarantee (`Proof/Opt/Schedule.lean`) may import every
pass's proof. A pass whose header preservation is not by unfolding
its `run` needs its own case here. -/
theorem schedule_header : ∀ P ∈ schedule, ∀ g f, Header (P.func g f) = Header f := by
  intro P h g f
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp only [Pass.func, promote, fold, cmpbr] <;> split <;> (try split) <;> rfl

theorem runOn_nil (o : Opts) (g : Cfg.Unit) : runOn [] o g = g := rfl

theorem runOn_append (qs : List Pass) (P : Pass) (o : Opts) (g : Cfg.Unit) :
    runOn (qs ++ [P]) o g = if P.levels.contains o.optLevel then P.unit (runOn qs o g) else runOn qs o g := by
  unfold runOn passesAt
  rw [List.filter_append, List.foldl_append]
  by_cases h : P.levels.contains o.optLevel <;> simp [h]

/-- One more pass, on the units of its level: a pass applied to some
of them, given every unit after the earlier passes in SSA of its
non-floating temporaries (whether its level runs the pass or not). -/
theorem some_runOn (qs : List Pass) (P : Pass) :
    ∀ us : List (Opts × Cfg.Unit), (∀ p ∈ us, Cfg.SsaInt (runOn qs p.1 p.2)) →
      P.Some (us.map fun p => runOn qs p.1 p.2) (us.map fun p => runOn (qs ++ [P]) p.1 p.2)
  | [], _ => .nil
  | (o, g) :: us, hs => by
    simp only [List.map_cons]
    rw [runOn_append qs P o g]
    have hs' : ∀ p ∈ us, Cfg.SsaInt (runOn qs p.1 p.2) := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    split
    · exact .apply (some_runOn qs P us hs') fun _ => hs (o, g) List.mem_cons_self
    · exact .keep (some_runOn qs P us hs')

/-- Passes that meet the contract keep `Cfg.SsaInt` of an input with
`Pre` (which each keeps, for the next). -/
theorem foldl_ssaInt : ∀ (ps : List Pass), (∀ P ∈ ps, P.Correct) → ∀ g, Pre g → Cfg.SsaInt g →
    Cfg.SsaInt (ps.foldl (fun g P => P.unit g) g)
  | [], _, _, _, h => h
  | P :: ps, hps, g, hp, h =>
    foldl_ssaInt ps (fun Q hQ => hps Q (List.mem_cons_of_mem _ hQ)) _ ((hps P List.mem_cons_self).pre g hp)
      ((hps P List.mem_cons_self).keepsSsa g hp h)

theorem runOn_ssaInt (ps : List Pass) (hps : ∀ P ∈ ps, P.Correct) (o : Opts) {g : Cfg.Unit} (hp : Pre g)
    (h : Cfg.SsaInt g) : Cfg.SsaInt (runOn ps o g) :=
  foldl_ssaInt _ (fun P hP => hps P (List.mem_filter.mp hP).1) g hp h

/-- **The schedule's guarantee**, for passes `ps` that meet the contract
and units `us`, each at its own level and in SSA of its non-floating
temporaries (`Cfg.SsaInt`): the passes' output refines their
input (`Sem.Refines`), and, when no model-only failure is reachable from
the input, with genuine escapes (`Opt.Refines`). `Pre` holds of every
output unit. -/
theorem runOn_refines (ps : List Pass) (hps : ∀ P ∈ ps, P.Correct) (us : List (Opts × Cfg.Unit))
    (E : C.EnvSpec) (m₀ : C.Mem) (hpre : ∀ p ∈ us, Pre p.2) (hssa : ∀ p ∈ us, Cfg.SsaInt p.2)
    (hst : Start (us.map (·.2)) m₀) :
    (∀ p ∈ us, Pre (runOn ps p.1 p.2)) ∧
      Sem.Refines (Cfg.lts (us.map fun p => runOn ps p.1 p.2) E) (.wait [] m₀, [])
        (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) ∧
      (NoModelOnly (Cfg.lts (us.map (·.2)) E) (ModelOnly (us.map (·.2))) (.wait [] m₀, []) →
        Opt.Refines (ModelOnly (us.map (·.2))) (Cfg.lts (us.map fun p => runOn ps p.1 p.2) E) (.wait [] m₀, [])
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
    have hsome := some_runOn qs P us fun p hp =>
      runOn_ssaInt qs (fun Q hQ => hps Q (by simp [hQ])) p.1 (hpre p hp) (hssa p hp)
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
          exact Pass.headers_some (hrs Q (by simp)) (some_runOn rs Q us fun p hp =>
            runOn_ssaInt rs (fun R hR => hrs R (by simp [hR])) p.1 (hpre p hp) (hssa p hp))
      have := hh qs fun Q hQ => hps Q (by simp [hQ])
      exact ⟨by rw [this]; exact hst.sym, hst.noOther, by rw [this]; exact hst.funs, hst.noFuture, hst.funSmall⟩
    have hc := hP.correct _ _ E m₀ hpreIn hstIn hsome
    refine ⟨?_, hc.refines.trans hr, fun hn => hc.trans (ho hn) hn⟩
    intro p hp
    rw [runOn_append]
    split
    · exact hP.pre _ (hpre' p hp)
    · exact hpre' p hp

/-- Passes that meet the contract keep `Pre`. -/
theorem foldl_pre : ∀ (ps : List Pass), (∀ P ∈ ps, P.Correct) → ∀ g, Pre g → Pre (ps.foldl (fun g P => P.unit g) g)
  | [], _, _, h => h
  | P :: ps, hps, g, h =>
    foldl_pre ps (fun Q hQ => hps Q (List.mem_cons_of_mem _ hQ)) _ ((hps P List.mem_cons_self).pre g h)

/-- Passes that meet the contract add no reference (`Pass.Correct.refs`). -/
theorem foldl_refs : ∀ (ps : List Pass), (∀ P ∈ ps, P.Correct) → ∀ g k,
    Refs (ps.foldl (fun g P => P.unit g) g) k → Refs g k
  | [], _, _, _, h => h
  | P :: ps, hps, g, k, h =>
    (hps P List.mem_cons_self).refs g k (foldl_refs ps (fun Q hQ => hps Q (List.mem_cons_of_mem _ hQ)) _ k h)

theorem runOn_pre (ps : List Pass) (hps : ∀ P ∈ ps, P.Correct) (o : Opts) {g : Cfg.Unit} (h : Pre g) :
    Pre (runOn ps o g) :=
  foldl_pre _ (fun P hP => hps P (List.mem_filter.mp hP).1) g h

theorem runOn_refs (ps : List Pass) (hps : ∀ P ∈ ps, P.Correct) (o : Opts) {g : Cfg.Unit} {k : RefKey}
    (h : Refs (runOn ps o g) k) : Refs g k :=
  foldl_refs _ (fun P hP => hps P (List.mem_filter.mp hP).1) g k h

end VerifiedCC.Proof.Opt
