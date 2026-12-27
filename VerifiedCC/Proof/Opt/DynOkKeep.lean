/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.DynOk
import VerifiedCC.Proof.Opt.ExprMap
import VerifiedCC.Proof.Opt.Fold
import VerifiedCC.Proof.Ssa.Construct
import VerifiedCC.Proof.Ssa.Form

/-!
# SSA construction and constant folding keep `Cfg.DynOk`

Milestone 9, docs/design/VLA.md section 6. `Cfg.DynOk` reads a function's
dynamic slots, its blocks' dynamic sites, the stacks along each body
(`DynOk.bodyStep`: the slots each instruction's operands name, and its
kind), each terminator's uses, edge targets and `first`, and the
reachable labels. A rewrite of each block that keeps all of these
(`KeepsDyn`) keeps `DynOk`, with the same stack map (`dynOk_mapBlocks`).

* An expression rewrite that keeps every expression's references
  (`Compile.Opt.mapFunc`, as constant folding, `exprRefs_foldRw`) keeps
  them: `dynOk_mapFunc`, `dynOk_fold`.
* SSA construction renames temporaries, which name no slot, and adds
  edge arguments that are temporaries (`Ssa.rwBlock`); before that it
  may add a fresh entry block with an empty body jumping to the old entry
  (`Ssa.addEntry`), entered at the empty stack: `dynOk_ssaFunc`, for a
  well-formed function (`Cfg.FuncOk`: no edge targets the fresh label).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile

/-! ## Rewriting each block -/

theorem reachable_succ' {f : Func} {l : IR.Label} (hl : Reachable f l) {b : Block} (hb : f.block l = some b)
    {e : Edge} (he : e ∈ b.term.edges) : Reachable f e.target := by
  obtain ⟨ls, hp⟩ := hl
  exact ⟨_, .step hp ⟨b, hb, e, he, rfl⟩⟩

/-- A function with each block `b` at label `l` replaced by `φ l b`. -/
def mapBlocks (φ : IR.Label → Block → Block) (f : Func) : Func :=
  { f with blocks := f.blocks.map fun lb => (lb.1, φ lb.1 lb.2) }

/-- **A rewrite of each block that `Cfg.DynOk` cannot see**, for the
dynamic-slot test `isD` and the function's name `fn`. -/
structure KeepsDyn (isD : SlotId → Bool) (fn : SymRef) (φ : IR.Label → Block → Block) : Prop where
  sites : ∀ l b, (φ l b).body.flatMap Inst.dynSlots = b.body.flatMap Inst.dynSlots
  isDyn : ∀ l b, (φ l b).body.any Inst.isDyn = b.body.any Inst.isDyn
  step : ∀ l b S, DynOk.bodyStep isD fn S (φ l b).body = DynOk.bodyStep isD fn S b.body
  term : ∀ l b σ S, DynOk.termOk isD fn σ S (φ l b).term = DynOk.termOk isD fn σ S b.term
  targets : ∀ l b, (φ l b).term.edges.map (·.target) = b.term.edges.map (·.target)

theorem lookup_mapBlocks (φ : IR.Label → Block → Block) :
    ∀ (bs : List (IR.Label × Block)) (l : IR.Label), (bs.map fun lb => (lb.1, φ lb.1 lb.2)).lookup l = (bs.lookup l).map (φ l)
  | [], _ => rfl
  | (l', b) :: bs, l => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : l = l'
    · subst h; simp
    · have hb : (l == l') = false := by simpa using h
      simp only [hb, lookup_mapBlocks φ bs l]

theorem block_mapBlocks (φ : IR.Label → Block → Block) (f : Func) (l : IR.Label) :
    (mapBlocks φ f).block l = (f.block l).map (φ l) :=
  lookup_mapBlocks φ f.blocks l

section
variable {φ : IR.Label → Block → Block} {f : Func}

theorem reachable_mapBlocks (hk : KeepsDyn f.isDynSlot f.name φ) {l : IR.Label} (h : Reachable (mapBlocks φ f) l) :
    Reachable f l := by
  obtain ⟨ls, hp⟩ := h
  suffices ∀ ls l, Path (mapBlocks φ f) f.entry ls l → Path f f.entry ls l from ⟨ls, this ls l hp⟩
  intro ls l hp
  induction hp with
  | refl => exact .refl
  | step _ hs ih =>
    obtain ⟨b', hb', e, he, rfl⟩ := hs
    rw [block_mapBlocks] at hb'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
    have hm : e.target ∈ (φ _ b).term.edges.map (·.target) := List.mem_map_of_mem he
    rw [hk.targets] at hm
    obtain ⟨e', he', ht⟩ := List.mem_map.1 hm
    exact .step ih ⟨b, hb, e', he', ht⟩

/-- **A rewrite `Cfg.DynOk` cannot see keeps it**, with the same stacks. -/
theorem dynOk_mapBlocks (hk : KeepsDyn f.isDynSlot f.name φ) (h : Cfg.DynOk f) : Cfg.DynOk (mapBlocks φ f) := by
  have hd : (mapBlocks φ f).hasDyn = f.hasDyn := by
    simp only [Func.hasDyn, mapBlocks, List.any_map, Function.comp_def, hk.isDyn]
  rcases h with h | ⟨hs, σ, hσ⟩
  · exact .inl (hd.trans h)
  · refine .inr ⟨fun s hs' => ?_, σ, hσ.entry, fun l b' hb' hr => ?_⟩
    · have : (mapBlocks φ f).dynSites = f.dynSites := by
        simp only [Func.dynSites, mapBlocks, List.flatMap_map, hk.sites]
      rw [this]; exact hs s hs'
    · rw [block_mapBlocks] at hb'
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
      have hok := hσ.blocks l b hb (reachable_mapBlocks hk hr)
      show DynOk.blockOk f.isDynSlot f.name σ (σ l) (φ l b) = true
      unfold DynOk.blockOk at hok ⊢
      rw [hk.step]
      split at hok
      · rename_i S' hS'; rw [hk.term]; exact hok
      · cases hok

end

/-! ## Constant folding -/

section
variable {k : (t : Sty) → Expr t → Expr t} (hk : ∀ fn t (e : Expr t), exprRefs fn (k t e) = exprRefs fn e)
include hk

theorem instUses_map (fn : SymRef) (i : Inst) :
    DynOk.instUses fn (Compile.Opt.mapInst k i) = DynOk.instUses fn i := by
  have := instRefs_map hk fn i
  cases i with
  | op i => exact congrArg slotsOf this
  | alloc | free => rfl
  | dynAlloc | alloca => simp [Compile.Opt.mapInst, DynOk.instUses, hk, List.flatMap_map]
  | callMem | endFull => rfl

theorem instStep_map (isD : SlotId → Bool) (fn : SymRef) (S : List SlotId) (i : Inst) :
    DynOk.instStep isD fn S (Compile.Opt.mapInst k i) = DynOk.instStep isD fn S i := by
  unfold DynOk.instStep
  rw [instUses_map hk fn i]
  cases i <;> rfl

theorem bodyStep_map (isD : SlotId → Bool) (fn : SymRef) :
    ∀ (S : List SlotId) (is : List Inst),
      DynOk.bodyStep isD fn S (is.map (Compile.Opt.mapInst k)) = DynOk.bodyStep isD fn S is
  | _, [] => rfl
  | S, i :: is => by
    simp only [List.map_cons, DynOk.bodyStep, instStep_map hk]
    cases DynOk.instStep isD fn S i with
    | none => rfl
    | some S' => exact bodyStep_map isD fn S' is

theorem edgeRefs_map (fn : SymRef) (e : Edge) : edgeRefs fn (Compile.Opt.mapEdge k e) = edgeRefs fn e := by
  simp [Compile.Opt.mapEdge, Compile.Opt.mapArgs, edgeRefs, hk, List.flatMap_map]

theorem termOk_map (isD : SlotId → Bool) (fn : SymRef) (σ : IR.Label → List SlotId) (S : List SlotId) (t : Term) :
    DynOk.termOk isD fn σ S (Compile.Opt.mapTerm k t) = DynOk.termOk isD fn σ S t := by
  have hu : DynOk.termUses fn (Compile.Opt.mapTerm k t) = DynOk.termUses fn t := by
    rcases t with e | ⟨c, a, b⟩ | ⟨v, first⟩ | _
    · simp only [Compile.Opt.mapTerm, DynOk.termUses, edgeRefs_map hk]
    · simp only [Compile.Opt.mapTerm, DynOk.termUses, edgeRefs_map hk, hk]
    · cases v <;> simp [Compile.Opt.mapTerm, DynOk.termUses, hk]
    · rfl
  have hf : (Compile.Opt.mapTerm k t).first = t.first := by cases t <;> rfl
  simp only [DynOk.termOk, hu, hf, mapTerm_edges, List.all_map, Function.comp_def]
  rfl

theorem keepsDyn_map (isD : SlotId → Bool) (fn : SymRef) : KeepsDyn isD fn (fun _ => Compile.Opt.mapBlock k) where
  sites l b := by
    simp only [Compile.Opt.mapBlock, List.flatMap_map]
    congr 1; funext i; cases i <;> rfl
  isDyn l b := by
    simp only [Compile.Opt.mapBlock, List.any_map, Function.comp_def]
    congr 1; funext i; cases i <;> rfl
  step l b S := bodyStep_map hk isD fn S b.body
  term l b σ S := termOk_map hk isD fn σ S b.term
  targets l b := by
    simp only [Compile.Opt.mapBlock, mapTerm_edges, List.map_map, Function.comp_def]
    rfl

/-- **An expression rewrite that keeps the references keeps `Cfg.DynOk`.** -/
theorem dynOk_mapFunc {f : Func} (h : Cfg.DynOk f) : Cfg.DynOk (Compile.Opt.mapFunc k f) :=
  dynOk_mapBlocks (φ := fun _ => Compile.Opt.mapBlock k) (keepsDyn_map hk _ _) h

end

/-- **Constant folding keeps `Cfg.DynOk`** of every function. -/
theorem dynOk_fold {g : Cfg.Unit} (h : g.DynOk) : (Compile.Opt.fold.unit g).DynOk := by
  rw [fold_unit]
  intro f hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
  exact dynOk_mapFunc (exprRefs_foldRw f₀) (h f₀ hf₀)


/-! ## SSA construction -/

section
open Compile.Ssa

theorem exprRefs_renE (r : ATemp → Nat) (fn : SymRef) : ∀ {t : Sty} (e : Expr t), exprRefs fn (renE r e) = exprRefs fn e
  | _, .temp _ | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => rfl
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => by
      simp only [renE, exprRefs, exprRefs_renE r fn a, exprRefs_renE r fn b]
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => by
      simp only [renE, exprRefs, exprRefs_renE r fn a]

theorem instrRefs_renI (u d : ATemp → Nat) (fn : SymRef) (i : IR.Instr) : instrRefs fn (renI u d i) = instrRefs fn i := by
  cases i with
  | call dst f sig args =>
    cases f <;> simp [renI, renCallee, instrRefs, renA, exprRefs_renE, List.flatMap_map]
  | _ => simp only [renI, instrRefs, exprRefs_renE]

theorem instStep_rwInst (isD : SlotId → Bool) (fn : SymRef) (N : Nat) (σ : Env) (n : Nat) (S : List SlotId) (i : Inst) :
    DynOk.instStep isD fn S (rwInst N σ n i) = DynOk.instStep isD fn S i := by
  have hu : DynOk.instUses fn (rwInst N σ n i) = DynOk.instUses fn i := by
    cases i with
    | op i => simp only [rwInst, DynOk.instUses, instrRefs_renI]
    | alloc | free => rfl
    | dynAlloc | alloca => simp only [rwInst, DynOk.instUses, exprRefs_renE, List.flatMap_map]
    | callMem _ f _ _ _ _ =>
      cases f <;> simp [rwInst, DynOk.instUses, instRefs, renCallee, renA, exprRefs_renE, List.flatMap_map]
    | endFull => rfl
  unfold DynOk.instStep
  rw [hu]
  cases i <;> rfl

theorem bodyStep_rwBody (isD : SlotId → Bool) (fn : SymRef) (N : Nat) :
    ∀ (σ : Env) (n : Nat) (S : List SlotId) (is : List Inst),
      DynOk.bodyStep isD fn S (rwBody N σ n is) = DynOk.bodyStep isD fn S is
  | _, _, _, [] => rfl
  | σ, n, S, i :: is => by
    simp only [rwBody, DynOk.bodyStep, instStep_rwInst]
    cases DynOk.instStep isD fn S i with
    | none => rfl
    | some S' => exact bodyStep_rwBody isD fn N _ _ S' is

theorem edgeRefs_rwEdge (fn : SymRef) (N : Nat) (phi : IR.Label → List ATemp) (σ : Env) (e : Edge) :
    edgeRefs fn (rwEdge N phi σ e) = edgeRefs fn e := by
  simp [rwEdge, edgeRefs, renA, exprRefs_renE, List.flatMap_map, exprRefs]

theorem termOk_rwTerm (isD : SlotId → Bool) (fn : SymRef) (N : Nat) (phi : IR.Label → List ATemp) (σ' : Env)
    (σ : IR.Label → List SlotId) (S : List SlotId) (t : Term) :
    DynOk.termOk isD fn σ S (rwTerm N phi σ' t) = DynOk.termOk isD fn σ S t := by
  have hu : DynOk.termUses fn (rwTerm N phi σ' t) = DynOk.termUses fn t := by
    rcases t with e | ⟨c, a, b⟩ | ⟨v, first⟩ | _
    · simp only [rwTerm, DynOk.termUses, edgeRefs_rwEdge]
    · simp only [rwTerm, DynOk.termUses, edgeRefs_rwEdge, exprRefs_renE]
    · cases v <;> simp [rwTerm, DynOk.termUses, renA, exprRefs_renE]
    · rfl
  have hf : (rwTerm N phi σ' t).first = t.first := by cases t <;> rfl
  simp only [DynOk.termOk, hu, hf, Proof.Ssa.edges_rwTerm, List.all_map, Function.comp_def]
  rfl

theorem keepsDyn_rwBlock (isD : SlotId → Bool) (fn : SymRef) (c : Cert) : KeepsDyn isD fn (rwBlock c) where
  sites l b := by
    simp only [rwBlock]
    generalize c.env l = σ; generalize c.baseOf l = n
    induction b.body generalizing σ n with
    | nil => rfl
    | cons i is ih => cases i <;> simp only [rwBody, List.flatMap_cons, ih] <;> rfl
  isDyn l b := by
    simp only [rwBlock]
    generalize c.env l = σ; generalize c.baseOf l = n
    induction b.body generalizing σ n with
    | nil => rfl
    | cons i is ih => cases i <;> simp only [rwBody, List.any_cons, ih] <;> rfl
  step l b S := bodyStep_rwBody isD fn c.N _ _ S b.body
  term l b σ S := termOk_rwTerm isD fn c.N _ _ σ S b.term
  targets l b := by
    simp only [rwBlock, Proof.Ssa.edges_rwTerm, List.map_map, Function.comp_def]
    rfl

/-- A fresh entry (`Ssa.addEntry`) of a well-formed function keeps
`Cfg.DynOk`: it is entered at the empty stack, and jumps to the old entry
there. -/
theorem dynOk_addEntry {f : Func} (hf : FuncOk f) (h : Cfg.DynOk f) : Cfg.DynOk (addEntry f) := by
  have hd : (addEntry f).hasDyn = f.hasDyn := by
    simp [Func.hasDyn, addEntry, List.any_append]
  rcases h with h | ⟨hs, σ, hσ⟩
  · exact .inl (hd.trans h)
  · let new := maxLabel f + 1
    let σ' : IR.Label → List SlotId := fun l => if l = new then [] else σ l
    -- No edge of `f` targets the fresh label.
    have hne : ∀ l b, f.block l = some b → ∀ e ∈ b.term.edges, e.target ≠ new := by
      intro l b hb e he ht
      obtain ⟨b', hb', -⟩ := hf.edges l b (Func.block_mem hb) e he
      rw [ht] at hb'
      rw [Proof.Ssa.block_fresh] at hb'; cases hb'
    -- A label reachable in the output is the fresh one or reachable in `f`.
    have hreach : ∀ ls l, Path (addEntry f) (addEntry f).entry ls l → l = new ∨ Reachable f l := by
      intro ls l hp
      induction hp with
      | refl => exact .inl rfl
      | @step ls x y _ hs ih =>
        obtain ⟨b, hb, e, he, rfl⟩ := hs
        by_cases hx : x = new
        · subst hx
          rw [Proof.Ssa.block_addEntry_new] at hb; cases hb
          simp only [Proof.Ssa.entryBlock, Term.edges, List.mem_singleton] at he
          subst he
          by_cases h' : f.entry = new
          · exact .inl h'
          · exact .inr ⟨_, .refl⟩
        · rw [Proof.Ssa.block_addEntry_ne hx] at hb
          rcases ih with ih | ih
          · exact absurd ih hx
          · exact .inr (reachable_succ' ih hb he)
    refine .inr ⟨fun s hs' => ?_, σ', by simp [σ', addEntry, new], fun l b hb hr => ?_⟩
    · have : (addEntry f).dynSites = f.dynSites := by
        simp [Func.dynSites, addEntry, List.flatMap_append]
      rw [this]; exact hs s hs'
    · obtain ⟨ls, hp⟩ := hr
      by_cases hl : l = new
      · subst hl
        rw [Proof.Ssa.block_addEntry_new] at hb; cases hb
        simp [σ', DynOk.blockOk, DynOk.bodyStep, DynOk.termOk, DynOk.termUses, DynOk.usesOk, edgeRefs, slotsOf,
          Proof.Ssa.entryBlock, Term.edges, Term.first]
        exact fun _ => hσ.entry
      · rw [Proof.Ssa.block_addEntry_ne hl] at hb
        have hrf := (hreach ls l hp).resolve_left hl
        have hok := hσ.blocks l b hb hrf
        have hσl : σ' l = σ l := by simp [σ', hl]
        rw [hσl]
        unfold DynOk.blockOk at hok ⊢
        split at hok
        · rename_i S' hS'
          rw [show DynOk.bodyStep (addEntry f).isDynSlot (addEntry f).name (σ l) b.body = some S' from hS']
          simp only [DynOk.termOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok ⊢
          refine ⟨⟨hok.1.1, fun e he => ?_⟩, hok.2⟩
          have : σ' e.target = σ e.target := by simp [σ', hne l b hb e he]
          rw [this]; exact hok.1.2 e he
        · cases hok

/-- **SSA construction keeps `Cfg.DynOk`** of a well-formed function. -/
theorem dynOk_ssaFunc {f : Func} (hf : FuncOk f) (h : Cfg.DynOk f) : Cfg.DynOk (Ssa.func f) := by
  cases hok : ok f with
  | false => rw [Proof.Ssa.func_not_ok hok]; exact h
  | true =>
    have hp : Cfg.DynOk (pre f) := by
      unfold pre; split
      · exact dynOk_addEntry hf h
      · exact h
    have he : Ssa.func f = mapBlocks (rwBlock (cert (pre f))) (pre f) := by
      simp only [Ssa.func, body, hok, ite_true, mapBlocks, rwBlocks]
      unfold pre; split <;> rfl
    rw [he]
    have hk := keepsDyn_rwBlock (pre f).isDynSlot (pre f).name (cert (pre f))
    exact dynOk_mapBlocks hk hp

/-- SSA construction keeps `Unit.DynOk` of a well-formed unit. -/
theorem dynOk_ssa {g : Cfg.Unit} (hok : Cfg.Ok g) (h : g.DynOk) : (ssa g).DynOk := by
  intro f hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
  exact dynOk_ssaFunc (hok f₀ hf₀) (h f₀ hf₀)

end

end VerifiedCC.Proof.Opt
