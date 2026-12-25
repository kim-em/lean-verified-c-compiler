/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Prune
import VerifiedCC.Proof.Opt.Plan

/-!
# The prune: what it keeps

Milestone 9, docs/design/VLA.md section 4.3 (`Cfg.prune`,
`Compile/Prune.lean`):

* the search finds exactly the labels with a block a path from the
  entry reaches (`reachSet_sound`, `reachSet_complete`);
* a function with no dynamic form, and a unit with none, are returned
  unchanged (`pruneFunc_static`, `prune_static`);
* a pruned function's block at a reachable label is the input's
  (`pruneFunc_block_reach`), and every block it has is the input's
  (`pruneFunc_block_some`); when it has a dynamic form, every one of its
  blocks is reachable (`pruneFunc_allReach`), which `DynOk.check_iff`
  asks (a static function keeps its unreachable blocks);
* a dynamic slot named by a kept block keeps its declaration: any name
  of the kept blocks (`slotNames`: an instruction's slot operand or
  `Expr.slot`, a terminator's expressions, a return's `first`),
  `pruneFunc_dynDecl_names`; for an instruction's slot operands,
  `pruneFunc_dynDecl_named`;
* the prune keeps `Cfg.Ok` (`prune_ok`), the import rule's foreign pairs
  (`prune_foreign`), and the symbols, declarations and functions by name
  the semantics reads (`syms_prune`, `funcIn_prune`).
-/

namespace VerifiedCC.Proof.Prune

open VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Proof.Opt (RefKey funcRefs instRefs termRefs Foreign Refs Defines)
open VerifiedCC.Compile.Opt (keyOf kindOf definedSet)

/-! ## The search -/

section Dfs
variable {all : Std.HashSet Label} {labels : List Label} {hall : ∀ l, all.contains l = true → l ∈ labels}
  {sc : Label → List Label}

/-- The search's result holds what it was given, every label it is asked
to visit that is one of `all`, and is closed under `sc` within `all`. -/
theorem dfsGo_closed (vis : Std.HashSet Label) (st acc : List Label) :
    (∀ x, vis.contains x = true → x ∈ acc) →
    (∀ x ∈ acc, ∀ y ∈ sc x, all.contains y = true → vis.contains y = true ∨ y ∈ st) →
    (∀ x ∈ acc, x ∈ Ssa.dfsGo all labels hall sc vis st acc) ∧
      (∀ y ∈ st, all.contains y = true → y ∈ Ssa.dfsGo all labels hall sc vis st acc) ∧
      ∀ x ∈ Ssa.dfsGo all labels hall sc vis st acc, ∀ y ∈ sc x, all.contains y = true →
        y ∈ Ssa.dfsGo all labels hall sc vis st acc := by
  induction vis, st, acc using Ssa.dfsGo.induct (all := all) (labels := labels) (hall := hall) (sc := sc) with
  | case1 vis acc =>
    intro h1 h2
    rw [Ssa.dfsGo]
    refine ⟨fun x hx => hx, by simp, fun x hx y hy ha => ?_⟩
    rcases h2 x hx y hy ha with h | h
    · exact h1 y h
    · cases h
  | case2 vis acc l st h ih =>
    intro h1 h2
    rw [Ssa.dfsGo, dite_eq_left_of_eq_true (eq_true h)]
    have h1' : ∀ x, (vis.insert l).contains x = true → x ∈ l :: acc := by
      intro x hx
      rw [Std.HashSet.contains_insert] at hx
      rcases Bool.or_eq_true_iff.mp hx with hx | hx
      · rw [beq_iff_eq] at hx; exact hx ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h1 x hx)
    have h2' : ∀ x ∈ l :: acc, ∀ y ∈ sc x, all.contains y = true →
        (vis.insert l).contains y = true ∨ y ∈ sc l ++ st := by
      intro x hx y hy ha
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (List.mem_append_left _ hy)
      · rcases h2 x hx y hy ha with h' | h'
        · exact .inl (by rw [Std.HashSet.contains_insert, h']; simp)
        · rcases List.mem_cons.mp h' with rfl | h'
          · exact .inl (by rw [Std.HashSet.contains_insert]; simp)
          · exact .inr (List.mem_append_right _ h')
    obtain ⟨r1, r2, r3⟩ := ih h1' h2'
    refine ⟨fun x hx => r1 x (List.mem_cons_of_mem _ hx), fun y hy ha => ?_, r3⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact r1 _ List.mem_cons_self
    · exact r2 y (List.mem_append_right _ hy) ha
  | case3 vis acc l st h ih =>
    intro h1 h2
    rw [Ssa.dfsGo, dite_eq_right_of_eq_false (eq_false h)]
    have hv : all.contains l = true → vis.contains l = true := by
      intro ha; cases hc : vis.contains l
      · exact (h ⟨ha, hc⟩).elim
      · rfl
    have h2' : ∀ x ∈ acc, ∀ y ∈ sc x, all.contains y = true → vis.contains y = true ∨ y ∈ st := by
      intro x hx y hy ha
      rcases h2 x hx y hy ha with h' | h'
      · exact .inl h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact .inl (hv ha)
        · exact .inr h'
    obtain ⟨r1, r2, r3⟩ := ih h1 h2'
    refine ⟨r1, fun y hy ha => ?_, r3⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact r1 _ (h1 _ (hv ha))
    · exact r2 y hy ha

/-- Every label the search reaches has a property its start has and `sc`
passes on. -/
theorem dfsGo_sound (P : Label → Prop) (hsc : ∀ x, P x → ∀ y ∈ sc x, P y) (vis : Std.HashSet Label)
    (st acc : List Label) :
    (∀ x ∈ acc, P x) → (∀ y ∈ st, P y) → ∀ x ∈ Ssa.dfsGo all labels hall sc vis st acc, P x := by
  induction vis, st, acc using Ssa.dfsGo.induct (all := all) (labels := labels) (hall := hall) (sc := sc) with
  | case1 vis acc => intro h1 _; rw [Ssa.dfsGo]; exact h1
  | case2 vis acc l st h ih =>
    intro h1 h2
    rw [Ssa.dfsGo, dite_eq_left_of_eq_true (eq_true h)]
    have hl := h2 l List.mem_cons_self
    refine ih (fun x hx => ?_) fun y hy => ?_
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · exact h1 x hx
    · rcases List.mem_append.mp hy with hy | hy
      · exact hsc l hl y hy
      · exact h2 y (List.mem_cons_of_mem _ hy)
  | case3 vis acc l st h ih =>
    intro h1 h2
    rw [Ssa.dfsGo, dite_eq_right_of_eq_false (eq_false h)]
    exact ih h1 fun y hy => h2 y (List.mem_cons_of_mem _ hy)

end Dfs

section
variable {f : Func}

theorem succ_of_mem_succs {l l' : Label} (h : l' ∈ Ssa.succs f l) : Succ f l l' := by
  unfold Ssa.succs at h
  cases hb : f.block l with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.map_some, Option.getD_some, List.mem_map] at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨b, hb, e, he, rfl⟩

theorem mem_reachSet {l : Label} :
    f.reachSet.contains l = true ↔
      l ∈ Ssa.dfsGo (Ssa.labelSet f) (Ssa.labels f) (Ssa.labelSet_mem f) (Ssa.succsIn f.index) {} [f.entry] [] := by
  simp only [Func.reachSet, Ssa.reachAvoid, Std.HashSet.contains_ofList, List.contains_iff_mem]

theorem labelSet_contains {l : Label} : (Ssa.labelSet f).contains l = true ↔ ∃ b, f.block l = some b := by
  simp only [Ssa.labelSet, Ssa.labels, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨⟨l', b⟩, hb, rfl⟩
    exact Option.isSome_iff_exists.mp (lookup_isSome_of_mem hb)
  · rintro ⟨b, hb⟩
    exact ⟨(l, b), Func.block_mem hb, rfl⟩
where
  lookup_isSome_of_mem : ∀ {bs : List (Label × Block)} {l : Label} {b : Block}, (l, b) ∈ bs → (bs.lookup l).isSome
    | [], _, _, h => by cases h
    | (l', b') :: bs, l, b, h => by
      by_cases e : l = l'
      · subst e; simp [List.lookup]
      · have : (l == l') = false := by simpa using e
        simp only [List.lookup, this]
        rcases List.mem_cons.mp h with h | h
        · simp only [Prod.mk.injEq] at h; exact (e h.1).elim
        · exact lookup_isSome_of_mem h

/-- **The search finds only reachable labels.** -/
theorem reachSet_sound {l : Label} (h : f.reachSet.contains l = true) : Reachable f l := by
  rw [mem_reachSet] at h
  refine dfsGo_sound (Reachable f) (fun x hx y hy => ?_) _ _ _ (by simp) (by simpa using ⟨_, .refl⟩) l h
  rw [Ssa.succsIn_index] at hy
  obtain ⟨ls, hp⟩ := hx
  exact ⟨_, .step hp (succ_of_mem_succs hy)⟩

/-- **The search finds every reachable label with a block.** -/
theorem reachSet_complete {ls : List Label} {l : Label} (hp : Path f f.entry ls l) (hb : ∃ b, f.block l = some b) :
    f.reachSet.contains l = true := by
  obtain ⟨-, r2, r3⟩ := dfsGo_closed (all := Ssa.labelSet f) (labels := Ssa.labels f) (hall := Ssa.labelSet_mem f)
    (sc := Ssa.succsIn f.index) {} [f.entry] [] (by simp) (by simp)
  rw [mem_reachSet]
  induction hp with
  | refl => exact r2 _ List.mem_cons_self (labelSet_contains.mpr hb)
  | @step ls l l' _ hs ih =>
    obtain ⟨b, hb', e, he, rfl⟩ := hs
    refine r3 l (ih ⟨b, hb'⟩) _ ?_ (labelSet_contains.mpr hb)
    rw [Ssa.succsIn_index]
    exact Ssa.mem_succs ⟨b, hb', e, he, rfl⟩

end

/-! ## Functions -/

/-- A lookup in a list filtered by key. -/
theorem lookup_filter (p : Label → Bool) :
    ∀ (bs : List (Label × Block)) (l : Label), (bs.filter fun lb => p lb.1).lookup l = if p l then bs.lookup l else none
  | [], l => by split <;> rfl
  | (l', b) :: bs, l => by
    by_cases h : l = l'
    · subst h; cases hp : p l <;> simp [List.filter, hp, List.lookup, lookup_filter p bs]
    · have : (l == l') = false := beq_false_of_ne h
      cases hp : p l' <;> simp [List.filter, hp, List.lookup, this, lookup_filter p bs]

/-- A declaration's lookup in a list filtered by identifier. -/
theorem dynDecl_filter (p : SlotId → Bool) :
    ∀ (ds : List DynDecl) (s : SlotId), IR.dynDecl (ds.filter fun d => p d.id) s = if p s then IR.dynDecl ds s else none
  | [], s => by split <;> rfl
  | d :: ds, s => by
    have ih := dynDecl_filter p ds s
    simp only [IR.dynDecl] at ih ⊢
    by_cases h : d.id = s
    · subst h; cases hp : p d.id <;> simp [List.filter, hp, ih]
    · have : (d.id == s) = false := beq_false_of_ne h
      cases hp : p d.id <;> simp [List.filter, hp, this, ih]

section
variable {f : Func}

@[simp] theorem pruneFunc_name (f : Func) : (pruneFunc f).name = f.name := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_sig (f : Func) : (pruneFunc f).sig = f.sig := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_slots (f : Func) : (pruneFunc f).slots = f.slots := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_params (f : Func) : (pruneFunc f).params = f.params := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_va (f : Func) : (pruneFunc f).va = f.va := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_resBytes (f : Func) : (pruneFunc f).resBytes = f.resBytes := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_resParam (f : Func) : (pruneFunc f).resParam = f.resParam := by
  unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_paramTys (f : Func) : (pruneFunc f).paramTys = f.paramTys := by
  simp only [Func.paramTys, pruneFunc_params, pruneFunc_resParam]
@[simp] theorem pruneFunc_slotArgs {α : Type} (f : Func) (vs : List α) : (pruneFunc f).slotArgs vs = f.slotArgs vs := by
  simp only [Func.slotArgs, pruneFunc_resParam]
@[simp] theorem pruneFunc_entry (f : Func) : (pruneFunc f).entry = f.entry := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_declPos (f : Func) : (pruneFunc f).declPos = f.declPos := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_tables (f : Func) : (pruneFunc f).tables = f.tables := by unfold pruneFunc; split <;> rfl
@[simp] theorem pruneFunc_abiParams (f : Func) : (pruneFunc f).abiParams = f.abiParams := by
  simp only [Func.abiParams, pruneFunc_paramTys, pruneFunc_sig]
@[simp] theorem pruneFunc_slotIds (f : Func) : (pruneFunc f).slotIds = f.slotIds := by
  simp only [Func.slotIds, pruneFunc_slots]
theorem pruneFunc_slotDecl (f : Func) : (pruneFunc f).slotDecl = f.slotDecl := by
  funext s; simp only [Func.slotDecl, pruneFunc_slots]

/-- **A function with no dynamic form is returned unchanged.** -/
theorem pruneFunc_static (h : f.hasDyn = false) : pruneFunc f = f := by
  simp [pruneFunc, h]

theorem pruneFunc_dyn (h : f.hasDyn = true) :
    pruneFunc f = { f.pruneBlocks with dyns := f.dyns.filter fun d => (slotNames f.pruneBlocks).contains d.id } := by
  simp [pruneFunc, h]

theorem pruneFunc_blocks (h : f.hasDyn = true) : (pruneFunc f).blocks = f.blocks.filter fun lb => f.reachSet.contains lb.1 := by
  rw [pruneFunc_dyn h]; rfl

theorem pruneFunc_pos (h : f.hasDyn = true) : (pruneFunc f).pos = f.pos.filter fun lp => f.reachSet.contains lp.1 := by
  rw [pruneFunc_dyn h]; rfl

theorem pruneFunc_block_dyn (h : f.hasDyn = true) (l : Label) :
    (pruneFunc f).block l = if f.reachSet.contains l then f.block l else none := by
  simp only [Func.block, pruneFunc_blocks h]
  exact lookup_filter _ _ _

/-- Every block of the prune is the input's. -/
theorem pruneFunc_block_some {l : Label} {b : Block} (h : (pruneFunc f).block l = some b) : f.block l = some b := by
  cases hd : f.hasDyn with
  | false => rwa [pruneFunc_static hd] at h
  | true =>
    rw [pruneFunc_block_dyn hd] at h
    split at h
    · exact h
    · cases h

/-- **The block at a reachable label is the input's.** -/
theorem pruneFunc_block_reach {l : Label} (h : Reachable f l) : (pruneFunc f).block l = f.block l := by
  cases hd : f.hasDyn with
  | false => rw [pruneFunc_static hd]
  | true =>
    rw [pruneFunc_block_dyn hd]
    split
    · rfl
    · rename_i hn
      cases hb : f.block l with
      | none => rfl
      | some b =>
        obtain ⟨ls, hp⟩ := h
        exact (hn (reachSet_complete hp ⟨b, hb⟩)).elim

theorem pruneFunc_block_entry (f : Func) : (pruneFunc f).block f.entry = f.block f.entry :=
  pruneFunc_block_reach ⟨_, .refl⟩

theorem mem_pruneFunc_blocks {l : Label} {b : Block} (h : (l, b) ∈ (pruneFunc f).blocks) : (l, b) ∈ f.blocks := by
  cases hd : f.hasDyn with
  | false => rwa [pruneFunc_static hd] at h
  | true => rw [pruneFunc_blocks hd] at h; exact (List.mem_filter.mp h).1

theorem pruneFunc_blocks_reach (hd : f.hasDyn = true) {l : Label} {b : Block} (h : (l, b) ∈ (pruneFunc f).blocks) :
    Reachable f l := by
  rw [pruneFunc_blocks hd] at h
  exact reachSet_sound (by simpa using (List.mem_filter.mp h).2)

theorem mem_pruneBlocks {l : Label} {b : Block} (hb : f.block l = some b) (hr : Reachable f l) :
    (l, b) ∈ f.pruneBlocks.blocks := by
  obtain ⟨ls, hp⟩ := hr
  exact List.mem_filter.mpr ⟨Func.block_mem hb, by simpa using reachSet_complete hp ⟨b, hb⟩⟩

end

/-! ## The slots the kept blocks name -/

theorem slotOfRef_slot (fn : SymRef) (s : SlotId) : slotOfRef (.slot fn s) = some s := rfl

theorem slotNames_of {f : Func} {k : RefKey} {s : SlotId} (hk : k ∈ funcRefs f) (hs : slotOfRef k = some s) :
    (slotNames f).contains s = true := by
  simp only [slotNames, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap]
  exact ⟨k, hk, hs⟩

theorem slotNames_inst {f : Func} {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) {i : Inst} (hi : i ∈ b.body)
    {s : SlotId} (hs : s ∈ i.slots ∨ s ∈ i.dynSlots) : (slotNames f).contains s = true := by
  refine slotNames_of (k := .slot f.name s) ?_ rfl
  simp only [funcRefs, List.mem_flatMap, List.mem_append]
  refine ⟨(l, b), hb, .inl ⟨i, hi, ?_⟩⟩
  cases i <;> simp_all [Inst.slots, Inst.dynSlots, instRefs]

theorem slotNames_first {f : Func} {l : Label} {b : Block} (hb : (l, b) ∈ f.blocks) {s : SlotId}
    (hs : s ∈ b.term.first) : (slotNames f).contains s = true := by
  refine slotNames_of (k := .slot f.name s) ?_ rfl
  simp only [funcRefs, List.mem_flatMap, List.mem_append]
  refine ⟨(l, b), hb, .inr ?_⟩
  rcases b with ⟨_, _, t⟩
  cases t with
  | ret v first => cases v <;> simp_all [termRefs]
  | _ => simp at hs

section
variable {f : Func}

theorem pruneFunc_dynIds_sub {s : SlotId} (h : s ∈ (pruneFunc f).dynIds) : s ∈ f.dynIds := by
  cases hd : f.hasDyn with
  | false => rwa [pruneFunc_static hd] at h
  | true =>
    rw [pruneFunc_dyn hd] at h
    simp only [Func.dynIds, List.mem_map, List.mem_filter] at h ⊢
    obtain ⟨d, ⟨hd, -⟩, rfl⟩ := h
    exact ⟨d, hd, rfl⟩

theorem pruneFunc_dynIds_named (hd : f.hasDyn = true) {s : SlotId} (h : s ∈ f.dynIds)
    (hn : (slotNames f.pruneBlocks).contains s = true) : s ∈ (pruneFunc f).dynIds := by
  rw [pruneFunc_dyn hd]
  simp only [Func.dynIds, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨d, ⟨hd, hn⟩, rfl⟩

/-- A declaration the prune has is the input's. -/
theorem pruneFunc_dynDecl_some {s : SlotId} {d : DynDecl} (h : (pruneFunc f).dynDecl s = some d) :
    f.dynDecl s = some d := by
  cases hd : f.hasDyn with
  | false => rwa [pruneFunc_static hd] at h
  | true =>
    rw [pruneFunc_dyn hd] at h
    change IR.dynDecl (f.dyns.filter _) s = some d at h
    rw [dynDecl_filter] at h
    split at h
    · exact h
    · cases h

/-- **A dynamic slot the kept blocks name keeps its declaration**: any
name of the kept blocks (`slotNames`: an instruction's slot operand or
`Expr.slot`, a terminator's expressions, a return's `first`). -/
theorem pruneFunc_dynDecl_names {s : SlotId} (hn : (slotNames f.pruneBlocks).contains s = true) :
    (pruneFunc f).dynDecl s = f.dynDecl s := by
  cases hd : f.hasDyn with
  | false => rw [pruneFunc_static hd]
  | true =>
    rw [pruneFunc_dyn hd]
    change IR.dynDecl (f.dyns.filter _) s = _
    rw [dynDecl_filter]
    simp only [hn, ↓reduceIte]
    rfl

/-- **A dynamic slot an instruction of a kept block names keeps its
declaration** (`pruneFunc_dynDecl_names` for an instruction's slot
operands, the form the simulation uses). -/
theorem pruneFunc_dynDecl_named {l : Label} {b : Block} (hb : f.block l = some b) (hr : Reachable f l)
    {i : Inst} (hi : i ∈ b.body) {s : SlotId} (hs : s ∈ i.slots ∨ s ∈ i.dynSlots) :
    (pruneFunc f).dynDecl s = f.dynDecl s :=
  pruneFunc_dynDecl_names (slotNames_inst (mem_pruneBlocks hb hr) hi hs)

/-! ## Paths and reachability of the prune -/

/-- A path of the input to a label with a block is a path of the prune. -/
theorem path_prune {ls : List Label} {l : Label} (hp : Path f f.entry ls l) (hb : ∃ b, f.block l = some b) :
    Path (pruneFunc f) f.entry ls l := by
  induction hp with
  | refl => exact .refl
  | @step ls l l' hp' hs ih =>
    obtain ⟨b, hb', e, he, rfl⟩ := hs
    refine .step (ih ⟨b, hb'⟩) ⟨b, ?_, e, he, rfl⟩
    rw [pruneFunc_block_reach ⟨_, hp'⟩, hb']

/-- **Every block of the prune of a function with a dynamic form is
reachable** (what `DynOk.check_iff` asks). -/
theorem pruneFunc_allReach_dyn (hd : f.hasDyn = true) : AllReach (pruneFunc f) := by
  intro l b hlb
  obtain ⟨ls, hp⟩ := pruneFunc_blocks_reach hd hlb
  have hb : ∃ b, f.block l = some b := by
    have := (labelSet_contains (f := f) (l := l)).mp
    apply this
    simp only [Ssa.labelSet, Ssa.labels, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
    exact ⟨(l, b), mem_pruneFunc_blocks hlb, rfl⟩
  refine ⟨ls, ?_⟩
  rw [pruneFunc_entry]
  exact path_prune hp hb

theorem pruneFunc_allReach (h : (pruneFunc f).hasDyn = true) : AllReach (pruneFunc f) := by
  cases hd : f.hasDyn with
  | false => rw [pruneFunc_static hd] at h; rw [h] at hd; cases hd
  | true => exact pruneFunc_allReach_dyn hd

/-! ## Well-formedness -/

/-- **The prune keeps `Cfg.FuncOk`.** -/
theorem pruneFunc_ok (hf : FuncOk f) : FuncOk (pruneFunc f) := by
  cases hd : f.hasDyn with
  | false => rwa [pruneFunc_static hd]
  | true =>
    have hmem : ∀ {l b}, (l, b) ∈ (pruneFunc f).blocks → (l, b) ∈ f.blocks := mem_pruneFunc_blocks
    have hreach : ∀ {l b}, (l, b) ∈ (pruneFunc f).blocks → Reachable f l := pruneFunc_blocks_reach hd
    have hkept : ∀ {l b}, (l, b) ∈ (pruneFunc f).blocks → (l, b) ∈ f.pruneBlocks.blocks := by
      intro l b h; rw [pruneFunc_blocks hd] at h; exact h
    refine {
      labels := ?_, entry := ?_, edges := ?_, slotIds := ?_, dynIds := ?_, disjoint := ?_, slots := ?_,
      allocs := ?_, dynAllocs := ?_, firsts := ?_, params := ?_, paramsNodup := ?_, sig := ?_, resVa := ?_ }
    · rw [pruneFunc_blocks hd]
      exact ((List.filter_sublist).map _).nodup hf.labels
    · rw [pruneFunc_entry, pruneFunc_block_entry]; exact hf.entry
    · intro l blk hlb e he
      obtain ⟨b', hb', hp⟩ := hf.edges l blk (hmem hlb) e he
      obtain ⟨ls, hpl⟩ := hreach hlb
      have hsucc : Reachable f e.target :=
        ⟨_, .step hpl ⟨blk, Func.block_of_mem hf.labels (hmem hlb), e, he, rfl⟩⟩
      exact ⟨b', by rw [pruneFunc_block_reach hsucc, hb'], hp⟩
    · rw [pruneFunc_slotIds]; exact hf.slotIds
    · rw [pruneFunc_dyn hd]
      exact ((List.filter_sublist).map _).nodup hf.dynIds
    · intro s hs; rw [pruneFunc_slotIds]; exact hf.disjoint s (pruneFunc_dynIds_sub hs)
    · intro l blk hlb i hi s hs
      rw [pruneFunc_slotIds]
      rcases hf.slots l blk (hmem hlb) i hi s hs with h | h
      · exact .inl h
      · exact .inr (pruneFunc_dynIds_named hd h (slotNames_inst (hkept hlb) hi (.inl hs)))
    · intro l blk hlb i hi s hs h
      exact hf.allocs l blk (hmem hlb) i hi s hs (pruneFunc_dynIds_sub h)
    · intro l blk hlb i hi s hs
      exact pruneFunc_dynIds_named hd (hf.dynAllocs l blk (hmem hlb) i hi s hs)
        (slotNames_inst (hkept hlb) hi (.inr hs))
    · intro l blk hlb s hs
      exact pruneFunc_dynIds_named hd (hf.firsts l blk (hmem hlb) s hs) (slotNames_first (hkept hlb) hs)
    · intro p hp; rw [pruneFunc_slotIds]; exact hf.params p (by simpa using hp)
    · simpa using hf.paramsNodup
    · simpa using hf.sig
    · simpa using hf.resVa

end


/-! ## Positions -/

section Pos
variable (q : Label → Bool)

theorem lens_foldl_filter : ∀ (lens : List (Label × Nat)) (m m' : Std.HashMap Label Nat),
    (∀ l, m'[l]? = if q l then m[l]? else none) →
    ∀ l, (((lens.filter fun ln => q ln.1).foldl (fun m ln => if m.contains ln.1 then m else m.insert ln.1 ln.2) m')[l]?) =
      if q l then (lens.foldl (fun m ln => if m.contains ln.1 then m else m.insert ln.1 ln.2) m)[l]? else none
  | [], m, m', h, l => h l
  | ln :: lens, m, m', h, l => by
    cases hq : q ln.1 with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hq]), List.foldl_cons]
      refine lens_foldl_filter lens _ m' (fun l' => ?_) l
      rw [h l']
      split
      · rename_i hl'
        have hne : ln.1 ≠ l' := fun e => by rw [e, hl'] at hq; cases hq
        split
        · rfl
        · rw [Std.HashMap.getElem?_insert]; simp [hne]
      · rfl
    | true =>
      rw [List.filter_cons_of_pos (by simp [hq]), List.foldl_cons, List.foldl_cons]
      refine lens_foldl_filter lens _ _ (fun l' => ?_) l
      have hc : m'.contains ln.1 = m.contains ln.1 := by
        rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, h, hq]; rfl
      rw [hc]
      split
      · exact h l'
      · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
        by_cases e : ln.1 = l'
        · subst e; simp [hq]
        · simp only [beq_iff_eq, e, ↓reduceIte]; exact h l'

theorem misaligned_go_filter (m m' : Std.HashMap Label Nat) (hm : ∀ l, q l = true → m'[l]? = m[l]?) :
    ∀ (t : PosTable) (seen seen' : Std.HashSet Label), (∀ l, seen'.contains l = true → seen.contains l = true) →
      PosTable.misaligned.go m seen t = none → PosTable.misaligned.go m' seen' (t.filter fun lp => q lp.1) = none
  | [], _, _, _, _ => by simp [PosTable.misaligned.go]
  | (l, bp) :: t, seen, seen', hs, h => by
    simp only [PosTable.misaligned.go] at h
    split at h
    · cases h
    · rename_i hseen
      have hget := h
      split at hget
      · rename_i n hn
        split at hget
        · rename_i hlen
          cases hq : q l with
          | false =>
            rw [List.filter_cons_of_neg (by simp [hq])]
            exact misaligned_go_filter m m' hm t _ _ (fun x hx => by
              rw [Std.HashSet.contains_insert]; simp [hs x hx]) hget
          | true =>
            rw [List.filter_cons_of_pos (by simp [hq])]
            simp only [PosTable.misaligned.go]
            have hs' : seen'.contains l = false := by
              cases hc : seen'.contains l
              · rfl
              · exact absurd (hs l hc) hseen
            simp only [hs', Bool.false_eq_true, ↓reduceIte]
            rw [Std.HashMap.get?_eq_getElem?] at hn ⊢
            rw [hm l hq, hn]
            simp only [hlen, ↓reduceIte]
            refine misaligned_go_filter m m' hm t _ _ (fun x hx => ?_) hget
            rw [Std.HashSet.contains_insert] at hx ⊢
            rcases Bool.or_eq_true_iff.mp hx with hx | hx
            · simp [hx]
            · simp [hs x hx]
        · cases hget
      · cases hget

/-- Filtering a table and its blocks by one label predicate keeps it
aligned. -/
theorem misaligned_filter {lens : List (Label × Nat)} {t : PosTable} (h : t.misaligned lens = none) :
    PosTable.misaligned (lens.filter fun ln => q ln.1) (t.filter fun lp => q lp.1) = none := by
  unfold PosTable.misaligned at h ⊢
  refine misaligned_go_filter q _ _ (fun l hl => ?_) t {} {} (fun _ h => h) h
  rw [lens_foldl_filter q lens {} {} (fun l => by simp) l, hl]
  rfl

end Pos

/-- **The prune keeps the positions aligned** (D1b1's rule for passes,
`IR/Pos.lean`). -/
theorem pruneFunc_posAligned {f : Func} (h : f.posAligned = true) : (pruneFunc f).posAligned = true := by
  cases hd : f.hasDyn with
  | false => rwa [pruneFunc_static hd]
  | true =>
    simp only [Func.posAligned, Func.posMisaligned, Option.isNone_iff_eq_none] at h ⊢
    rw [pruneFunc_pos hd, pruneFunc_blocks hd]
    have : (f.blocks.filter fun lb => f.reachSet.contains lb.1).map (fun lb => (lb.1, lb.2.body.length)) =
        (f.blocks.map fun lb => (lb.1, lb.2.body.length)).filter fun ln => f.reachSet.contains ln.1 := by
      rw [List.filter_map]; rfl
    rw [this]
    exact misaligned_filter _ h

/-! ## Units -/

section
variable {g : Cfg.Unit}

theorem prune_eq (g : Cfg.Unit) :
    prune g = { g with
      funcs := g.funcs.map pruneFunc
      imports := if g.funcs.any Func.hasDyn = true then g.imports ++ pruneWitnesses g (g.funcs.map pruneFunc)
        else g.imports } := by
  unfold prune
  split
  · rfl
  · rename_i h
    have hs : ∀ f ∈ g.funcs, f.hasDyn = false := by simpa using h
    have : g.funcs.map pruneFunc = g.funcs := by
      conv => rhs; rw [← List.map_id g.funcs]
      exact List.map_congr_left fun f hf => pruneFunc_static (hs f hf)
    rw [this]

@[simp] theorem prune_funcs (g : Cfg.Unit) : (prune g).funcs = g.funcs.map pruneFunc := by rw [prune_eq]
@[simp] theorem prune_syms (g : Cfg.Unit) : (prune g).syms = g.syms := by rw [prune_eq]
@[simp] theorem prune_strs (g : Cfg.Unit) : (prune g).strs = g.strs := by rw [prune_eq]
@[simp] theorem prune_decls (g : Cfg.Unit) : (prune g).decls = g.decls := by rw [prune_eq]
@[simp] theorem prune_globals (g : Cfg.Unit) : (prune g).globals = g.globals := by rw [prune_eq]

theorem imports_prune (g : Cfg.Unit) : g.imports ⊆ (prune g).imports := by
  rw [prune_eq]; split
  · exact List.subset_append_left _ _
  · exact List.Subset.refl _

/-- **A unit with no dynamic function is returned unchanged.** -/
theorem prune_static (h : ∀ f ∈ g.funcs, f.hasDyn = false) : prune g = g := by
  have : g.funcs.any Func.hasDyn = false := by simpa using h
  unfold prune
  simp only [this, Bool.false_eq_true, ↓reduceIte]

/-- **The prune keeps `Cfg.Ok`.** -/
theorem prune_ok (h : Cfg.Ok g) : Cfg.Ok (prune g) := by
  intro f hf
  rw [prune_funcs] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  exact pruneFunc_ok (h f₀ hf₀)

/-- Every dynamic function of a pruned unit has all its blocks reachable. -/
theorem prune_allReach : ∀ f ∈ (prune g).funcs, f.hasDyn = true → AllReach f := by
  intro f hf hd
  rw [prune_funcs] at hf
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.mp hf
  exact pruneFunc_allReach hd

/-- **The checker decides `Unit.DynOk` of the prune of a well-formed
unit**: `DynOk.checkUnit_iff`, whose `AllReach` premise the prune
establishes (`prune_allReach`); the prune is one way to meet it. -/
theorem checkUnit_prune_iff (h : Cfg.Ok g) : DynOk.checkUnit (prune g) = true ↔ (prune g).DynOk :=
  DynOk.checkUnit_iff (prune_ok h) prune_allReach

end

/-! ## What the passes assume -/

theorem funcRefs_pruneFunc {f : Func} {k : RefKey} (h : k ∈ funcRefs (pruneFunc f)) : k ∈ funcRefs f := by
  simp only [funcRefs, List.mem_flatMap, pruneFunc_name] at h ⊢
  obtain ⟨⟨l, b⟩, hb, hk⟩ := h
  exact ⟨(l, b), mem_pruneFunc_blocks hb, hk⟩

/-- **Every reference of a pruned unit is one of its input's.** -/
theorem refs_prune {g : Cfg.Unit} {k : RefKey} (h : Refs (prune g) k) : Refs g k := by
  obtain ⟨f, hf, hk⟩ := h
  rw [prune_funcs] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  exact ⟨f₀, hf₀, funcRefs_pruneFunc hk⟩

theorem funcDisc_pruneFunc {f : Func} (h : Compile.Opt.FuncDisc f) : Compile.Opt.FuncDisc (pruneFunc f) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  simp only [Compile.Opt.funcOk, Bool.and_eq_true, List.all_eq_true, pruneFunc_params, pruneFunc_entry] at hA ⊢
  exact ⟨hA.1, fun ⟨l, b⟩ hb => hA.2 (l, b) (mem_pruneFunc_blocks hb)⟩

/-- **The prune keeps `Opt.Pre`**: it keeps `Cfg.Ok` (`prune_ok`), and the
other facts are of the headers and of each block, and it keeps the
headers and a subset of the blocks. -/
theorem pre_prune {g : Cfg.Unit} (h : Opt.Pre g) : Opt.Pre (prune g) := by
  have hm : ∀ f ∈ (prune g).funcs, ∃ f₀ ∈ g.funcs, pruneFunc f₀ = f := fun f hf => by
    rw [prune_funcs] at hf; exact List.mem_map.mp hf
  refine ⟨prune_ok h.ok, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f hf lb hlb
    obtain ⟨f₀, hf₀, rfl⟩ := hm f hf
    exact h.nodup f₀ hf₀ lb (mem_pruneFunc_blocks (l := lb.1) (b := lb.2) hlb)
  · intro f hf d hd
    obtain ⟨f₀, hf₀, rfl⟩ := hm f hf
    exact h.prog.slotPos f₀ hf₀ d (by simpa using hd)
  · intro f hf l blk hl
    obtain ⟨f₀, hf₀, rfl⟩ := hm f hf
    exact h.prog.calls f₀ hf₀ l blk (mem_pruneFunc_blocks hl)
  · intro f hf l blk hl
    obtain ⟨f₀, hf₀, rfl⟩ := hm f hf
    have := h.prog.rets f₀ hf₀ l blk (mem_pruneFunc_blocks hl)
    unfold Bridge.RetTyped at this ⊢
    simpa only [pruneFunc_sig] using this
  · intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := hm f hf
    exact funcDisc_pruneFunc (h.slots f₀ hf₀)

/-! ## What the semantics reads of the units -/

theorem syms_prune (gs : List Cfg.Unit) : Cfg.syms (gs.map prune) = Cfg.syms gs := by
  simp only [Cfg.syms, List.zipIdx_map, List.flatMap_map, Prod.map, prune_syms, prune_strs, id_eq]

/-- The prune keeps a function's header. -/
theorem funcHead_pruneFunc (f : Func) : Opt.funcHead (pruneFunc f) = Opt.funcHead f := by
  unfold pruneFunc; split
  · rfl
  · rfl

/-- The prune keeps the units' headers. -/
theorem unitHead_prune (g : Cfg.Unit) : Opt.unitHead (prune g) = Opt.unitHead g := by
  simp only [Opt.unitHead, prune_funcs, List.map_map, Function.comp_def, funcHead_pruneFunc]
  rw [prune_eq]

theorem decls_prune (gs : List Cfg.Unit) : (gs.map prune).map (·.decls) = gs.map (·.decls) := by
  simp

theorem funcIn_prune (gs : List Cfg.Unit) (u : Nat) (sym : String) :
    Cfg.funcIn (gs.map prune) u sym = (Cfg.funcIn gs u sym).map pruneFunc := by
  simp only [Cfg.funcIn, List.getElem?_map]
  cases gs[u]? with
  | none => rfl
  | some g =>
    simp only [Option.map_some, prune_funcs, List.find?_map]
    simp only [Function.comp_def, pruneFunc_name]

/-! ## Foreign pairs -/

theorem defines_prune {g : Cfg.Unit} {r : SymRef} : Defines (prune g) r ↔ Defines g r := by
  simp only [Defines, prune_funcs, prune_globals, List.mem_map]
  constructor
  · rintro (⟨_, ⟨f, hf, rfl⟩, h⟩ | h)
    · exact .inl ⟨f, hf, by simpa using h⟩
    · exact .inr h
  · rintro (⟨f, hf, h⟩ | h)
    · exact .inl ⟨_, ⟨f, hf, rfl⟩, by simpa using h⟩
    · exact .inr h

theorem mem_refPairs {f : Func} {k : RefKey} {p : SymRef × Bool} (hk : k ∈ funcRefs f) (hp : keyOf k = some p) :
    (p.1, kindOf p.2) ∈ refPairs f := by
  simp only [refPairs, List.mem_filterMap]
  exact ⟨k, hk, by rw [hp]; rfl⟩

theorem refPairs_keyOf {f : Func} {r : SymRef} {kd : ForeignKind} (h : (r, kd) ∈ refPairs f) :
    ∃ k ∈ funcRefs f, ∃ c, keyOf k = some (r, c) ∧ kindOf c = kd := by
  simp only [refPairs, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, ⟨r', c⟩, hp, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨k, hk, c, hp, rfl⟩

theorem dedupPairs_go_mem : ∀ (ps : List (SymRef × ForeignKind)) (seen : Std.HashSet (SymRef × ForeignKind))
    (acc : List (SymRef × ForeignKind)), (∀ x, seen.contains x = true → x ∈ acc) →
    ∀ p, p ∈ ps ∨ p ∈ acc → p ∈ dedupPairs.go ps seen acc
  | [], _, acc, _, p, h => by
    rw [dedupPairs.go]; rcases h with h | h
    · cases h
    · exact List.mem_reverse.mpr h
  | q :: ps, seen, acc, hs, p, h => by
    rw [dedupPairs.go]
    split
    · rename_i hq
      refine dedupPairs_go_mem ps seen acc hs p ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (hs _ hq)
        · exact .inl h
      · exact .inr h
    · refine dedupPairs_go_mem ps (seen.insert q) (q :: acc) (fun x hx => ?_) p ?_
      · rw [Std.HashSet.contains_insert] at hx
        rcases Bool.or_eq_true_iff.mp hx with hx | hx
        · rw [beq_iff_eq] at hx; exact hx ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs x hx)
      · rcases h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr List.mem_cons_self
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_dedupPairs {ps : List (SymRef × ForeignKind)} {p : SymRef × ForeignKind} (h : p ∈ ps) :
    p ∈ dedupPairs ps :=
  dedupPairs_go_mem ps {} [] (by simp) p (.inl h)

/-- **The prune keeps every foreign pair** (the middle end's `imports`
rule): a pair only the removed blocks referred to is an import witness. -/
theorem prune_foreign {g : Cfg.Unit} {p : SymRef × ForeignKind} (h : Foreign g p) : Foreign (prune g) p := by
  cases hany : g.funcs.any Func.hasDyn with
  | false => rwa [prune_static (by simpa using hany)]
  | true =>
  obtain ⟨r, kd⟩ := p
  rw [Proof.Opt.foreign_iff] at h ⊢
  rcases h with h | ⟨hi, hnd⟩
  · -- A reference of the input: by a kept block, or a witness.
    have hnd : ¬ Defines g r := by cases kd <;> exact h.2
    obtain ⟨k, ⟨f, hf, hk⟩, c, hc, hkd⟩ : ∃ k, Refs g k ∧ ∃ c, keyOf k = some (r, c) ∧ kindOf c = kd := by
      cases kd with
      | call => obtain ⟨⟨sig, hr⟩, -⟩ := h; exact ⟨_, hr, true, rfl, rfl⟩
      | addr => obtain ⟨hr, -⟩ := h; exact ⟨_, hr, false, rfl, rfl⟩
    by_cases hkept : (r, kd) ∈ (g.funcs.map pruneFunc).flatMap refPairs
    · obtain ⟨f', hf', hm⟩ := List.mem_flatMap.mp hkept
      obtain ⟨k', hk', c', hc', rfl⟩ := refPairs_keyOf hm
      exact .inl (Proof.Opt.keyOf_foreign hc' ⟨f', by rw [prune_funcs]; exact hf', hk'⟩ (fun hd => hnd (defines_prune.mp hd)))
    · by_cases hi : (r, kd) ∈ g.imports
      · exact .inr ⟨imports_prune g hi, fun hd => hnd (defines_prune.mp hd)⟩
      · refine .inr ⟨?_, fun hd => hnd (defines_prune.mp hd)⟩
        rw [prune_eq]
        simp only [hany, ↓reduceIte]
        refine List.mem_append_right _ (mem_dedupPairs (List.mem_filter.mpr ⟨?_, ?_⟩))
        · exact List.mem_flatMap.mpr ⟨f, hf, hkd ▸ mem_refPairs hk hc⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨?_, ?_⟩
          · rw [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or]
            exact ⟨hkept, hi⟩
          · cases hdc : (definedSet g).contains r
            · rfl
            · exact (hnd (Proof.Opt.definedSet_defines hdc)).elim
  · exact .inr ⟨imports_prune g hi, fun hd => hnd (defines_prune.mp hd)⟩

end VerifiedCC.Proof.Prune
