/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Shape
import VerifiedCC.Backend.X64.Emit

/-!
# What SSA destruction keeps

docs/design/SSA.md, sections 4 and 5.5 (A4). A destructed function's
blocks are the original's, without parameters, self-moves and edge
arguments, with 64-bit register moves added, and blocks of moves on
split edges, under fresh labels. So the destructed unit is well formed
(`unit_ok`), and passes emission's checks against any sections whose
directives the original's checks accept (`unitChecks_unit`): the added
moves call nothing, name no slot and no symbol, and the terminators
return what the original's return. Placeability of the destructed unit's
own sections comes from emission (`emitUnit_placeable'`), not from the
original's.
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct

/-! ### Where the instructions and terminators come from -/

theorem mem_emF {f : Func} {e : Edge} {i : Mx.Instr} (h : i ∈ emF f e) : ∃ d s, i = mv d s := by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  exact ⟨_, _, rfl⟩

theorem mem_tailF {f : Func} {t : Term} {i : Mx.Instr} (h : i ∈ tailF f t) : ∃ d s, i = mv d s := by
  cases t with
  | jmp e => exact mem_emF h
  | _ => simp [tailF, tailMoves] at h

/-- An instruction of a destructed function: the original's, or a move. -/
theorem mem_body {f : Func} {lb : IR.Label × Block} (hlb : lb ∈ (func f).blocks) {i : Mx.Instr} (hi : i ∈ lb.2.body) :
    (∃ lb0 ∈ f.blocks, i ∈ lb0.2.body) ∨ ∃ d s, i = mv d s := by
  rw [func_blocks] at hlb
  rcases List.mem_append.mp hlb with h | h
  · obtain ⟨lb0, h0, rfl⟩ := List.mem_map.mp h
    rw [dB_eq] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact .inl ⟨lb0, h0, dropSelf_sub hi⟩
    · exact .inr (mem_tailF hi)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he, _⟩ := mem_splitsF (l' := lb.1) (b' := lb.2) h
    rw [he] at hi
    exact .inr (mem_emF hi)

/-- A terminator of a destructed function: the original's, destructed, or a
jump without arguments. -/
theorem mem_term {f : Func} {lb : IR.Label × Block} (hlb : lb ∈ (func f).blocks) :
    (∃ lb0 ∈ f.blocks, lb.2.term = dT f lb0.1 lb0.2.term) ∨ ∃ l, lb.2.term = .jmp ⟨l, []⟩ := by
  rw [func_blocks] at hlb
  rcases List.mem_append.mp hlb with h | h
  · obtain ⟨lb0, h0, rfl⟩ := List.mem_map.mp h
    exact .inl ⟨lb0, h0, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he, _⟩ := mem_splitsF (l' := lb.1) (b' := lb.2) h
    rw [he]
    exact .inr ⟨_, rfl⟩

/-! ### Well-formedness -/

theorem labels_func (f : Func) : (func f).blocks.map (·.1) = f.blocks.map (·.1) ++ (splitsF f).map (·.1) := by
  rw [func_blocks, List.map_append, List.map_map]; rfl

section
variable (blk : IR.Label → Option Block) (t : VReg) (base : Nat)

theorem splitOf_labels {l j : Nat} {e : Edge} {x : Nat} (h : x ∈ (splitOf blk t base l j e).map (·.1)) :
    x = splitLabel base l j := by
  unfold splitOf at h
  split at h
  · simp at h
  · simpa using h

theorem splits_labels {lb : IR.Label × Block} {x : Nat} (h : x ∈ (splits blk t base lb).map (·.1)) :
    ∃ j, j < 2 ∧ x = splitLabel base lb.1 j := by
  unfold splits at h
  split at h
  · rw [List.map_append] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨0, by omega, splitOf_labels blk t base h⟩
    · exact ⟨1, by omega, splitOf_labels blk t base h⟩
  · simp at h

theorem splitOf_length {l j : Nat} {e : Edge} : (splitOf blk t base l j e).length ≤ 1 := by
  unfold splitOf; split <;> simp

theorem splits_nodup (lb : IR.Label × Block) : ((splits blk t base lb).map (·.1)).Nodup := by
  unfold splits
  split
  · rename_i e₁ e₂ _
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, fun x hx y hy he => ?_⟩
    · have := splitOf_length blk t base (l := lb.1) (j := 0) (e := e₁)
      match h : splitOf blk t base lb.1 0 e₁ with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => rw [h] at this; simp at this
    · have := splitOf_length blk t base (l := lb.1) (j := 1) (e := e₂)
      match h : splitOf blk t base lb.1 1 e₂ with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => rw [h] at this; simp at this
    · have h1 := splitOf_labels blk t base hx
      have h2 := splitOf_labels blk t base hy
      subst he
      unfold splitLabel at h1 h2
      omega
  · simp

theorem flatMap_splits_labels {bl : List (IR.Label × Block)} {x : Nat}
    (h : x ∈ (bl.flatMap (splits blk t base)).map (·.1)) :
    ∃ lb ∈ bl, ∃ j, j < 2 ∧ x = splitLabel base lb.1 j := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨lb, hlb, hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, hj, he⟩ := splits_labels blk t base (List.mem_map.mpr ⟨p, hm, rfl⟩)
  exact ⟨lb, hlb, j, hj, he⟩

theorem flatMap_splits_nodup : ∀ {bl : List (IR.Label × Block)}, (bl.map (·.1)).Nodup →
    ((bl.flatMap (splits blk t base)).map (·.1)).Nodup
  | [], _ => by simp
  | lb :: bl, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨splits_nodup blk t base lb, flatMap_splits_nodup hn.2, fun x hx y hy he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := splits_labels blk t base hx
    obtain ⟨lb', hlb', j', hj', rfl⟩ := flatMap_splits_labels blk t base hy
    have he' : @Eq Nat (splitLabel base lb.1 j) (splitLabel base lb'.1 j') := he
    unfold splitLabel at he'
    have hl : @Eq Nat lb.1 lb'.1 := by omega
    exact hn.1 (hl ▸ List.mem_map.mpr ⟨lb', hlb', rfl⟩)

end

theorem labels_nodup {f : Func} (hok : f.Ok) : ((func f).blocks.map (·.1)).Nodup := by
  rw [labels_func, List.nodup_append]
  refine ⟨hok.labels, flatMap_splits_nodup _ _ _ hok.labels, fun x hx y hy he => ?_⟩
  obtain ⟨lb0, _, j, _, rfl⟩ := flatMap_splits_labels _ _ _ hy
  have h1 := lt_splitBase hx
  have h2 := splitLabel_ge f lb0.1 j
  have he' : @Eq Nat x (splitLabel (splitBase f) lb0.1 j) := he
  omega

/-- The edges of a destructed function go to blocks without parameters. -/
theorem edgeOk_jmp {f : Func} (hok : f.Ok) {l : IR.Label} {b : Block} (hb : f.block l = some b) {e : Edge}
    (he : e ∈ b.term.edges) : (func f).edgeOk ⟨e.target, []⟩ = true := by
  obtain ⟨bt, hbt, _⟩ := edge_target hok hb he
  unfold Func.edgeOk
  rw [block_dB hbt]
  rfl

theorem edgeOk_dT {f : Func} (hok : f.Ok) {l : IR.Label} {b : Block} (hb : f.block l = some b) {e : Edge}
    (he : e ∈ (dT f l b.term).edges) : (func f).edgeOk e = true := by
  cases ht : b.term with
  | jmp e₀ =>
    rw [ht, dT_jmp] at he
    simp only [Mx.Term.edges, List.mem_singleton] at he
    subst he
    exact edgeOk_jmp hok hb (by rw [ht]; simp [Mx.Term.edges])
  | br w c x y e₁ e₂ =>
    rw [ht, dT_br] at he
    simp only [Mx.Term.edges, List.mem_cons, List.not_mem_nil, or_false] at he
    have key : ∀ j, j < 2 → (func f).edgeOk (if (emF f (brEdge j e₁ e₂)).isEmpty then ⟨(brEdge j e₁ e₂).target, []⟩
        else ⟨splitLabel (splitBase f) l j, []⟩) = true := by
      intro j hj
      split
      · exact edgeOk_jmp hok hb (by rw [ht]; unfold brEdge; split <;> simp [Mx.Term.edges])
      · rename_i hE
        obtain ⟨b', hb'⟩ := block_split_some hb ht hj (by simpa using hE)
        unfold Func.edgeOk
        simp [hb', block_params_nil hb']
    rcases he with rfl | rfl
    · exact key 0 (by omega)
    · exact key 1 (by omega)
  | ret v => rw [ht, dT_ret] at he; simp [Mx.Term.edges] at he
  | trap => rw [ht, dT_trap] at he; simp [Mx.Term.edges] at he

theorem slots_mv (d s : VReg) : (mv d s).slots = [] := rfl

theorem slots_dropSelf {is : List Mx.Instr} {s : IR.SlotId} (h : s ∈ (dropSelf is).flatMap Mx.Instr.slots) :
    s ∈ is.flatMap Mx.Instr.slots := by
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨i, dropSelf_sub hi, hs⟩

theorem slots_moves {is : List Mx.Instr} (h : ∀ i ∈ is, ∃ d s, i = mv d s) {s : IR.SlotId} :
    s ∉ is.flatMap Mx.Instr.slots := by
  intro hs
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨d, s', rfl⟩ := h i hi
  simp [slots_mv] at hs

theorem slots_dT (f : Func) (l : IR.Label) (t : Term) : (dT f l t).slots = t.slots := by
  cases t <;> rfl

/-- **The destructed function is well formed.** -/
theorem func_ok {f : Func} (hok : f.Ok) : (func f).Ok where
  labels := labels_nodup hok
  entry := by
    obtain ⟨b, hb, _⟩ := hok.entry
    exact ⟨_, by rw [func_entry]; exact block_dB hb, rfl⟩
  edges := by
    intro lb hlb e he
    rw [func_blocks] at hlb
    rcases List.mem_append.mp hlb with h | h
    · obtain ⟨lb0, h0, rfl⟩ := List.mem_map.mp h
      exact edgeOk_dT hok (block_eq_of_mem hok h0) he
    · obtain ⟨l, b, w, c, x, y, e₁, e₂, j, hlb0, ht, hj, _, hb', _⟩ := mem_splitsF (l' := lb.1) (b' := lb.2) h
      rw [hb'] at he
      simp only [splitBlk, Mx.Term.edges, List.mem_singleton] at he
      subst he
      exact edgeOk_jmp hok (block_eq_of_mem hok hlb0) (by rw [ht]; unfold brEdge; split <;> simp [Mx.Term.edges])
  blockParams := by
    intro lb hlb
    rw [params_nil hlb]
    exact List.nodup_nil
  params := hok.params
  sig := hok.sig
  slots := hok.slots
  slotRefs := by
    intro lb hlb s hs
    rw [func_blocks] at hlb
    rcases List.mem_append.mp hlb with h | h
    · obtain ⟨lb0, h0, rfl⟩ := List.mem_map.mp h
      refine hok.slotRefs lb0 h0 s ?_
      simp only [Block.slots, dB_eq, slots_dT, List.flatMap_append, List.mem_append] at hs ⊢
      rcases hs with (hs | hs) | hs
      · exact .inl (slots_dropSelf hs)
      · exact absurd hs (slots_moves (fun i hi => mem_tailF hi))
      · exact .inr hs
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb', _⟩ := mem_splitsF (l' := lb.1) (b' := lb.2) h
      rw [hb'] at hs
      simp only [Block.slots, splitBlk, List.mem_append] at hs
      rcases hs with hs | hs
      · exact absurd hs (slots_moves (fun i hi => mem_emF hi))
      · simp [Mx.Term.slots] at hs

/-- **The destructed unit is well formed.** -/
theorem unit_ok {m : Mx.Unit} (h : m.Ok) : (Destruct.unit m).Ok where
  funcs := by
    intro f hf
    simp only [unit_funcs, List.mem_map] at hf
    obtain ⟨f, hf, rfl⟩ := hf
    exact func_ok (h.funcs f hf)
  names := by simpa [List.map_map, Function.comp_def] using h.names

/-! ### Emission's checks -/

theorem any_name_unit (m : Mx.Unit) (f : SymRef) :
    (Destruct.unit m).funcs.any (·.name == f) = m.funcs.any (·.name == f) := by
  simp [List.any_map, Function.comp_def]

theorem retWidthOk_dT (f : Func) (l : IR.Label) (t : Term) : retWidthOk (func f) (dT f l t) = retWidthOk f t := by
  cases t with
  | ret v => cases v <;> rfl
  | _ => rfl

/-- Destruction keeps the release-only condition: its moves are no
`release`, and it keeps every allocation (no allocation is a
self-move). -/
theorem releaseOk_func {f : Func} (h : releaseOk f = true) : releaseOk (func f) = true := by
  simp only [releaseOk, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
  by_cases hr : (func f).releases = false
  · exact .inl hr
  · right
    have hr' : f.releases = true := by
      simp only [Func.releases, Bool.not_eq_false, List.any_eq_true] at hr ⊢
      obtain ⟨lb, hlb, i, hi, hir⟩ := hr
      rcases mem_body hlb hi with ⟨lb0, h0, hi0⟩ | ⟨d, s, rfl⟩
      · exact ⟨lb0, h0, i, hi0, hir⟩
      · simp [mv, Mx.Instr.isRelease] at hir
    have hd := h.resolve_left (by rw [hr']; decide)
    simp only [Func.dynamic, List.any_eq_true] at hd ⊢
    obtain ⟨lb0, h0, i, hi, hia⟩ := hd
    refine ⟨(lb0.1, dB f lb0.1 lb0.2), ?_, i, ?_, hia⟩
    · rw [func_blocks]; exact List.mem_append_left _ (List.mem_map.mpr ⟨lb0, h0, rfl⟩)
    · rw [dB_eq]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨hi, ?_⟩)
      cases i <;> simp_all [isSelf, Mx.Instr.isDynAlloc]

/-- **Emission's checks of the destructed unit**, against the same
sections, from the original's. -/
theorem unitChecks_unit {m : Mx.Unit} {secs : List ObjSection} (h : unitChecks m secs = true) :
    unitChecks (Destruct.unit m) secs = true := by
  unfold unitChecks at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h8⟩ := h
  have hfun : ∀ f ∈ (Destruct.unit m).funcs, ∃ f0 ∈ m.funcs, f = func f0 := by
    intro f hf
    simp only [unit_funcs, List.mem_map] at hf
    obtain ⟨f0, hf0, rfl⟩ := hf
    exact ⟨f0, hf0, rfl⟩
  refine ⟨⟨⟨⟨⟨⟨?_, h2⟩, ?_⟩, h4⟩, h5⟩, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨f0, hf0, rfl⟩ := hfun f hf
    refine ⟨(h1 f0 hf0).1, fun lb hlb => ⟨fun i hi => ?_, ?_⟩⟩
    · rcases mem_body hlb hi with ⟨lb0, h0, hi0⟩ | ⟨d, s, rfl⟩
      · rw [show callResolved (Destruct.unit m) i = callResolved m i by
          cases i <;> simp only [callResolved, any_name_unit]]
        exact ((h1 f0 hf0).2 lb0 h0).1 i hi0
      · rfl
    · rcases mem_term hlb with ⟨lb0, h0, ht⟩ | ⟨l, ht⟩
      · rw [ht, retWidthOk_dT]; exact ((h1 f0 hf0).2 lb0 h0).2
      · rw [ht]; rfl
  · intro f hf lb hlb i hi
    obtain ⟨f0, hf0, rfl⟩ := hfun f hf
    rcases mem_body hlb hi with ⟨lb0, h0, hi0⟩ | ⟨d, s, rfl⟩
    · exact h3 f0 hf0 lb0 h0 i hi0
    · rfl
  · intro f hf lb hlb i hi
    obtain ⟨f0, hf0, rfl⟩ := hfun f hf
    rcases mem_body hlb hi with ⟨lb0, h0, hi0⟩ | ⟨d, s, rfl⟩
    · rw [show callDeclared (Destruct.unit m) i = callDeclared m i by
        cases i <;> simp only [callDeclared, any_name_unit, unit_decls]]
      exact h7 f0 hf0 lb0 h0 i hi0
    · rfl
  · intro f hf
    obtain ⟨f0, hf0, rfl⟩ := hfun f hf
    exact releaseOk_func (h8 f0 hf0)

end VerifiedCC.Proof.Destruct
