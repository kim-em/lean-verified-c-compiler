/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromotePass
import VerifiedCC.Proof.Opt.X64

/-!
# Slot promotion keeps x86-64's checks after the middle end (M3-c-3a)

docs/design/OPT.md, section 3.3 (M3), and section 2.1's back-end facts:
`promote_x64Keeps : X64Keeps promote`, the obligation a pass of the
schedule meets besides `Pass.Correct` (`Opt.schedule_x64Keeps`).

* The raw rewrite keeps the block parameters, the terminators, the
  header and each instruction it keeps, and adds only `set`s
  (`mem_rwBodyP_set`) and the prologue's plain loads of candidates'
  declared slots (`mem_prologueAt_load`, `sel_slot_mem`; M3-d-2, none
  while `parPm` is false), which `instExtraI` and `callTypedB` accept; the
  slots its blocks name are among the input's (`bodySlots_rwBodyP`: a
  replaced load's `set` names none, a write's added `set` its value's
  slots, which the write names).
* SSA construction of one function keeps the per-function facts of
  `ShapeExtraI` and `progExtra` (`func_x64`, `func_progExtra`, from
  `Ssa.ssa_shapeExtra` and `Ssa.ssa_progExtra` on a unit of that
  function alone); it may add block parameters and an entry block, so it
  keeps those facts, not the blocks themselves.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt
open VerifiedCC.Backend.X64.Select

/-! ### SSA construction of one function -/

/-- **SSA construction of one function keeps `ShapeExtraI`'s
per-function facts.** -/
theorem func_x64 (g : Cfg.Unit) {f : Func} (hp : ∀ lb ∈ f.blocks, lb.2.params.Nodup)
    (hs : ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)) (hx : FuncExtraI f) :
    (∀ lb ∈ (Compile.Ssa.func f).blocks, lb.2.params.Nodup) ∧
      (∀ lb ∈ (Compile.Ssa.func f).blocks, ∀ s ∈ blockSlots lb.2, s ∈ (Compile.Ssa.func f).slots.map (·.id)) ∧
      FuncExtraI (Compile.Ssa.func f) := by
  have h := Proof.Ssa.ssa_shapeExtra (g := { g with funcs := [f] })
    ⟨by simpa using hp, by simpa using hs, by simp, by simpa using hx⟩
  have hm : Compile.Ssa.func f ∈ (ssa { g with funcs := [f] }).funcs := by simp [ssa]
  exact ⟨h.blockParams _ hm, h.slotRefs _ hm, h.funcs _ hm⟩

/-- **SSA construction of one function keeps `progExtra`'s
per-function facts.** -/
theorem func_progExtra (g : Cfg.Unit) {f : Func}
    (h : (f.slots.all fun d => decide (0 < d.size) && decide (0 < d.align ∧ 16 % d.align = 0)) &&
      f.blocks.all (fun lb => lb.2.body.all callTypedB && retTypedB f lb.2.term) = true) :
    ((Compile.Ssa.func f).slots.all fun d => decide (0 < d.size) && decide (0 < d.align ∧ 16 % d.align = 0)) &&
      (Compile.Ssa.func f).blocks.all (fun lb => lb.2.body.all callTypedB && retTypedB (Compile.Ssa.func f) lb.2.term) =
        true := by
  have h' := Proof.Ssa.ssa_progExtra (g := { g with funcs := [f] }) (by simpa [progExtra] using h)
  simpa [progExtra, ssa] using h'

/-! ### The raw rewrite -/

theorem exprSlots_roundExpr : ∀ (t : Sty) (e : Expr t), exprSlots (roundExpr t e) = exprSlots e
  | .int _ _, _ => rfl
  | .ptr, _ => rfl
  | .flt _, _ => rfl

/-- The slots of what the raw rewrite makes of an instruction are among
the instruction's. -/
theorem instSlots_rwInstP {C : Std.HashMap SlotId Cand} {D : Claims} {N : Nat} {st : St} {i : Inst} {s : SlotId}
    (h : s ∈ (rwInstP C D N st i).flatMap Backend.X64.Select.instSlots) : s ∈ Backend.X64.Select.instSlots i := by
  rcases Promote.rwInstP_cases C D N st i with e | ⟨ty, x, p, al, k, c, rfl, e⟩ |
      ⟨ty, sl, ex, al, c, hw, -, -, -, e⟩
  · rw [e] at h; simpa using h
  · rw [e] at h; simp [Backend.X64.Select.instSlots, Backend.X64.Select.instrSlots, exprSlots] at h
  · rw [e] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at h
    rcases h with h | h
    · exact h
    · simp only [Backend.X64.Select.instSlots, Backend.X64.Select.instrSlots, exprSlots_roundExpr] at h
      rcases hw with rfl | rfl <;> simp [Backend.X64.Select.instSlots, Backend.X64.Select.instrSlots, h]

theorem bodySlots_rwBodyP {C : Std.HashMap SlotId Cand} {D : Claims} {N : Nat} {s : SlotId} :
    ∀ {st : St} {is : List Inst}, s ∈ (rwBodyP C D N st is).flatMap Backend.X64.Select.instSlots → s ∈ is.flatMap Backend.X64.Select.instSlots
  | _, [], h => by simp [rwBodyP] at h
  | st, i :: is, h => by
    simp only [rwBodyP, List.flatMap_append, List.mem_append, List.flatMap_cons] at h ⊢
    rcases h with h | h
    · exact .inl (instSlots_rwInstP h)
    · exact .inr (bodySlots_rwBodyP h)

/-- A candidate of the selection has a declared slot. -/
theorem sel_slot_mem {f : Func} {c : Cand} (hc : c ∈ (selection f).cands) : c.slot ∈ f.slots.map (·.id) := by
  have h := (selOk_cands (Priv.selection_cands hc)).2 c hc
  simp only [candOk, Bool.and_eq_true, declTab_get] at h
  have h1 := h.1.1.1.1
  have hd : f.slotDecl c.slot = some c.decl := by
    revert h1; cases f.slotDecl c.slot <;> simp [Option.isEqSome]
  obtain ⟨hm, he⟩ := Bridge.slotDecl_mem hd
  exact List.mem_map.mpr ⟨_, hm, he⟩

/-- The prologue's slots are candidates'. -/
theorem prologueAt_slots {f : Func} {cs : List Cand} {l : IR.Label} {s : SlotId}
    (h : s ∈ (prologueAt f cs l).flatMap Backend.X64.Select.instSlots) : ∃ c ∈ cs, s = c.slot := by
  obtain ⟨j, hj, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨c, hc, -, x, a, rfl⟩ := mem_prologueAt_load hj
  exact ⟨c, hc, by simpa [Backend.X64.Select.instSlots, Backend.X64.Select.instrSlots, exprSlots] using hs⟩

theorem instExtraI_set {t : Sty} (x : Temp t) (e : Expr t) : instExtraI (.op (.set x e)) = true := rfl

theorem callTypedB_set {t : Sty} (x : Temp t) (e : Expr t) : callTypedB (.op (.set x e)) = true := rfl

/-- **The raw rewrite keeps `ShapeExtraI`'s per-function facts.** -/
theorem rwFunc_x64 {f : Func} (hp : ∀ lb ∈ f.blocks, lb.2.params.Nodup)
    (hs : ∀ lb ∈ f.blocks, ∀ s ∈ blockSlots lb.2, s ∈ f.slots.map (·.id)) (hx : FuncExtraI f) :
    (∀ lb ∈ (rwFunc f).blocks, lb.2.params.Nodup) ∧
      (∀ lb ∈ (rwFunc f).blocks, ∀ s ∈ blockSlots lb.2, s ∈ (rwFunc f).slots.map (·.id)) ∧
      FuncExtraI (rwFunc f) := by
  refine ⟨params_rwFuncWith hp, ?_, ⟨?_, ?_, hx.params, hx.dyns⟩⟩
  · rintro ⟨l, b'⟩ hm s hs'
    obtain ⟨b, hb, rfl⟩ := mem_rwFuncWith_blocks hm
    simp only [blockSlots, rwBlk, List.flatMap_append, List.mem_append] at hs'
    rcases hs' with (h | h) | h
    · obtain ⟨c, hc, rfl⟩ := prologueAt_slots h
      exact (sel_slot_mem hc : c.slot ∈ f.slots.map (·.id))
    · exact hs (l, b) hb s (List.mem_append.mpr (.inl (bodySlots_rwBodyP h)))
    · exact hs (l, b) hb s (List.mem_append.mpr (.inr h))
  · rintro ⟨l, b'⟩ hm i hi
    obtain ⟨b, hb, rfl⟩ := mem_rwFuncWith_blocks hm
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨c, -, -, x, a, rfl⟩ := mem_prologueAt_load hi
      rfl
    rcases mem_rwBodyP_set hi with hi | ⟨_, _, _, rfl⟩
    · exact hx.insts (l, b) hb i hi
    · rfl
  · rintro ⟨l, b'⟩ hm
    obtain ⟨b, hb, rfl⟩ := mem_rwFuncWith_blocks hm
    exact hx.terms (l, b) hb

/-- **The raw rewrite keeps `progExtra`'s per-function facts.** -/
theorem rwFunc_progExtra {f : Func}
    (h : (f.slots.all fun d => decide (0 < d.size) && decide (0 < d.align ∧ 16 % d.align = 0)) &&
      f.blocks.all (fun lb => lb.2.body.all callTypedB && retTypedB f lb.2.term) = true) :
    ((rwFunc f).slots.all fun d => decide (0 < d.size) && decide (0 < d.align ∧ 16 % d.align = 0)) &&
      (rwFunc f).blocks.all (fun lb => lb.2.body.all callTypedB && retTypedB (rwFunc f) lb.2.term) = true := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  rintro ⟨l, b'⟩ hm
  obtain ⟨b, hb, rfl⟩ := mem_rwFuncWith_blocks hm
  obtain ⟨h1, h2⟩ := h.2 (l, b) hb
  refine ⟨fun i hi => ?_, h2⟩
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨c, -, -, x, a, rfl⟩ := mem_prologueAt_load hi
    rfl
  rcases mem_rwBodyP_set hi with hi | ⟨_, _, _, rfl⟩
  · exact h1 i hi
  · rfl

/-! ### The pass -/

/-- **Slot promotion keeps x86-64's checks after the middle end.** -/
theorem promote_x64Keeps : X64Keeps promote := by
  intro g h₁ h₂
  have hF : ∀ f ∈ g.funcs, ∀ b : Bool,
      (∀ lb ∈ (promF b f).blocks, lb.2.params.Nodup) ∧
      (∀ lb ∈ (promF b f).blocks, ∀ s ∈ blockSlots lb.2, s ∈ (promF b f).slots.map (·.id)) ∧
      FuncExtraI (promF b f) := by
    intro f hf b
    cases b
    · exact ⟨h₁.blockParams f hf, h₁.slotRefs f hf, h₁.funcs f hf⟩
    · obtain ⟨r1, r2, r3⟩ := rwFunc_x64 (h₁.blockParams f hf) (h₁.slotRefs f hf) (h₁.funcs f hf)
      exact func_x64 g r1 r2 r3
  rw [promote_unit]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact (hF f hf _).1
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact (hF f hf _).2.1
  · simpa [List.map_map, Function.comp_def] using h₁.names
  · intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    exact (hF f hf _).2.2
  · simp only [progExtra, List.all_map, List.all_eq_true, Function.comp_apply] at h₂ ⊢
    intro f hf
    have h := h₂ f hf
    cases promEn f
    · exact h
    · exact func_progExtra g (rwFunc_progExtra h)

end VerifiedCC.Proof.Opt
