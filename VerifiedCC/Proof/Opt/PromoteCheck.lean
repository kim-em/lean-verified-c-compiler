/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Promote

/-!
# What slot promotion's checker guarantees (M3-b)

docs/design/OPT.md, section 3.3 (M3). `promotable_spec`: a slot the
checker accepts (`Compile/Opt/Promote.lean`) is a static, non-dynamic,
non-parameter slot of a writable, non-volatile, non-atomic integer or
pointer type (`promotableType`), and

* no terminator has an `Expr.slot s` occurrence, and every instruction
  either has none or is one access of `s` (`access`: a `plain` or `char`
  load, a store or an initialisation at the slot's address, the stored
  value not mentioning it), all at one scalar type of the slot's size
  (`accessTy`), at a positive alignment dividing the slot's. Lifetime
  operations (`alloc`, `free`, a return's frees) name `s` by its
  identifier, which is not an address occurrence;
* its loads are all of one `LoadKind` (`oneKind_spec`);
* there are start states of the blocks (`promotable_spec`'s witness,
  which `flowOk_spec` decomposes) such that the entry's state holds at
  the function's entry (no instance), every body meets `stepInst`'s
  requirements (each load of `s` after a full-width write into a live
  instance since its `alloc`; each store, initialisation and `free` of
  `s` of a live instance), and each body's final state gives what each
  successor's start state says.

`access_spec` spells an access out. This is the form slot promotion's
proof (M3-c) consumes. The invariant is of the blocks' syntax: that its
`live` and `set` bits describe an execution's instances and bytes (from
the function's entry, under M3-c's premises, #1578) is the operational
lemma M3-c proves over `Cfg.Step`.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

/-- **An access, spelled out**: a load of kind `plain` or `char`, a store
or an initialisation, at the address `.slot s`, whose stored value does
not mention `s`; it mentions `s` once. -/
theorem access_spec {s : SlotId} {i : Instr} {t : Sty} {al : Nat} (h : access s i = some (t, al)) :
    instrCount s i = 1 ∧
    ((∃ (x : Temp t) (k : LoadKind), i = .load x (.slot s) al k ∧ (k = .plain ∨ k = .char)) ∨
      (∃ v : Expr t, i = .store (.slot s) v al ∧ slotCount s v = 0) ∨
      (∃ v : Expr t, i = .init (.slot s) v al ∧ slotCount s v = 0)) := by
  unfold access at h
  split at h
  · rename_i t' x s' al' k
    split at h
    · next hc =>
      cases h
      obtain ⟨rfl, hk⟩ := hc
      exact ⟨by simp [instrCount, slotCount], .inl ⟨x, k, rfl, hk⟩⟩
    · cases h
  · rename_i t' s' v al'
    split at h
    · next hc =>
      cases h
      obtain ⟨rfl, hv⟩ := hc
      exact ⟨by simp [instrCount, slotCount, hv], .inr (.inl ⟨v, rfl, hv⟩)⟩
    · cases h
  · rename_i t' s' v al'
    split at h
    · next hc =>
      cases h
      obtain ⟨rfl, hv⟩ := hc
      exact ⟨by simp [instrCount, slotCount, hv], .inr (.inr ⟨v, rfl, hv⟩)⟩
    · cases h
  · cases h

theorem instAccess_spec {s : SlotId} {i : Inst} {bs : List (Sty × Nat)} (h : instAccess s i = some bs) :
    (bs = [] ∧ instCount s i = 0) ∨ ∃ ins a, i = .op ins ∧ access s ins = some a ∧ bs = [a] := by
  cases i with
  | op ins =>
    simp only [instAccess] at h
    cases ha : access s ins with
    | some a => rw [ha] at h; cases h; exact .inr ⟨ins, a, rfl, ha, rfl⟩
    | none =>
      rw [ha] at h
      simp only at h
      split at h
      · next hc => cases h; exact .inl ⟨rfl, hc⟩
      · cases h
  | _ =>
    simp only [instAccess] at h
    split at h
    · next hc => cases h; exact .inl ⟨rfl, hc⟩
    · cases h

theorem mapM_some {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM g = some bs → ∀ x ∈ l, ∃ b, g x = some b ∧ b ∈ bs
  | [], _, _, x, hx => by cases hx
  | y :: l, bs, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb, List.mem_cons_self⟩
    · obtain ⟨b', h1, h2⟩ := mapM_some hbs' x hx
      exact ⟨b', h1, List.mem_cons_of_mem _ h2⟩

/-- The fold of `accesses`, over any list of blocks. -/
theorem accesses_foldr_spec {s : SlotId} :
    ∀ {bl : List (Label × Block)} {as : List (Sty × Nat)},
      bl.foldr (fun lb acc => do
        let as ← acc
        if termCount s lb.2.term ≠ 0 then none
        let bs ← lb.2.body.mapM (instAccess s)
        pure (bs.flatten ++ as)) (some []) = some as →
      ∀ lb ∈ bl, termCount s lb.2.term = 0 ∧ ∀ i ∈ lb.2.body, ∃ bs, instAccess s i = some bs ∧ ∀ a ∈ bs, a ∈ as
  | [], _, _, lb, hlb => by cases hlb
  | b :: bl, as, h, lb, hlb => by
    simp only [List.foldr_cons] at h
    generalize hacc : bl.foldr _ (some []) = acc at h
    cases acc with
    | none => cases h
    | some as' =>
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · next ht =>
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨bs, hbs, rfl⟩ := h
        rcases List.mem_cons.mp hlb with rfl | hlb
        · refine ⟨by simpa using ht, fun i hi => ?_⟩
          obtain ⟨c, hc, hcm⟩ := mapM_some hbs i hi
          exact ⟨c, hc, fun a ha => List.mem_append_left _ (List.mem_flatten.mpr ⟨c, hcm, ha⟩)⟩
        · obtain ⟨h1, h2⟩ := accesses_foldr_spec hacc lb hlb
          refine ⟨h1, fun i hi => ?_⟩
          obtain ⟨c, hc, hcm⟩ := h2 i hi
          exact ⟨c, hc, fun a ha => List.mem_append_right _ (hcm a ha)⟩

/-- The loads of `s` are of one kind. -/
theorem oneKind_spec {f : Func} {s : SlotId} (h : oneKind f s = true) :
    ∃ k, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, ∀ k', instKind s i = some k' → k' = k := by
  have hmem : ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, ∀ k', instKind s i = some k' → k' ∈ kinds f s :=
    fun lb hlb i hi k' hk => List.mem_flatMap.mpr ⟨lb, hlb, List.mem_filterMap.mpr ⟨i, hi, hk⟩⟩
  unfold oneKind at h
  cases hks : kinds f s with
  | nil =>
    refine ⟨.plain, fun lb hlb i hi k' hk => ?_⟩
    have := hmem lb hlb i hi k' hk
    rw [hks] at this
    cases this
  | cons k ks =>
    rw [hks] at h
    simp only [List.all_eq_true, beq_iff_eq] at h
    refine ⟨k, fun lb hlb i hi k' hk => ?_⟩
    have := hmem lb hlb i hi k' hk
    rw [hks] at this
    rcases List.mem_cons.mp this with rfl | hm
    · rfl
    · exact h k' hm

/-- The analysis's invariant, spelled out. -/
theorem flowOk_spec {f : Func} {s : SlotId} {ins : Label → PState} (h : flowOk f s ins = true) :
    PState.entry.imp (ins f.entry) = true ∧
      ∀ lb ∈ f.blocks, ∃ o, stepBody s (ins lb.1) lb.2.body = some o ∧
        ∀ l' ∈ succLabels lb.2.term, o.imp (ins l') = true := by
  unfold flowOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun lb hlb => ?_⟩
  have := h.2 lb hlb
  split at this
  · cases this
  · next o ho => exact ⟨o, ho, by simpa using this⟩

/-- **What the checker guarantees.** A slot it accepts is a static slot
(`slotDecl`), not dynamic, not a parameter's, of a type it may keep in
a temporary (`promotableType`); no terminator has an `Expr.slot s`
occurrence (a return's `first` names slots by identifier, dynamic ones
by `Cfg` well-formedness), and every instruction either has none or is
an access of it at one type `t` of the slot's size (`accessTy`), at a
positive alignment dividing the slot's; its loads are of one kind; and
the lifetime analysis's invariant holds of some start states.

So, by the operational lemma M3-c proves (on an execution from the
function's entry, under its premises), every load of `s` follows a
successful full-width write into the current instance since its `alloc`
(C17 6.2.4p2, p6; 6.7.9p10; `Mem.alloc`'s indeterminate bytes are never
what it reads first), and every write and `free` of `s` is of a live
instance. Not said here, and slot promotion's (M3-c), two obligations:

* the writes' failures: every removed store's or initialisation's value
  is encodable (`Mem.encode`; a `.void` from a `ret none` is not), or
  the pass keeps the write's check;
* the loads' results and memory effects: the stored value is
  determinate, or the pass keeps the affected accesses. `Mem.encode`
  accepts `.undef`, so a stored indeterminate value writes
  indeterminate bytes, which a later `char` load may pick, fixing the
  bytes and giving a determinate value where the temporary's `.undef`
  could go `wrong` (`Mem.LoadV`, at that load's kind and memory state;
  a later load reads the bytes the pick installed).

M3-c also writes the temporary back only into a live instance. -/
theorem promotable_spec {f : Func} {s : SlotId} (h : promotable f s = true) :
    ∃ d t, f.slotDecl s = some d ∧ s ∉ f.dynIds ∧ s ∉ f.params.map (·.1) ∧ promotableType d.type = true ∧
      (∀ lb ∈ f.blocks, termCount s lb.2.term = 0 ∧ ∀ i ∈ lb.2.body,
        instCount s i = 0 ∨ ∃ ins al, i = .op ins ∧ access s ins = some (t, al) ∧ accessTy d t = true ∧
          al ≠ 0 ∧ d.align % al = 0) ∧
      (∃ k, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, ∀ k', instKind s i = some k' → k' = k) ∧
      (∃ ins : Label → PState, PState.entry.imp (ins f.entry) = true ∧
        ∀ lb ∈ f.blocks, ∃ o, stepBody s (ins lb.1) lb.2.body = some o ∧
          ∀ l' ∈ succLabels lb.2.term, o.imp (ins l') = true) := by
  unfold promotable at h
  cases hd : f.slotDecl s with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hk⟩, hfl⟩ := h
    have hK := oneKind_spec hk
    have hdyn : s ∉ f.dynIds := by simpa using h1
    have hpar : s ∉ f.params.map (·.1) := by simpa using h2
    cases ha : accesses f s with
    | none => rw [ha] at h4; cases h4
    | some as =>
      rw [ha] at h4
      dsimp only at h4
      have hsp := accesses_foldr_spec ha
      -- The common type: the first access's, or any if there is none.
      cases hh : as.head? with
      | none =>
        have has : as = [] := List.head?_eq_none_iff.mp hh
        refine ⟨d, .ptr, rfl, hdyn, hpar, h3, fun lb hlb => ⟨(hsp lb hlb).1, fun i hi => ?_⟩, hK, ⟨flowIns f s, flowOk_spec hfl⟩⟩
        obtain ⟨bs, hbs, hm⟩ := (hsp lb hlb).2 i hi
        rcases instAccess_spec hbs with ⟨-, hc⟩ | ⟨ins, a, -, -, rfl⟩
        · exact .inl hc
        · exact absurd (hm a List.mem_cons_self) (by simp [has])
      | some p =>
        obtain ⟨t, al₀⟩ := p
        rw [hh] at h4
        dsimp only at h4
        simp only [Bool.and_eq_true, List.all_eq_true] at h4
        obtain ⟨hty, hall⟩ := h4
        refine ⟨d, t, rfl, hdyn, hpar, h3, fun lb hlb => ⟨(hsp lb hlb).1, fun i hi => ?_⟩, hK, ⟨flowIns f s, flowOk_spec hfl⟩⟩
        obtain ⟨bs, hbs, hm⟩ := (hsp lb hlb).2 i hi
        rcases instAccess_spec hbs with ⟨-, hc⟩ | ⟨ins, ⟨t', al⟩, rfl, hacc, rfl⟩
        · exact .inl hc
        · have := hall _ (hm _ List.mem_cons_self)
          simp only [beq_iff_eq, bne_iff_ne, ne_eq] at this
          obtain ⟨⟨rfl, hal⟩, hdiv⟩ := this
          exact .inr ⟨ins, al, rfl, hacc, hty, hal, by simpa using hdiv⟩

end VerifiedCC.Proof.Opt
