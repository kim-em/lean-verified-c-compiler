/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Promote

/-!
# What slot promotion's checker guarantees (M3-b)

docs/design/OPT.md, section 8 (M3). `promotable_spec`: a slot the
checker accepts (`Compile/Opt/Promote.lean`) is a static, non-dynamic,
non-parameter slot of a writable, non-volatile, non-atomic integer or
pointer type (`promotableType`), and every instruction and terminator
of the function either does not mention it or is one access of it
(`access`: a `plain` or `char` load, a store or an initialisation at the
slot's address, the stored value not mentioning it), all at one scalar
type of the slot's size (`accessTy`), at an alignment dividing the
slot's. `access_spec` spells an access out. This is the form slot
promotion's proof (M3-c) consumes.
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

/-- **What the checker guarantees.** A slot it accepts is a static slot
(`slotDecl`), not dynamic, not a parameter's, of a type it may keep in
a temporary (`promotableType`); no terminator mentions it, and every
instruction either does not mention it or is an access of it at one
type `t` of the slot's size (`accessTy`), at an alignment dividing the
slot's.

Nothing here says what a load of the slot reads. Slot promotion (M3-c)
must give the slot's temporary, as its value at the function's entry,
the slot's initial contents: indeterminate bytes, which an access may
read before any store (`PromoteTests.readFirst`). A promoted load must
then match what the memory semantics gives that load at its kind
(`plain` or `char`, `LoadKind`) on those bytes, not an assumed undefined
value. -/
theorem promotable_spec {f : Func} {s : SlotId} (h : promotable f s = true) :
    ∃ d t, f.slotDecl s = some d ∧ s ∉ f.dynIds ∧ s ∉ f.params.map (·.1) ∧ promotableType d.type = true ∧
      ∀ lb ∈ f.blocks, termCount s lb.2.term = 0 ∧ ∀ i ∈ lb.2.body,
        instCount s i = 0 ∨ ∃ ins al, i = .op ins ∧ access s ins = some (t, al) ∧ accessTy d t = true ∧
          al ≠ 0 ∧ d.align % al = 0 := by
  unfold promotable at h
  cases hd : f.slotDecl s with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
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
        refine ⟨d, .ptr, rfl, hdyn, hpar, h3, fun lb hlb => ⟨(hsp lb hlb).1, fun i hi => ?_⟩⟩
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
        refine ⟨d, t, rfl, hdyn, hpar, h3, fun lb hlb => ⟨(hsp lb hlb).1, fun i hi => ?_⟩⟩
        obtain ⟨bs, hbs, hm⟩ := (hsp lb hlb).2 i hi
        rcases instAccess_spec hbs with ⟨-, hc⟩ | ⟨ins, ⟨t', al⟩, rfl, hacc, rfl⟩
        · exact .inl hc
        · have := hall _ (hm _ List.mem_cons_self)
          simp only [beq_iff_eq, bne_iff_ne, ne_eq] at this
          obtain ⟨⟨rfl, hal⟩, hdiv⟩ := this
          exact .inr ⟨ins, al, rfl, hacc, hty, hal, by simpa using hdiv⟩

end VerifiedCC.Proof.Opt
