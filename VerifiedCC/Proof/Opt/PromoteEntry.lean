/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteFlow
import VerifiedCC.Proof.Opt.PromoteParam

/-!
# Slot promotion's parameters at a function's entry (M3-d-2)

docs/design/OPT.md, section 3.3 (M3), M3-d's points 1 and 3. A step
entering a function (an internal call, `Cfg.CallStep.internal`, or a
call-in from the environment, `Cfg.Step.callIn`: a callback, or the
top-level entry from an empty stack) binds its parameters (`Cfg.BindParams`):
each parameter's slot gets a fresh block, initialised with its argument
at the parameter's chunk. With the parameters' slots distinct
(`Cfg.FuncOk`'s `paramsNodup`) and no argument indeterminate (`¬
Val.Indet`, weaker than promotion's `Determ`: the internal call refuses
an indeterminate one; a call-in's come from `OfAbi`,
`Proof.Opt.ofAbiList_not_indet`), an integer parameter's slot holds an
integer's encoding after the binding (`bindParams_par`): its instance is
a live object whose bytes at offset 0 are the encoding of some integer
value `v` at the parameter's type (`SlotHolds`), so the prologue's load
of it reads `roundVal t v` (`Proof.Opt.param_load`; an unsigned byte
bound to 300 reads 44, C17 6.3.1.3p2).
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Cand candTab)
open VerifiedCC.Proof.Opt (Determ)

/-- **A binding leaves the other slots' images** as they were. -/
theorem bindParams_other {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) {s : SlotId} (hs : s ∉ ps.map (·.1)) : σ' s = σ s := by
  induction h with
  | nil => rfl
  | @cons σ m s₀ t ps v vs d m₂ σ' m' bs _ _ _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hs
    rw [ih hs.2]
    simp [setSlot, hs.1]

/-- **An integer parameter's slot holds an integer after the binding**:
with the parameters' slots distinct and no argument indeterminate, a
slot the parameters' list binds at an integer type `t` has a live object
as instance, holding the encoding at `t` of some value `v` (the value
supplied to the encoding, the integer argument itself; a load reads it
converted, `roundVal`). -/
theorem bindParams_par {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) (hnd : (ps.map (·.1)).Nodup) (hv : ∀ v ∈ vs, ¬ v.Indet)
    {s : SlotId} {w : Bits} {sg : Bool} (hl : ps.lookup s = some (.int w sg)) :
    ∃ b v, σ' s = some b ∧ LiveObj m' b ∧ SlotHolds m' b (.int w sg) v := by
  induction h with
  | nil => simp at hl
  | @cons σ m s₀ t ps v vs d m₂ σ' m' bs _ _ hI hB ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases e : s = s₀
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      have hv₀ := hv v List.mem_cons_self
      have hblk₀ : (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2 = m.next := rfl
      have hlt : m.next < m₂.next :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Bridge.LiveOwner.OwnK.initialise hI).next
      have hk := Keep.bindParams hB (b := m.next) hlt
      have hσ' := bindParams_other hB hnd.1
      obtain ⟨blk, bs₀, hblk, hen, rfl⟩ := write_slot (.inr ⟨_, _, _, hI⟩)
      obtain ⟨z, rfl, -⟩ := Proof.Opt.param_encode_int hv₀ hen
      have hD : Determ (.int z) := .inl ⟨z, rfl⟩
      have hnb : (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).1.blocks m.next =
          some { size := d.size, align := d.align, contents := fun _ => .undef, alive := true, addr := none,
                 exposed := false, born := m.clock, died := none, kind := .object true, owner := .unit,
                 ty := f.tables.declTy u d.type, eff := fun _ => none, regLike := false } := by
        simp [Mem.alloc, Mem.update]
      rw [hblk₀, hnb] at hblk
      have hbl : blk.alive = true ∧ blk.kind = .object true := by cases hblk; exact ⟨rfl, rfl⟩
      rw [hblk₀] at hk
      refine ⟨m.next, .int z, ?_, ?_, ?_⟩
      · rw [hσ']; simp [setSlot]
      · exact liveObj_keep hk ⟨Mem.setBytes blk 0 bs₀, by simp [Mem.update], by simp [Mem.setBytes, hbl.1],
          by simp [Mem.setBytes, Block.isObject, hbl.2]⟩
      · refine slotHolds_keep hk ⟨hD, Mem.setBytes blk 0 bs₀, bs₀, by simp [Mem.update], hen, ?_⟩
        rw [← encode_length (by rfl) hD hen]; exact getBytes_setBytes
    · have hne : (s == s₀) = false := by simpa using e
      have hl' : ps.lookup s = some (.int w sg) := by
        simpa only [List.lookup, hne] using hl
      exact ih hnd.2 (fun v' hv' => hv v' (List.mem_cons_of_mem _ hv')) hl'

/-- **A parameter candidate's slot holds an integer after the binding**
of its function's parameters (`bindParams_par`, an existential value):
the candidate
binds it at its type, an integer type (`parOk`, `Proof.Opt.parOk_int`),
and the function's parameters' slots are distinct (`Cfg.FuncOk`). -/
theorem entry_par {fn : Func} (hok : FuncOk fn) {u : Nat} {m : Mem} {vs : List Val}
    {σ : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (hB : Cfg.BindParams fn u (fun _ => none) m fn.params vs σ m' bs) (hv : ∀ v ∈ vs, ¬ v.Indet) {c : Cand}
    (hc : c ∈ (selection fn).cands) (hp : c.par = true) :
    ∃ b v, σ c.slot = some b ∧ LiveObj m' b ∧ SlotHolds m' b c.ty v := by
  have hsel := Priv.selection_cands hc
  obtain ⟨-, hpo⟩ := (Proof.Opt.cand_specP hsel (Proof.Opt.cand_mem hsel hc)).2.2.2.2.1 hp
  obtain ⟨hl, ⟨w, sg, he⟩, -⟩ := Proof.Opt.parOk_int hpo
  rw [he] at hl ⊢
  exact bindParams_par hB hok.paramsNodup hv hl

end VerifiedCC.Proof.Opt.Promote
