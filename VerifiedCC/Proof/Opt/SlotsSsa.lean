/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Proof.Ssa.Preserve

/-!
# SSA construction keeps a slot discipline

docs/design/OPT.md, section 2.2. Construction renames temporaries and
adds block parameters, edge arguments and possibly a fresh entry block
that jumps to the old entry; it keeps every `alloc` and `free` and every
edge's target. So an annotation of the input is one of the output, with
the fresh entry given the old entry's set (`ssa_slotDisc`).
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt VerifiedCC.Compile.Ssa
open VerifiedCC.Proof.Ssa

/-- `tailOk` reads only the `alloc`s and `free`s and the terminator's
targets, which renaming keeps. -/
theorem tailOk_rw (A : IR.Label → List SlotId) (N : Nat) (phi : IR.Label → List ATemp) (σ' : Env) (t : Term) :
    ∀ (D : List SlotId) (σ : Env) (n : Nat) (is : List Inst),
      tailOk A D (rwBody N σ n is) (rwTerm N phi σ' t) = tailOk A D is t
  | D, _, _, [] => by
    simp only [rwBody, tailOk, edges_rwTerm, List.all_map, Function.comp_def, rwEdge]
    rfl
  | D, σ, n, .op i :: is => by simp only [rwBody, rwInst, tailOk]; exact tailOk_rw A N phi σ' t D _ _ is
  | D, σ, n, .alloc ss :: is => by simp only [rwBody, rwInst, tailOk]; rw [tailOk_rw A N phi σ' t]
  | D, σ, n, .free ss :: is => by simp only [rwBody, rwInst, tailOk]; exact tailOk_rw A N phi σ' t _ _ _ is
  | D, σ, n, .dynAlloc .. :: is | D, σ, n, .alloca .. :: is => by
    simp only [rwBody, rwInst, tailOk]; exact tailOk_rw A N phi σ' t _ _ _ is
  | D, σ, n, .callMem .. :: is | D, σ, n, .endFull :: is => by
    simp only [rwBody, rwInst, tailOk]; exact tailOk_rw A N phi σ' t _ _ _ is

theorem funcDisc_pre {f : Func} (hf : FuncOk f) (h : FuncDisc f) : FuncDisc (pre f) := by
  obtain ⟨A, hA⟩ := h
  unfold pre
  split
  · obtain ⟨eb, heb, -⟩ := hf.entry
    have hen : f.entry ≠ maxLabel f + 1 := fun e =>
      Nat.not_succ_le_self _ (e ▸ le_maxLabel_of_block heb)
    refine ⟨fun l => if l = maxLabel f + 1 then A f.entry else A l, ?_⟩
    simp only [funcOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA ⊢
    refine ⟨fun p hp => by simpa [addEntry] using hA.1 p hp, ?_⟩
    rintro ⟨l, b⟩ hlb
    simp only [addEntry, List.mem_append, List.mem_singleton] at hlb
    rcases hlb with hlb | hlb
    · have hl : l ≠ maxLabel f + 1 := fun e => Nat.not_succ_le_self _ (e ▸ le_maxLabel hlb)
      simp only [hl, ↓reduceIte]
      rw [← tailOk_congr (A := A) (fun e he => ?_)]
      · exact hA.2 _ hlb
      · obtain ⟨cb, hcb, -⟩ := hf.edges l b hlb e he
        have : e.target ≠ maxLabel f + 1 := fun h' => Nat.not_succ_le_self _ (h' ▸ le_maxLabel_of_block hcb)
        simp [this]
    · cases hlb
      simp [tailOk, Term.edges, hen]
  · exact ⟨A, hA⟩

theorem funcDisc_func {f : Func} (hf : FuncOk f) (h : FuncDisc f) : FuncDisc (func f) := by
  cases hk : ok f with
  | false => rw [func_not_ok hk]; exact h
  | true =>
    obtain ⟨A, hA⟩ := funcDisc_pre hf h
    refine ⟨A, ?_⟩
    simp only [funcOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA ⊢
    refine ⟨fun p hp => ?_, fun lb hlb => ?_⟩
    · rw [func_entry hk]
      exact hA.1 p (by rw [pre_params]; exact hp)
    · obtain ⟨b, hb, he⟩ := mem_func_blocks hk hlb
      rw [he]
      simp only [rwBlock]
      rw [tailOk_rw]
      exact hA.2 _ hb

/-- **Construction keeps a slot discipline.** -/
theorem ssa_slotDisc {g : Cfg.Unit} (hok : Cfg.Ok g) (h : SlotDisc g) : SlotDisc (ssa g) := by
  intro f hf
  simp only [ssa, List.mem_map] at hf
  obtain ⟨f, hf, rfl⟩ := hf
  exact funcDisc_func (hok f hf) (h f hf)

end VerifiedCC.Proof.Opt
