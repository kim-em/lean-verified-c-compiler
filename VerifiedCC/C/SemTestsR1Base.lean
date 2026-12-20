/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Fixtures of `SemTestsR1.lean` that prove no step

The helpers and memories of `SemTestsR1.lean` that other test modules use,
kept apart from its tests, so that a test importing them is not behind a
test of `SemTestsR1` that a mutation breaks first (scripts/mutation_check.py
runs a mutant's named test only once its imports build). No proof here is
of a call's entry (`BindParams`) or of a compound literal's step.
-/

namespace VerifiedCC.C.SemTestsR1

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

/-! ### Helpers -/

/-- Operands that touched nothing never conflict. -/
theorem noConflict_empty (fs : List Footprint) (h : ∀ f ∈ fs, f = []) : NoConflict fs := by
  rintro i j f g - hf - ⟨x, hx, -⟩
  rw [h f (List.mem_of_getElem? hf)] at hx
  cases hx

/-- An operand that touched nothing conflicts with no other. -/
theorem noConflict_nil_left (g : Footprint) : NoConflict [[], g] := by
  rintro i j f f' hij hf hf' ⟨x, hx, y, hy, -⟩
  match i, j, hf, hf' with
  | 0, _, hf, _ => cases hf; cases hx
  | _, 0, _, hf' => cases hf'; cases hy
  | 1, 1, _, _ => exact hij rfl
  | _ + 2, _, hf, _ => cases hf
  | _, _ + 2, _, hf' => cases hf'

/-- A node whose operands are all values that touched nothing has no
conflict at any evaluable position. -/
theorem noExprConflict_vals (n : ExprNode) (ty : QualType) (kids : List RExpr)
    (h : ∀ k ∈ kids, ∃ v, k = .val v []) : ¬ ExprConflict (.op n ty kids) := by
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, -, hi, -, hc⟩
  cases hp with
  | here =>
    obtain ⟨v, rfl⟩ := h ki (List.mem_of_getElem? (unseqKids_getElem? hi))
    first | exact hc.elim | (obtain ⟨x, hx, -⟩ := hc; simp [RExpr.touched] at hx)
  | kid hk hp' => obtain ⟨v, rfl⟩ := h _ (List.mem_of_getElem? hk); cases hp'

/-- A pointer into a block, at an offset that the access alignment
divides, when that alignment divides the block's, is aligned in every
consistent placement. -/
theorem aligned_of (m : Mem) (b : BlockId) (blk : Block) (off al : Nat) (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : Mem.Aligned m (.blk b off) al := by
  intro pl hc
  have h := (hc.1.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₁ (Nat.dvd_of_mod_eq_zero h)) h₂)

def constInt : QualType := .mk (.int .int) { const := true } none

def ptrTy : QualType := .mk (.pointer intTy) {} none

/-! ### Small memories -/

/-- Memories whose blocks fit the placement of block `b` at `16 (b + 1)`,
with no recorded comparison. -/
def Small (m : Mem) : Prop :=
  (∀ b blk, m.blocks b = some blk → b < 8 ∧ blk.size ≤ 16 ∧ blk.align ∣ 16 ∧ blk.addr = none) ∧
    m.constraints = []

theorem small_consistent (m : Mem) (h : Small m) : Mem.Consistent m (fun b => 16 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [h.2]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.1 b blk hb
    have hb8 : (b : Nat) < 8 := h₁
    have h0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h₃ (Nat.dvd_mul_right 16 (b + 1)))
    have hpos := (fun x : Nat => show 0 < 16 * (x + 1) by omega) b
    have hle := (fun x s : Nat => fun (_ : x < 8) (_ : s ≤ 16) => show 16 * (x + 1) + s ≤ Mem.addrBound from Nat.le_trans (by omega : 16 * (x + 1) + s ≤ 144) (by decide)) b _ hb8 h₂
    exact ⟨h0, hpos, Block.fits_of_le h0 hpos hle (by simp [h₄]), by simp [h₄]⟩
  · obtain ⟨-, h₂, -⟩ := h.1 b blk hb
    obtain ⟨-, h₂', -⟩ := h.1 b' blk' hb'
    have key : ∀ x y s s' : Nat, x ≠ y → s ≤ 16 → s' ≤ 16 →
        16 * (x + 1) + s ≤ 16 * (y + 1) ∨ 16 * (y + 1) + s' ≤ 16 * (x + 1) := by
      intros; omega
    exact key b b' _ _ hne h₂ h₂'

theorem small_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (h : Small m) (hn : m.next < 8) (h₁ : n ≤ 16) (h₂ : al ∣ 16) :
    Small (m.alloc n al ty [] (.object true) .unit false).1 := by
  refine ⟨fun b blk hb => ?_, h.2⟩
  simp only [Mem.alloc, Mem.update] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨hn, h₁, h₂, rfl⟩
  · exact h.1 b blk hb

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) :
    (m.commit p s).blocks = m.blocks ∧ (m.commit p s).constraints = m.constraints := by
  unfold Mem.commit
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem small_store (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (v : Val) (b off : Nat) (m' : Mem) (h : Small m)
    (hs : m.Initialise c al p v b off m') : Small m' := by
  cases hs with
  | mk _ hb _ =>
    refine ⟨fun b' blk' hb' => ?_, (commit_blocks m p true).2.trans h.2⟩
    simp only [Mem.update] at hb'
    split at hb'
    · cases hb'; subst_vars; have := h.1 _ _ hb; exact this
    · rw [(commit_blocks m p true).1] at hb'; exact h.1 b' blk' hb'

/-- The block of a parameter, fresh at clock `t`. -/
def parBlk (t : Nat) (ty : DeclTy) : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := t,
    died := none, volatile := [], kind := .object true, owner := .unit, ty }

end VerifiedCC.C.SemTestsR1
