/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Alloc
import VerifiedCCSpec.C.Varargs

/-!
# The memory of a variadic entry

`C.CallStep.internalVa` allocates the register save area and the
overflow area after the parameters and installs the layout in them
(`Mem.vaInstall`). This file gives the memory facts of that step: the
installation keeps the memory invariant and every block
(`vaInstall_pres`), and so does the whole entry once its final memory
is placed (`vaEntry_pres`); the two areas are new, live blocks of the
units (`vaEntry_reg`, `vaEntry_ovf`).

Owner: lane A (`C.progress`, `Lower.correct`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem

/-- The memory of a variadic entry after the parameters' memory `m`: the
two areas allocated, of `osz` bytes for the overflow area, and the
layout installed. -/
def vaEntryMem (m : Mem) (osz : Nat) (lay : List VaSlot) : Mem :=
  ((m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.alloc osz 16 .untyped [] (.object true) .unit
    false).1.vaInstall m.next (m.next + 1) lay

/-- **Installing a layout keeps the invariant and every block.** -/
theorem vaInstall_pres (R O : BlockId) (lay : List VaSlot) : ∀ m : Mem, Pres m (m.vaInstall R O lay) := by
  induction lay with
  | nil => exact Pres.refl
  | cons x r ih =>
    intro m
    obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := x
    cases pl with
    | reg off =>
      simp only [Mem.vaInstall]
      apply Pres.trans (setAt_pres m R off bs)
      apply Pres.trans _ (ih _)
      exact pres_of_blocks rfl rfl rfl
    | ovf off =>
      simp only [Mem.vaInstall]
      apply Pres.trans (setAt_pres m O off bs)
      apply Pres.trans _ (ih _)
      exact pres_of_blocks rfl rfl rfl

/-- A block after `setAt` is the block before with new contents. -/
theorem setAt_blocks {m : Mem} {R off : Nat} {bs : List AByte} {b : BlockId} {blk : Block}
    (h : (m.setAt R off bs).blocks b = some blk) :
    ∃ blk₀, m.blocks b = some blk₀ ∧ blk = { blk₀ with contents := blk.contents } := by
  unfold Mem.setAt at h
  split at h
  · next blk' hb =>
    rw [update_blocks] at h
    split at h
    · next he => subst he; cases h; exact ⟨blk', hb, rfl⟩
    · exact ⟨blk, h, rfl⟩
  · exact ⟨blk, h, rfl⟩

/-- **A block after installing a layout is the block before with new
contents**: its kind, size, liveness and volatile ranges are kept. -/
theorem vaInstall_blocks (R O : BlockId) (lay : List VaSlot) : ∀ (m : Mem) (b : BlockId) (blk : Block),
    (m.vaInstall R O lay).blocks b = some blk →
    ∃ blk₀, m.blocks b = some blk₀ ∧ blk = { blk₀ with contents := blk.contents } := by
  induction lay with
  | nil => intro m b blk h; exact ⟨blk, h, rfl⟩
  | cons x r ih =>
    intro m b blk h
    obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := x
    cases pl with
    | reg off =>
      simp only [Mem.vaInstall] at h
      obtain ⟨blk₁, h₁, e₁⟩ := ih _ b blk h
      obtain ⟨blk₀, h₀, e₀⟩ := setAt_blocks (m := m) h₁
      exact ⟨blk₀, h₀, by rw [e₁, e₀]⟩
    | ovf off =>
      simp only [Mem.vaInstall] at h
      obtain ⟨blk₁, h₁, e₁⟩ := ih _ b blk h
      obtain ⟨blk₀, h₀, e₀⟩ := setAt_blocks (m := m) h₁
      exact ⟨blk₀, h₀, by rw [e₁, e₀]⟩

theorem vaInstall_next (R O : BlockId) (lay : List VaSlot) : ∀ m : Mem, (m.vaInstall R O lay).next = m.next := by
  induction lay with
  | nil => intro m; rfl
  | cons x r ih =>
    intro m
    obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := x
    cases pl <;>
    · refine (ih _).trans ?_
      show (Mem.setAt m _ _ bs).next = m.next
      unfold Mem.setAt; split <;> rfl

/-- A placement of a memory with a block allocated places the memory
before it, which has no block at the new one's identifier. -/
theorem consistent_alloc_back {m : Mem} {n al : Nat} {ty : DeclTy} {v : List (Nat × Nat)} {k : BlockKind}
    {o : Owner} {rl : Bool} {pl : BlockId → Nat} (hn : m.blocks m.next = none)
    (hc : Consistent (m.alloc n al ty v k o rl).1 pl) : Consistent m pl := by
  have hblk : ∀ b blk, m.blocks b = some blk → (m.alloc n al ty v k o rl).1.blocks b = some blk := by
    intro b blk hb
    have hne : b ≠ m.next := fun h => by rw [h, hn] at hb; cases hb
    simp only [alloc_blocks, hne, ↓reduceIte]; exact hb
  exact ⟨fun b blk hb => hc.1 b blk (hblk b blk hb),
    fun b b' blk blk' hne hb hb' h₁ h₂ => hc.2.1 b b' blk blk' hne (hblk b blk hb) (hblk b' blk' hb') h₁ h₂,
    fun c hcm => hc.2.2 c hcm⟩

/-- **A variadic entry keeps the invariant and every block**, once its
memory with both areas allocated is placed (`CallStep.internalVa`'s
premise). -/
theorem vaEntry_pres {m : Mem} {osz : Nat} {lay : List VaSlot} (hw : MInv m)
    (hc : ∃ pl, Consistent ((m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.alloc osz 16
      .untyped [] (.object true) .unit false).1 pl) : Pres m (vaEntryMem m osz lay) := by
  obtain ⟨pl, hpl⟩ := hc
  have hn₁ : (m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.blocks (m.next + 1) = none := by
    simp only [alloc_blocks, Nat.succ_ne_self, ↓reduceIte]; exact hw.bounded _ (Nat.le_succ _)
  have h₁ := alloc_pres (m := m) (n := vaRegSaveSize) (al := 16) (ty := .untyped) (v := []) (k := .object true)
    (o := .unit) (rl := false) ⟨pl, consistent_alloc_back hn₁ hpl⟩
  exact (h₁.trans (alloc_pres ⟨pl, hpl⟩)).trans (vaInstall_pres _ _ _ _)

/-- The register save area is a new live block of the units. -/
theorem vaEntry_reg {m : Mem} {osz : Nat} {lay : List VaSlot} (hw : MInv m)
    (hc : ∃ pl, Consistent ((m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.alloc osz 16
      .untyped [] (.object true) .unit false).1 pl) :
    ∃ blk, (vaEntryMem m osz lay).blocks m.next = some blk ∧ blk.alive = true ∧ blk.owner = .unit := by
  obtain ⟨pl, hpl⟩ := hc
  have hn₁ : (m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.blocks (m.next + 1) = none := by
    simp only [alloc_blocks, Nat.succ_ne_self, ↓reduceIte]; exact hw.bounded _ (Nat.le_succ _)
  have h₁ := alloc_pres (m := m) (n := vaRegSaveSize) (al := 16) (ty := .untyped) (v := []) (k := .object true)
    (o := .unit) (rl := false) ⟨pl, consistent_alloc_back hn₁ hpl⟩ hw
  have h₂ := alloc_pres ⟨pl, hpl⟩ h₁.1
  have h₃ := vaInstall_pres m.next (m.next + 1) lay _ h₂.1
  exact keep_alive_unit (h₂.2.trans h₃.2) ⟨_, alloc_new _ _ _ _ _, rfl, rfl⟩

/-- So is the overflow area. -/
theorem vaEntry_ovf {m : Mem} {osz : Nat} {lay : List VaSlot} (hw : MInv m)
    (hc : ∃ pl, Consistent ((m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.alloc osz 16
      .untyped [] (.object true) .unit false).1 pl) :
    ∃ blk, (vaEntryMem m osz lay).blocks (m.next + 1) = some blk ∧ blk.alive = true ∧ blk.owner = .unit := by
  obtain ⟨pl, hpl⟩ := hc
  have hn₁ : (m.alloc vaRegSaveSize 16 .untyped [] (.object true) .unit false).1.blocks (m.next + 1) = none := by
    simp only [alloc_blocks, Nat.succ_ne_self, ↓reduceIte]; exact hw.bounded _ (Nat.le_succ _)
  have h₁ := alloc_pres (m := m) (n := vaRegSaveSize) (al := 16) (ty := .untyped) (v := []) (k := .object true)
    (o := .unit) (rl := false) ⟨pl, consistent_alloc_back hn₁ hpl⟩ hw
  have h₂ := alloc_pres ⟨pl, hpl⟩ h₁.1
  have h₃ := vaInstall_pres m.next (m.next + 1) lay _ h₂.1
  exact keep_alive_unit h₃.2 ⟨_, alloc_new _ _ _ _ _, rfl, rfl⟩

theorem vaEntry_next {m : Mem} {osz : Nat} {lay : List VaSlot} : (vaEntryMem m osz lay).next = m.next + 2 := by
  unfold vaEntryMem; rw [vaInstall_next]; rfl

end VerifiedCC.Proof.CStep
