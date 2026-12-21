/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Desig

/-!
# The designation invariant's blocks along the memory operations

`TyKeep m m'`: every block of `m'` is a block of `m` with the same
declared type and size, so the facts of a block that depend only on
those (its volatile bits, `Block.VolatileAt`, and D1, `VolDeclOK`) carry
over (`VolDeclOK.keep`). The lemmas follow `VolKeep`'s
(VolAccess.lean), operation by operation; allocation adds a block
(`VolDeclOK.alloc`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- Every block of `m'` is one of `m` with the same declared type and size. -/
def TyKeep (m m' : C.Mem) : Prop :=
  ∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.ty = blk.ty ∧ blk'.size = blk.size

namespace TyKeep

theorem refl (m : C.Mem) : TyKeep m m := fun _ blk h => ⟨blk, h, rfl, rfl⟩

theorem trans {m₁ m₂ m₃ : C.Mem} (h₁ : TyKeep m₁ m₂) (h₂ : TyKeep m₂ m₃) : TyKeep m₁ m₃ := fun b blk h => by
  obtain ⟨blk₂, hb₂, ht₂, hs₂⟩ := h₂ b blk h
  obtain ⟨blk₁, hb₁, ht₁, hs₁⟩ := h₁ b blk₂ hb₂
  exact ⟨blk₁, hb₁, ht₂.trans ht₁, hs₂.trans hs₁⟩

theorem of_blocks {m m' : C.Mem} (h : m'.blocks = m.blocks) : TyKeep m m' :=
  fun _ blk hb => ⟨blk, h ▸ hb, rfl, rfl⟩

/-- Replacing a block by one of its declared type and size. -/
theorem update {m : C.Mem} {b : C.BlockId} {blk blk' : C.Block} (hb : m.blocks b = some blk)
    (ht : blk'.ty = blk.ty) (hs : blk'.size = blk.size) : TyKeep m (m.update b blk') := by
  intro b' blk'' hb''
  rw [update_blocks] at hb''
  split at hb''
  · next he => cases hb''; subst he; exact ⟨blk, hb, ht, hs⟩
  · exact ⟨blk'', hb'', rfl, rfl⟩

theorem setBytes {m : C.Mem} {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) (o : Nat)
    (bs : List C.AByte) : TyKeep m (m.update b (C.Mem.setBytes blk o bs)) :=
  update hb rfl rfl

theorem commit (m : C.Mem) (p : C.Ptr) (s : Bool) : TyKeep m (m.commit p s) :=
  of_blocks (commit_blocks m p s)

theorem commitAdd (m : C.Mem) (p : C.Ptr) (k : Int) : TyKeep m (m.commitAdd p k) :=
  of_blocks (commitAdd_blocks m p k)

theorem reveal {m m' : C.Mem} {b : C.BlockId} {a : Nat} (h : Reveal m b m' a) : TyKeep m m' := by
  cases h with
  | known => exact refl _
  | @fresh blk _ hb => exact update hb rfl rfl

theorem revealPtr {m m' : C.Mem} {q : C.Ptr} (h : RevealPtr m q m') : TyKeep m m' := by
  cases h with
  | blk hr => exact reveal hr
  | addr => exact refl _
  | amb hr => exact reveal hr

theorem revealDead {m m' : C.Mem} {q : C.Ptr} (h : RevealDead m q m') : TyKeep m m' := by
  cases h with
  | known => exact refl _
  | @fresh _ _ blk _ hb => exact update hb rfl rfl
  | none => exact refl _
  | other => exact refl _

theorem revealFrags {m m' : C.Mem} {bs : List C.AByte} (h : RevealFrags m bs m') : TyKeep m m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ hq _ ih => exact (revealPtr hq).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem expose {m m' : C.Mem} {b a} (h : Expose m b m' a) : TyKeep m m' := by
  cases h with
  | @mk m₁ blk _ hr hb => exact (reveal hr).trans (update hb rfl rfl)

theorem ptrToInt {m m' : C.Mem} {p v} (h : PtrToInt m p m' v) : TyKeep m m' := by
  cases h with
  | blk _ _ h => exact expose h
  | addr => exact refl _
  | amb h => exact expose h

theorem exposeFrags {m m' : C.Mem} {bs} (h : ExposeFrags m bs m') : TyKeep m m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ h _ ih => exact (ptrToInt h).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem decode {m m' : C.Mem} {c bs v} (h : Decode m c bs m' v) : TyKeep m m' := by
  cases h with
  | ptrWhole => exact refl _
  | ptrInts _ h => exact (revealFrags h).trans (of_blocks rfl)
  | int h => exact exposeFrags h
  | bool h => exact exposeFrags h
  | flt h => exact exposeFrags h
  | cplx h => exact exposeFrags h
  | indet _ _ h => exact exposeFrags h
  | ptrIndet _ h => exact revealFrags h
  | fnWhole => exact refl _
  | fnInts _ h => exact revealFrags h
  | fnIndet _ h => exact revealFrags h

theorem load {m m' : C.Mem} {c al p b off v} (h : m.Load c al p b off m' v) : TyKeep m m' := by
  cases h with
  | mk _ _ hd => exact (commit m p true).trans (decode hd)

theorem loadV {m m' : C.Mem} {c al p b off v} (h : m.LoadV c al p b off m' v) : TyKeep m m' := by
  rcases loadV_cases h with ⟨h, -⟩ | ⟨_, _, _, _, rfl, hl, hb, -, hu, rfl, -⟩
  · exact load h
  · obtain ⟨-, hb₀⟩ := pick_mem hl hb hu
    exact (load hl).trans (setBytes hb₀ _ _)

theorem free {m : C.Mem} {b : C.BlockId} {blk : C.Block} (hb : m.blocks b = some blk) : TyKeep m (m.free b blk) := by
  intro b' blk' hb'
  rw [free_blocks] at hb'
  split at hb'
  · next he => cases hb'; subst he; exact ⟨blk, hb, rfl, rfl⟩
  · exact ⟨blk', hb', rfl, rfl⟩

theorem freeAll : ∀ (bs : List Spike.BlockId) (m : C.Mem), TyKeep m (m.freeAll bs)
  | [], m => refl m
  | b :: bs, m => by
    simp only [C.Mem.freeAll]
    split
    · rename_i blk hb
      exact (free hb).trans (freeAll bs _)
    · exact freeAll bs m

end TyKeep

/-- D1 carries over to a memory whose blocks keep their declared types and sizes. -/
theorem VolDeclOK.keep {m m' : C.Mem} (h : VolDeclOK m) (hk : TyKeep m m') : VolDeclOK m' := by
  intro b blk' O hb ht
  obtain ⟨blk, hb₀, hty, hsz⟩ := hk b blk' hb
  rcases h b blk O hb₀ (hty ▸ ht) with h₁ | h₁
  · refine .inl fun j k hv => h₁ j k ?_
    unfold C.Block.VolatileAt at hv ⊢
    rwa [← hty, ← hsz]
  · exact .inr h₁

/-- D1 after allocating a block whose declared type has no volatile bit
or a volatile part. -/
theorem VolDeclOK.alloc {m : C.Mem} (h : VolDeclOK m) {n al t k o} {rl : Bool}
    (ht : ∀ O, t = .declared O → (∀ j k, ¬ C.VolatileAt O n j k) ∨ hasVolatile O.type = true) :
    VolDeclOK (m.alloc n al t k o rl).1 := by
  intro b blk O hb hty
  rw [alloc_blocks] at hb
  split at hb
  · cases hb
    rcases ht O hty with h₁ | h₁
    · refine .inl fun j k hv => ?_
      unfold C.Block.VolatileAt at hv
      simp only [newBlock] at hv hty
      subst hty
      exact h₁ j k hv.2
    · exact .inr h₁
  · exact h b blk O hb hty

end VerifiedCC.Proof.Lower
