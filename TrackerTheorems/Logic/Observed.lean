/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK

/-!
# Observed memories between calls

A condition that compares pointers into one live block ends in an
observed memory (`Observed`, `VerifiedCCLogic/Cond.lean`): the same
blocks, with constraints added that hold in every placement. Such a
memory keeps the invariants of a whole program (`MemOK.observed`), and
an observation made after a transition that keeps a memory (`Keeps`)
moves back to that memory, before the transition (`Keeps.observed`). An observed memory reads as its
origin (`Observed.ptrCellAt_eq`, `Observed.cellVal_eq`), and a byte
write after observations is the observations after the write
(`Observed.setMem`). The end of a scope of distinct live blocks keeps a
memory sound (`MemOK.freeAll_alive`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

namespace Observed

variable {m m' : Mem}

theorem fresh (ho : Observed m m') (h : Mem.Fresh m) : Mem.Fresh m' := by
  intro b hb; rw [ho.blocks]; exact h b (ho.next ▸ hb)

/-- A block alive in `m` is below `next`. -/
theorem lt_next (hf : Mem.Fresh m) {b : BlockId} (hb : m.isAlive b) : b < m.next := by
  obtain ⟨blk, hb, -⟩ := hb
  exact Nat.lt_of_not_le fun hle => by rw [hf b hle] at hb; cases hb

theorem consBelow (ho : Observed m m') (hf : Mem.Fresh m) {N : Nat} (hN : m.next ≤ N) (h : ConsBelow m N) :
    ConsBelow m' N := by
  obtain ⟨cs, hc, hcs⟩ := ho.constraints
  intro c hcm
  rw [hc] at hcm
  rcases List.mem_append.mp hcm with hcm | hcm
  · have hlt : ∀ {b}, m.isAlive b → b < N := fun hal => Nat.lt_of_lt_of_le (lt_next hf hal) hN
    cases hcs c hcm with
    | sameBlock hal => exact ⟨hlt hal, hlt hal⟩
    | nullR hal => exact ⟨hlt hal, trivial⟩
    | nullL hal => exact ⟨trivial, hlt hal⟩
    | nullAmbR h₁ h₂ => exact ⟨⟨hlt h₁, hlt h₂⟩, trivial⟩
    | nullAmbL h₁ h₂ => exact ⟨trivial, ⟨hlt h₁, hlt h₂⟩⟩
    | addr => exact ⟨trivial, trivial⟩
    | apart _ h₁ h₂ ha₁ ha₂ => exact ⟨hlt ⟨_, h₁, ha₁⟩, hlt ⟨_, h₂, ha₂⟩⟩
  · exact h c hcm

theorem minv (ho : Observed m m') (h : MInv m) : MInv m' where
  bounded := ho.fresh h.bounded
  died b blk hb := h.died b blk (ho.blocks ▸ hb)
  consistent := by obtain ⟨pl, hpl⟩ := h.consistent; exact ⟨pl, (ho.consistent_iff pl).mpr hpl⟩

theorem clocked (ho : Observed m m') (h : Clocked m) : Clocked m' := by
  intro b blk d hb hd; rw [ho.clock]; exact h b blk d (ho.blocks ▸ hb) hd

end Observed

/-- An observation adds no ambiguity: the comparisons it records (`ObsCon`)
name none, but for an ambiguity found unequal to null (`nullAmbR`,
`nullAmbL`), which `Mem.AmbAt` skips (`PlaceCon.AmbNull`). -/
theorem Observed.ambAt_aux {m m' : Mem} (ho : Observed m m') : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
  obtain ⟨cs, rfl, hcs⟩ := ho
  intro b₁ b₂ j ha
  rcases ha with hb | ⟨c, hc, hp⟩ | hex
  · exact .inl hb
  · rcases List.mem_append.mp hc with hc | hc
    · cases hcs c hc <;> rcases hp with ⟨hn, hp | hp⟩ <;>
        first
          | exact (hn ⟨rfl, .inl ⟨⟨_, _, _, rfl⟩, rfl⟩⟩).elim
          | exact (hn ⟨rfl, .inr ⟨rfl, _, _, _, rfl⟩⟩).elim
          | cases hp
    · exact .inr (.inl ⟨c, hc, hp⟩)
  · exact .inr (.inr hex)

/-- **An observed memory keeps the invariants of a whole program.** -/
theorem MemOK.observed {m m' : Mem} (h : MemOK m) (ho : Observed m m') : MemOK m' where
  minv := ho.minv h.minv
  clocked := ho.clocked h.clocked
  cons := ho.next ▸ ho.consBelow h.fresh (Nat.le_refl _) h.cons
  exposed b blk hb := h.exposed b blk (ho.blocks ▸ hb)
  words b blk i p hb hs hi hp b₀ hpb := by
    obtain ⟨blk₀, hb₀, hs₀⟩ := h.words b blk i p (ho.blocks ▸ hb) hs hi hp b₀ hpb
    exact ⟨blk₀, by rw [ho.blocks]; exact hb₀, hs₀⟩
  frags b blk i p k hb hobj hs hi hc b₀ hpb := by
    obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := h.frags b blk i p k (ho.blocks ▸ hb) hobj hs hi hc b₀ hpb
    exact ⟨blk₀, by rw [ho.blocks]; exact hb₀, hs₀, ha₀⟩
  ambFresh := by have ha := ho.ambAt_aux; obtain ⟨cs, rfl, -⟩ := ho; exact h.ambFresh.sub rfl rfl ha
  ambAdj := by have ha := ho.ambAt_aux; obtain ⟨cs, rfl, -⟩ := ho; exact h.ambAdj.sub (KeepsAddr.refl m) ha
  noEmptyExposed := by obtain ⟨cs, rfl, -⟩ := ho; exact h.noEmptyExposed

/-- **An observation after a `Keeps` transition moves back to its
origin**: a transition from `m₀` that keeps it (`Keeps`), then an
observation, ends where `m₀` observed, then a transition that keeps
that, does. -/
theorem Keeps.observed {m₀ m₁ m₂ : Mem} (hk : Keeps m₀ m₁) (ho : Observed m₁ m₂) :
    ∃ m₀', Observed m₀ m₀' ∧ Keeps m₀' m₂ := by
  obtain ⟨cs, rfl, hcs⟩ := ho
  have hcon : m₁.constraints = m₀.constraints := by
    have := congrArg Mem.constraints hk.rest; simpa using this
  refine ⟨{ m₀ with constraints := cs ++ m₀.constraints }, ⟨cs, rfl, fun c hc => ?_⟩, ?_⟩
  · refine (hcs c hc).mono fun b blk hb hal => ⟨blk, ?_, hal, rfl, rfl, rfl⟩
    by_cases hlt : b < m₀.next
    · rw [← hk.old b hlt]; exact hb
    · rw [(hk.dead b blk (Nat.le_of_not_lt hlt) hb).1] at hal; cases hal
  · refine ⟨hk.next_le, hk.old, hk.dead, hk.priv, fun b hb => hk.fresh b hb, hk.clock_le, ?_, hk.ext⟩
    have hr := hk.rest
    rw [← hcon]
    conv => rhs; rw [← hr]

/-! ### Reads, writes and frees after observations -/

namespace Observed
variable {m m' : Mem} (h : Observed m m')
include h

theorem ptrCellAt_eq (b : BlockId) (off al : Nat) : ptrCellAt m' b off al = ptrCellAt m b off al := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem cellVal_eq (b : BlockId) (n : Nat) (s : Bool) (al : Nat) : cellVal m' b n s al = cellVal m b n s al := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem slotAt {b : BlockId} {off n al : Nat} (hs : SlotAt m b off n al) : SlotAt m' b off n al := by
  obtain ⟨cs, rfl, -⟩ := h; exact hs

end Observed

/-- A byte write after observations is the observations after the
write. -/
theorem Observed.setMem {m m' : Mem} (h : Observed m m') (b : BlockId) (off : Nat) (bs : List AByte) :
    Observed (VerifiedCC.Logic.setMem m b off bs) (VerifiedCC.Logic.setMem m' b off bs) := by
  obtain ⟨cs, rfl, hc⟩ := h
  refine ⟨cs, ?_, fun c hcs => ?_⟩
  · unfold VerifiedCC.Logic.setMem
    cases m.blocks b <;> simp [Mem.update]
  · refine (hc c hcs).mono fun b' blk hb' hal => ?_
    by_cases e : b' = b
    · subst e
      exact ⟨_, setMem_blocks_self hb', by simpa [Mem.setBytes] using hal, by simp [Mem.setBytes],
        by simp [Mem.setBytes], by simp [Mem.setBytes]⟩
    · exact ⟨blk, by rw [setMem_blocks_ne e, hb'], hal, rfl, rfl, rfl⟩

/-- Frees commute with setting the constraints. -/
theorem freeAll_setCons (cs : List PlaceCon) :
    ∀ (m : Mem) (bs : List BlockId), ({ m with constraints := cs } : Mem).freeAll bs =
      { m.freeAll bs with constraints := cs }
  | m, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · next blk hb =>
      have := freeAll_setCons cs (m.free b blk) bs
      rw [← this]; rfl
    · next hb =>
      exact freeAll_setCons cs m bs

/-- **The end of a scope of distinct live blocks** keeps a memory sound. -/
theorem MemOK.freeAll_alive : ∀ {m : Mem} {bs : List BlockId}, MemOK m → bs.Nodup → (∀ b ∈ bs, m.isAlive b) →
    MemOK (m.freeAll bs)
  | _, [], h, _, _ => h
  | m, b :: bs, h, hn, ha => by
    obtain ⟨blk, hb, hal⟩ := ha b (by simp)
    simp only [Mem.freeAll, hb]
    refine MemOK.freeAll_alive (h.free hb hal) (List.nodup_cons.mp hn).2 fun b' hb' => ?_
    have hne : b' ≠ b := fun e => (List.nodup_cons.mp hn).1 (e ▸ hb')
    obtain ⟨blk', hb'', hal'⟩ := ha b' (by simp [hb'])
    exact ⟨blk', by simp [Mem.free, Mem.update, hne, hb''], hal'⟩

/-- A byte write keeps a block alive. -/
theorem isAlive_setMem {M : Mem} {b c : BlockId} {off : Nat} {bs : List AByte} (h : M.isAlive c) :
    (VerifiedCC.Logic.setMem M b off bs).isAlive c := by
  obtain ⟨blk, hb, hal⟩ := h
  by_cases e : c = b
  · subst e; exact ⟨_, setMem_blocks_self hb, by simpa [Mem.setBytes] using hal⟩
  · exact ⟨blk, by rw [setMem_blocks_ne e, hb], hal⟩

end VerifiedCC.Logic
