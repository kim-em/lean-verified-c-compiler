/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Frame

/-!
# A call's frame, while its body calls the environment

`Pushed m M k` says the memory `M` is the caller's `m` with `k` blocks
pushed (the parameters, then a block's locals); stores to the pushed
blocks keep it (`Pushed.store`), and so does a declaration with no
initialiser that resets one (`Pushed.resetOf`). A body that calls the
environment also records its calls of the environment's functions
(`Mem.recordExt`): `PushedE m M k` is `Pushed` with the record of the
calls set aside, as `KeepsE` is `Keeps` (`PushedE.recordExt`). At the return the
frame's blocks die and the caller's memory is kept (`KeepsE.frame`), and
so it is if the body made calls since its last store to the frame,
those calls together keeping its memory (`KeepsE M M₂`,
`KeepsE.frame_keeps`: a recursive body's frame, say).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- Frees keep the definitions bound. -/
theorem extCalls_freeAll : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).extCalls = m.extCalls
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [extCalls_freeAll]; rfl
    · exact extCalls_freeAll m bs

/-- An update of a pushed block that keeps its sharing, exposure and
lifetime. -/
theorem Pushed.update {m M : Mem} {k : Nat} (h : Pushed m M k) {b : BlockId} (hb : m.next ≤ b) {blk blk' : Block}
    (hblk : M.blocks b = some blk) (hs : blk'.shared = blk.shared) (he : blk'.exposed = blk.exposed)
    (hd : blk'.died = blk.died) : Pushed m (M.update b blk') k where
  next := h.next
  clock := h.clock
  old b' hb' := by simp only [Mem.update, show b' ≠ b by bomega, ↓reduceIte]; exact h.old b' hb'
  new b' h1 h2 := by
    simp only [Mem.update]
    split
    · next e =>
      subst e
      obtain ⟨blk₀, hb₀, hs₀, he₀, hd₀⟩ := h.new _ h1 h2
      rw [hblk] at hb₀; cases hb₀
      exact ⟨blk', rfl, hs.trans hs₀, he.trans he₀, hd.trans hd₀⟩
    · exact h.new b' h1 h2
  rest := by
    have e := h.rest
    cases m; cases M
    simp only [Mem.update, Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := h.ext

/-- A declaration with no initialiser of a pushed block (`ResetOf`). -/
theorem Pushed.resetOf {m M M' : Mem} {k : Nat} (h : Pushed m M k) {b : BlockId} (hb : m.next ≤ b) {n : Nat}
    (hr : ResetOf M b n M') : Pushed m M' k := by
  rcases hr with rfl | ⟨blk, hblk, -, -, rfl⟩
  · exact h
  · exact h.update hb hblk rfl rfl rfl

/-- **The memory `M` is `m` with `k` blocks pushed**, the definitions
the calls of the environment bind aside (module documentation). -/
def PushedE (m M : Mem) (k : Nat) : Prop := Pushed m { M with extCalls := m.extCalls } k

namespace PushedE

variable {m M : Mem} {k : Nat}

theorem of_pushed (h : Pushed m M k) : PushedE m M k := by
  unfold PushedE; rw [← h.ext]; exact h

theorem recordExt (h : PushedE m M k) (sym : String) (hh : Nat) (c : VerifiedCC.C.ExtCall) :
    PushedE m (M.recordExt sym hh c) k := h

theorem store (h : PushedE m M k) {b : BlockId} (hb : m.next ≤ b) (n : Nat) (v : Int) :
    PushedE m (storeMem M b n v) k := by
  unfold PushedE at h ⊢
  have e : storeMem { M with extCalls := m.extCalls } b n v = { storeMem M b n v with extCalls := m.extCalls } := by
    unfold storeMem
    cases M.blocks b <;> simp [Mem.update]
  have := Pushed.store h hb n v
  rwa [e] at this

theorem resetOf (h : PushedE m M k) {b : BlockId} (hb : m.next ≤ b) {n : Nat} {M' : Mem} (hr : ResetOf M b n M') :
    PushedE m M' k := by
  rcases hr with rfl | ⟨blk, hblk, -, -, rfl⟩
  · exact h
  · exact Pushed.update h hb (blk := blk) hblk rfl rfl rfl

/-- The caller's blocks, as they were. -/
theorem old (h : PushedE m M k) {b : BlockId} (hb : b < m.next) : M.blocks b = m.blocks b := Pushed.old h b hb

theorem next_eq (h : PushedE m M k) : M.next = m.next + k := by unfold PushedE at h; exact h.next

end PushedE

/-- **A call's frame dies at its return**, its body having called the
environment: the caller's memory `m`, the parameters' `k` blocks pushed
(`E`), then a block's `j` locals (`M`, up to the definitions bound); the
locals die, then the parameters, and the caller's memory is kept but for
the definitions bound (`KeepsE`). -/
theorem KeepsE.frame {m E M : Mem} {k j : Nat} (hf : Mem.Fresh m) (hfE : Mem.Fresh E) (hp : Pushed m E k)
    (hl : PushedE E M j) (hfM : Mem.Fresh M) :
    KeepsE m ((M.freeAll (List.range' E.next j)).freeAll (List.range' m.next k)) := by
  have hl' : Pushed E { M with extCalls := m.extCalls } j := by
    have := hl; unfold PushedE at this; rwa [hp.ext] at this
  have hk := Keeps.frame hf hfE hp hl' (Keeps.refl (m := { M with extCalls := m.extCalls }) hfM)
  unfold KeepsE
  rwa [freeAll_setExt m.extCalls M, freeAll_setExt m.extCalls (M.freeAll _)] at hk

/-- **A call's frame dies at its return**, its body having made calls
since its last store to the frame: the caller's memory `m` with the
parameters' `k` blocks pushed (`M`, up to the definitions bound), then
calls that kept `M` (`KeepsE M M₂`: a recursive call of the function
itself, say); the parameters die, and the caller's memory is kept but
for the definitions bound. -/
theorem KeepsE.frame_keeps {m M M₂ : Mem} {k : Nat} (hf : Mem.Fresh m) (hp : PushedE m M k) (hk : KeepsE M M₂) :
    KeepsE m (M₂.freeAll (List.range' m.next k)) := by
  have h := Keeps.frame (k := 0) hf hf (Pushed.refl m) hp (Keeps.setExt hk m.extCalls)
  unfold KeepsE
  rw [← freeAll_setExt]
  exact h

end VerifiedCC.Logic
