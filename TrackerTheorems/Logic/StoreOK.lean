/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK

/-!
# Stores that keep the memory sound, shared blocks included

`MemOK.setMem` keeps `MemOK` for a write into a block not shared with
the environment. A write into a shared block (the environment's heap, a
caller's object whose address was passed out) keeps it when every
pointer fragment written names shared blocks that have an address
(`ShareableBytes`): `WordsShared` and `FragsShared` are about exactly
such fragments, and a pointer read whole from the block is made of
fragments of one pointer, each written or old. `StoreOK M b bs`: the
block is not shared, or the bytes are shareable.

* `ShareableBytes`, `StoreOK`, `StoreOK.ints`.
* `MemOK.setMem_store` (the ambiguities written joining the memory,
  `AmbJoin`), `MemOK.bumpAmb`, `MemOK.noWholePtrTo`.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-- **Bytes a shared block may receive**: every pointer fragment among
them names blocks that are shared and have an address. -/
def ShareableBytes (M : Mem) (bs : List AByte) : Prop :=
  ∀ x ∈ bs, ∀ p k, x = .frag p k → ∀ b₀, PtrBlock p b₀ →
    ∃ blk₀, M.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true

/-- **A write of `bs` into block `b` that keeps the memory sound**: the
block is not shared, or the bytes are shareable. -/
def StoreOK (M : Mem) (b : BlockId) (bs : List AByte) : Prop :=
  (∀ blk, M.blocks b = some blk → blk.shared = false) ∨ ShareableBytes M bs

/-- Bytes with no pointer fragment are shareable. -/
theorem ShareableBytes.of_noFrag {M : Mem} {bs : List AByte} (h : ∀ x ∈ bs, ∀ p k, x ≠ .frag p k) :
    ShareableBytes M bs := fun x hx p k e => absurd e (h x hx p k)

/-- **An integer's bytes may go anywhere.** -/
theorem StoreOK.ints {M : Mem} {b : BlockId} {xs : List (BitVec 8)} : StoreOK M b (xs.map AByte.int) :=
  .inr (ShareableBytes.of_noFrag fun x hx p k => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact fun e => by cases e)

theorem wholePtr_bytes {bs : List AByte} {p : Ptr} (h : Mem.wholePtr bs = some p) :
    bs = (List.range 8).map (fun i => (.frag p i : AByte)) := by
  unfold Mem.wholePtr at h
  split at h
  · split at h
    · rename_i e; cases h; exact e
    · cases h
  · cases h

theorem getBytes_frag {blk : Block} {i : Nat} {p : Ptr} (h : Mem.wholePtr (Mem.getBytes blk i 8) = some p)
    {j : Nat} (hj : j < 8) : blk.contents (i + j) = .frag p j := by
  have e := wholePtr_bytes h
  have := congrArg (fun l => l[j]?) e
  simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range hj] at this
  simpa using this

namespace MemOK

variable {m : Mem}

/-- **A write of bytes that keeps the memory sound** (`StoreOK`). -/
theorem setMem_store (h : MemOK m) {b : BlockId} {bs : List AByte} (hst : StoreOK m b bs) (off : Nat)
    (hbs : AmbJoin m (BytesAmb bs) := by amb_none) : MemOK (VerifiedCC.Logic.setMem m b off bs) := by
  rcases hst with hns | hsb
  · exact h.setMem hns off bs hbs
  cases hblk : m.blocks b with
  | none =>
    have e : VerifiedCC.Logic.setMem m b off bs = m := by unfold VerifiedCC.Logic.setMem; rw [hblk]
    rw [e]; exact h
  | some blk =>
  have e : VerifiedCC.Logic.setMem m b off bs = m.update b (Mem.setBytes blk off bs) := by
    unfold VerifiedCC.Logic.setMem; rw [hblk]
  have hbl : ∀ b', (m.update b (Mem.setBytes blk off bs)).blocks b' =
      if b' = b then some (Mem.setBytes blk off bs) else m.blocks b' := fun b' => by
    by_cases e : b' = b <;> simp [Mem.update, e]
  -- every block of `m` is in the new memory with the same flags and address
  have back : ∀ b₀ blk₀, m.blocks b₀ = some blk₀ → ∃ blk₁,
      (m.update b (Mem.setBytes blk off bs)).blocks b₀ = some blk₁ ∧ blk₁.shared = blk₀.shared ∧
        blk₁.addr = blk₀.addr := fun b₀ blk₀ hb₀ => by
    rw [hbl]
    by_cases e : b₀ = b
    · subst e; rw [hblk] at hb₀; cases hb₀; exact ⟨Mem.setBytes blk off bs, by simp, rfl, rfl⟩
    · exact ⟨blk₀, by simp [e, hb₀], rfl, rfl⟩
  have newB : ∀ j, off ≤ j → j < off + bs.length → ∀ p k, (Mem.setBytes blk off bs).contents j = .frag p k →
      ∀ b₀, PtrBlock p b₀ → ∃ blk₁, (m.update b (Mem.setBytes blk off bs)).blocks b₀ = some blk₁ ∧
        blk₁.shared = true ∧ blk₁.addr.isSome = true := fun j h1 h2 p k hc b₀ hpb => by
    simp only [Mem.setBytes, h1, h2, and_self, ↓reduceIte] at hc
    have hlt : j - off < bs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hc
    obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hsb _ (List.getElem_mem hlt) p k hc b₀ hpb
    obtain ⟨blk₁, hb₁, hs₁, ha₁⟩ := back b₀ blk₀ hb₀
    exact ⟨blk₁, hb₁, hs₁ ▸ hs₀, ha₁ ▸ ha₀⟩
  rw [e]
  refine ⟨(VerifiedCC.Proof.CStep.pres_update (blk' := Mem.setBytes blk off bs) hblk
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl h.minv).1, ?_, fun c hc => h.cons c (by simpa [Mem.update] using hc),
    fun b' blk' hb' he => ?_, fun b' blk' i p hb' hs hi hp b₀ hpb => ?_,
    fun b' blk' i p k hb' hobj hs hi hc b₀ hpb => ?_,
    h.ambFresh.join hbs rfl rfl fun _ _ _ => AmbAt.update_setBytes hblk off bs,
    h.ambAdj.join hbs (KeepsAddr.update hblk rfl rfl) fun _ _ _ => AmbAt.update_setBytes hblk off bs,
    h.noEmptyExposed.setBytes hblk off bs⟩
  · have := clocked_setMem h.clocked b off bs
    simpa [VerifiedCC.Logic.setMem, hblk] using this
  · rw [hbl] at hb'
    split at hb'
    · cases hb'; exact h.exposed b blk hblk he
    · exact h.exposed b' blk' hb' he
  · rw [hbl] at hb'
    split at hb'
    · rename_i eb; subst eb; cases hb'
      by_cases hnew : ∃ j, j < 8 ∧ off ≤ i + j ∧ i + j < off + bs.length
      · obtain ⟨j, hj, h1, h2⟩ := hnew
        obtain ⟨blk₁, hb₁, hs₁, -⟩ := newB (i + j) h1 h2 p j (getBytes_frag hp hj) b₀ hpb
        exact ⟨blk₁, hb₁, hs₁⟩
      · have hg : Mem.getBytes (Mem.setBytes blk off bs) i 8 = Mem.getBytes blk i 8 := by
          simp only [Mem.getBytes, Mem.setBytes]
          apply List.map_congr_left
          intro j hj
          have hj' : j < 8 := List.mem_range.mp hj
          have : ¬ (off ≤ i + j ∧ i + j < off + bs.length) := fun hc => hnew ⟨j, hj', hc⟩
          simp [this]
        obtain ⟨blk₀, hb₀, hs₀⟩ := h.words b' blk i p hblk hs hi (hg ▸ hp) b₀ hpb
        obtain ⟨blk₁, hb₁, hs₁, -⟩ := back b₀ blk₀ hb₀
        exact ⟨blk₁, hb₁, hs₁ ▸ hs₀⟩
    · obtain ⟨blk₀, hb₀, hs₀⟩ := h.words b' blk' i p hb' hs hi hp b₀ hpb
      obtain ⟨blk₁, hb₁, hs₁, -⟩ := back b₀ blk₀ hb₀
      exact ⟨blk₁, hb₁, hs₁ ▸ hs₀⟩
  · rw [hbl] at hb'
    split at hb'
    · rename_i eb; subst eb; cases hb'
      by_cases hn : off ≤ i ∧ i < off + bs.length
      · exact newB i hn.1 hn.2 p k hc b₀ hpb
      · have hc' : blk.contents i = .frag p k := by simpa [Mem.setBytes, hn] using hc
        obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := h.frags b' blk i p k hblk hobj hs hi hc' b₀ hpb
        obtain ⟨blk₁, hb₁, hs₁, ha₁⟩ := back b₀ blk₀ hb₀
        exact ⟨blk₁, hb₁, hs₁ ▸ hs₀, ha₁ ▸ ha₀⟩
    · obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := h.frags b' blk' i p k hb' hobj hs hi hc b₀ hpb
      obtain ⟨blk₁, hb₁, hs₁, ha₁⟩ := back b₀ blk₀ hb₀
      exact ⟨blk₁, hb₁, hs₁ ▸ hs₀, ha₁ ▸ ha₀⟩

/-- **A load that drew an ambiguity id**: a larger `ambNext` keeps
`AmbFresh` (`rep` and `choice` are of identifiers not yet issued, fewer
now; `below` is a bound, looser now). -/
theorem bumpAmb (h : MemOK m) : MemOK m.bumpAmb :=
  ⟨(VerifiedCC.Proof.CStep.bumpAmb_pres m h.minv).1, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨fun k hk j hj => h.ambFresh.rep k (by simp [Mem.bumpAmb] at hk; omega) j hj,
      fun b₁ b₂ j ha => by have := h.ambFresh.below b₁ b₂ j ha; simp [Mem.bumpAmb]; omega,
      h.ambFresh.pairs, fun k hk => h.ambFresh.choice k (by simp [Mem.bumpAmb] at hk; omega)⟩,
    h.ambAdj, h.noEmptyExposed⟩

/-- **No pointer stored whole in a shared block names an unshared
block**: a block the unit keeps to itself is out of reach of the
environment's heap (`WordsShared`). -/
theorem noWholePtrTo (h : MemOK m) {s b : BlockId} {blk : Block} {i : Nat} {p : Ptr}
    (hs : ∀ blk, m.blocks s = some blk → blk.shared = false) (hb : m.blocks b = some blk)
    (hsh : blk.shared = true) (hi : i + 8 ≤ blk.size) (hp : Mem.wholePtr (Mem.getBytes blk i 8) = some p) :
    ¬ PtrBlock p s := fun hpb => by
  obtain ⟨blk₀, hb₀, hs₀⟩ := h.words b blk i p hb hsh hi hp s hpb
  rw [hs blk₀ hb₀] at hs₀; cases hs₀

end MemOK

end VerifiedCC.Logic
