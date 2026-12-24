/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.MainFacts

/-!
# The memory of `main`'s loops

`RInv` says what `main`'s loops keep of the memory: it is sound, the
blocks of `blend`, `print_rgb`, `putchar` and `hex` are live, and `a`
and `sum` hold `x` and `s`. Calls keep `RInv` (`RInv.keepsE`,
`RInv.keeps`, `RInv.recordExt`), and so do the stores to `a` and `sum`
(`RInv.storeA`, `RInv.storeS`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s loops**, with `a` (in the block `b`) holding
`x` and `sum` (in `b + 1`) holding `s`: sound, with no definition of
`putchar` fixed but one the calls may fix; the blocks of `print_rgb`,
`putchar`, `hex` and `blend` live; the globals below `N ≤ b`; the
locals' blocks live and private. -/
structure RInv (L : Linked) (E : EnvSpec) (u bb bp bc bh N : Nat) (b : BlockId) (x s : Nat) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PrBlocks u bp bc bh M
  bl : BlendBlock u bb M
  hN : N ≤ b
  next : b + 1 < M.next
  ca : cellVal M b 4 false 4 = some (x : Int)
  cs : cellVal M (b + 1) 4 false 4 = some (s : Int)
  ablk : ∃ blk, M.blocks b = some blk ∧ blk.alive = true ∧ blk.shared = false
  sblk : ∃ blk, M.blocks (b + 1) = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bb bp bc bh N : Nat} {b : BlockId} {x s : Nat} {M M' : Mem}

/-- The blocks `main`'s variables name are below `M.next`. -/
theorem RInv.refBlock_lt (h : RInv L E u bb bp bc bh N b x s M) (hg : ∀ s b', L.resolve u s = some b' → b' < N)
    {r : VarRef} {b' : BlockId} (hr : refBlock (mX L u b) r = some b') : b' < M.next := by
  have hn := h.next; have hN := h.hN
  rcases refBlock_mA hr with e | e | ⟨s', hs'⟩
  · bomega
  · bomega
  · have := hg s' b' hs'; bomega

theorem RInv.keepsE (h : RInv L E u bb bp bc bh N b x s M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : RInv L E u bb bp bc bh N b x s M' where
  target := h.target
  ok := hok
  ext := hext
  pb := h.pb.keeps hk h.ok.fresh
  bl := by obtain ⟨blk, hb, ha, hkd⟩ := h.bl; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hkd⟩
  hN := h.hN
  next := Nat.lt_of_lt_of_le h.next hk.next_le
  ca := by rw [hk.cellVal (b := b) (by have := h.next; bomega)]; exact h.ca
  cs := by rw [hk.cellVal (b := b + 1) h.next]; exact h.cs
  ablk := by obtain ⟨blk, hb, ha, hs⟩ := h.ablk; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩
  sblk := by obtain ⟨blk, hb, ha, hs⟩ := h.sblk; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩

theorem RInv.keeps (h : RInv L E u bb bp bc bh N b x s M) (hk : Keeps M M') (hok : MemOK M') :
    RInv L E u bb bp bc bh N b x s M' :=
  h.keepsE (KeepsE.of_keeps hk) hok (h.ext.of_ext hk.ext)

theorem RInv.recordExt (h : RInv L E u bb bp bc bh N b x s M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    RInv L E u bb bp bc bh N b x s (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) where
  target := h.target
  ok := h.ok.recordExt _ _ _
  ext := ExtInv.recordExt rfl hx
  pb := h.pb
  bl := h.bl
  hN := h.hN
  next := h.next
  ca := h.ca
  cs := h.cs
  ablk := h.ablk
  sblk := h.sblk

/-- The blocks of the callees are not the locals'. -/
theorem RInv.blocks_store (h : RInv L E u bb bp bc bh N b x s M) (hlt : ∀ b', b' ∈ [bb, bp, bc, bh] → b' < N)
    {c : Nat} (hc : b ≤ c) (n : Nat) (v : Int) :
    PrBlocks u bp bc bh (storeMem M c n v) ∧ BlendBlock u bb (storeMem M c n v) := by
  have hne : ∀ b', b' ∈ [bb, bp, bc, bh] → b' ≠ c := fun b' hb' => by have := hlt b' hb'; have := h.hN; bomega
  obtain ⟨⟨blk, hb, ha, hk⟩, ⟨blk', hb', ha', hk'⟩, blk'', hb'', hrest⟩ := h.pb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.bl
  refine ⟨⟨⟨blk, ?_, ha, hk⟩, ⟨blk', ?_, ha', hk'⟩, blk'', ?_, hrest⟩, blk₃, ?_, ha₃, hk₃⟩
  · rw [storeMem_blocks_ne (hne bp (by simp)), hb]
  · rw [storeMem_blocks_ne (hne bc (by simp)), hb']
  · rw [storeMem_blocks_ne (hne bh (by simp)), hb'']
  · rw [storeMem_blocks_ne (hne bb (by simp)), hb₃]

/-- A store to `a`. -/
theorem RInv.storeA (h : RInv L E u bb bp bc bh N b x s M) (hlt : ∀ b', b' ∈ [bb, bp, bc, bh] → b' < N) {x' : Nat}
    (hx : x' < 2 ^ 32) : RInv L E u bb bp bc bh N b x' s (storeMem M b 4 x') where
  target := h.target
  ok := h.ok.storeMem (fun blk hb => by obtain ⟨blk', hb', -, hs⟩ := h.ablk; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext storeMem_extCalls'
  pb := (h.blocks_store hlt (Nat.le_refl _) 4 x').1
  bl := (h.blocks_store hlt (Nat.le_refl _) 4 x').2
  hN := h.hN
  next := by rw [storeMem_next]; exact h.next
  ca := by rw [cellVal_storeMem' (cellAt_of_cellVal h.ca), (mLV_int h.target (.inl rfl)).wrap (fits_unsigned hx)]
  cs := by rw [cellVal_storeMem_ne (show b + 1 ≠ b by bomega)]; exact h.cs
  ablk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.ablk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 (x' : Int)
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
  sblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.sblk
    exact ⟨blk, by rw [storeMem_blocks_ne (show b + 1 ≠ b by bomega), hb], ha, hs⟩

/-- A store to `sum`. -/
theorem RInv.storeS (h : RInv L E u bb bp bc bh N b x s M) (hlt : ∀ b', b' ∈ [bb, bp, bc, bh] → b' < N) {s' : Nat}
    (hs : s' < 2 ^ 32) : RInv L E u bb bp bc bh N b x s' (storeMem M (b + 1) 4 s') where
  target := h.target
  ok := h.ok.storeMem (fun blk hb => by obtain ⟨blk', hb', -, hs⟩ := h.sblk; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext storeMem_extCalls'
  pb := (h.blocks_store hlt (Nat.le_succ _) 4 s').1
  bl := (h.blocks_store hlt (Nat.le_succ _) 4 s').2
  hN := h.hN
  next := by rw [storeMem_next]; exact h.next
  ca := by rw [cellVal_storeMem_ne (show b ≠ b + 1 by bomega)]; exact h.ca
  cs := by rw [cellVal_storeMem' (cellAt_of_cellVal h.cs), (mLV_int h.target (.inl rfl)).wrap (fits_unsigned hs)]
  ablk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.ablk
    exact ⟨blk, by rw [storeMem_blocks_ne (show b ≠ b + 1 by bomega), hb], ha, hs⟩
  sblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.sblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 (s' : Int)
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
end

end TrackerTheorems.Rgb
