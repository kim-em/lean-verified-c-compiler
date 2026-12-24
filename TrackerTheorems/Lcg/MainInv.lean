/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.MainFacts
import TrackerTheorems.Lcg.Print
import TrackerTheorems.Lcg.RandCall

/-!
# The memory of `main`'s body

`MInv` says what `main` keeps of the memory from its first `i = 0` on:
it is sound, the blocks of `print_uint`, `putchar` and `rand_seeded`
are live, `next` holds the generator's state `x` (`NextCell`), and
`sum` and `i` hold `s` and `i`. Calls of `print_uint` and `putchar`
keep `MInv` (`MInv.keepsE`, `MInv.recordExt`), a call of `rand_seeded`
keeps it with the new state (`MInv.rand`), and so do the stores to
`sum` and `i` (`MInv.storeS`, `MInv.storeI`).
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s body**, with `next` (in the block `bn`)
holding `x`, `sum` (in the block `b`) holding `s` and `i` (in `b + 1`)
holding `i`: sound, with no definition of `putchar` fixed but one the
calls may fix; the blocks of `print_uint`, `putchar` and `rand_seeded`
live; the globals' blocks below `b` and `next`'s not a function's; the
locals' blocks live and private. -/
structure MInv (L : Linked) (E : EnvSpec) (u bp bc br bn : Nat) (b : BlockId) (x s i : Nat) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PBlocks u bp bc M
  rb : RandBlock u br M
  nc : NextCell bn M x
  lt : bp < b ∧ bc < b ∧ br < b ∧ bn < b
  dis : bn ≠ bp ∧ bn ≠ bc ∧ bn ≠ br
  next : b + 1 < M.next
  cs : cellVal M b 8 false 8 = some (s : Int)
  ci : cellVal M (b + 1) 4 true 4 = some (i : Int)
  sblk : ∃ blk, M.blocks b = some blk ∧ blk.alive = true ∧ blk.shared = false
  iblk : ∃ blk, M.blocks (b + 1) = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bp bc br bn : Nat} {b : BlockId} {x s i : Nat} {M M' : Mem}

theorem MInv.keepsE (h : MInv L E u bp bc br bn b x s i M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u bp bc br bn b x s i M' where
  target := h.target
  ok := hok
  ext := hext
  pb := h.pb.keeps hk h.ok.fresh
  rb := by obtain ⟨blk, hb, ha, hkd⟩ := h.rb; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hkd⟩
  nc := h.nc.of_blocks (hk.old bn (by have := h.lt.2.2.2; have := h.next; bomega))
  lt := h.lt
  dis := h.dis
  next := Nat.lt_of_lt_of_le h.next hk.next_le
  cs := by rw [hk.cellVal (b := b) (by have := h.next; bomega)]; exact h.cs
  ci := by rw [hk.cellVal (b := b + 1) h.next]; exact h.ci
  sblk := by obtain ⟨blk, hb, ha, hs⟩ := h.sblk; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩
  iblk := by obtain ⟨blk, hb, ha, hs⟩ := h.iblk; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩

theorem MInv.keeps (h : MInv L E u bp bc br bn b x s i M) (hk : Keeps M M') (hok : MemOK M') :
    MInv L E u bp bc br bn b x s i M' :=
  h.keepsE (KeepsE.of_keeps hk) hok (h.ext.of_ext hk.ext)

theorem MInv.recordExt (h : MInv L E u bp bc br bn b x s i M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bp bc br bn b x s i (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) where
  target := h.target
  ok := h.ok.recordExt _ _ _
  ext := ExtInv.recordExt rfl hx
  pb := h.pb
  rb := h.rb
  nc := h.nc
  lt := h.lt
  dis := h.dis
  next := h.next
  cs := h.cs
  ci := h.ci
  sblk := h.sblk
  iblk := h.iblk

/-- A store to a block other than the functions' keeps their blocks. -/
theorem MInv.blocks_store (h : MInv L E u bp bc br bn b x s i M) {c : Nat} (hp : c ≠ bp) (hc : c ≠ bc)
    (hr : c ≠ br) (n : Nat) (v : Int) : PBlocks u bp bc (storeMem M c n v) ∧ RandBlock u br (storeMem M c n v) := by
  obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := h.pb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.rb
  exact ⟨⟨⟨blk, by rw [storeMem_blocks_ne (Ne.symm hp), hb], ha, hk⟩, blk', by rw [storeMem_blocks_ne (Ne.symm hc), hb'],
    ha', hk'⟩, blk₃, by rw [storeMem_blocks_ne (Ne.symm hr), hb₃], ha₃, hk₃⟩

/-- A store to `sum`. -/
theorem MInv.storeS (h : MInv L E u bp bc br bn b x s i M) {s' : Nat} (hs : s' < 2 ^ 64) :
    MInv L E u bp bc br bn b x s' i (storeMem M b 8 s') where
  target := h.target
  ok := h.ok.storeMem (fun blk hb => by obtain ⟨blk', hb', -, hs⟩ := h.sblk; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext storeMem_extCalls'
  pb := (h.blocks_store (by have := h.lt.1; bomega) (by have := h.lt.2.1; bomega) (by have := h.lt.2.2.1; bomega) 8 s').1
  rb := (h.blocks_store (by have := h.lt.1; bomega) (by have := h.lt.2.1; bomega) (by have := h.lt.2.2.1; bomega) 8 s').2
  nc := h.nc.of_blocks (storeMem_blocks_ne (by have := h.lt.2.2.2; bomega))
  lt := h.lt
  dis := h.dis
  next := by rw [storeMem_next]; exact h.next
  cs := by rw [cellVal_storeMem' (cellAt_of_cellVal h.cs), (mLV_sum_int h.target).wrap (fits_unsigned hs)]
  ci := by rw [cellVal_storeMem_ne (show b + 1 ≠ b by bomega)]; exact h.ci
  sblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.sblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 8 (s' : Int)
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    exact ⟨blk, by rw [storeMem_blocks_ne (show b + 1 ≠ b by bomega), hb], ha, hs⟩

/-- A store to `i`. -/
theorem MInv.storeI (h : MInv L E u bp bc br bn b x s i M) {i' : Nat} (hi : i' < 2 ^ 31) :
    MInv L E u bp bc br bn b x s i' (storeMem M (b + 1) 4 i') where
  target := h.target
  ok := h.ok.storeMem (fun blk hb => by obtain ⟨blk', hb', -, hs⟩ := h.iblk; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext storeMem_extCalls'
  pb := (h.blocks_store (by have := h.lt.1; bomega) (by have := h.lt.2.1; bomega) (by have := h.lt.2.2.1; bomega) 4 i').1
  rb := (h.blocks_store (by have := h.lt.1; bomega) (by have := h.lt.2.1; bomega) (by have := h.lt.2.2.1; bomega) 4 i').2
  nc := h.nc.of_blocks (storeMem_blocks_ne (by have := h.lt.2.2.2; bomega))
  lt := h.lt
  dis := h.dis
  next := by rw [storeMem_next]; exact h.next
  cs := by rw [cellVal_storeMem_ne (show b ≠ b + 1 by bomega)]; exact h.cs
  ci := by
    rw [cellVal_storeMem' (cellAt_of_cellVal h.ci), (mLV_i_int h.target).wrap (by simp [Fits]; bomega)]
  sblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.sblk
    exact ⟨blk, by rw [storeMem_blocks_ne (show b ≠ b + 1 by bomega), hb], ha, hs⟩
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 (i' : Int)
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩

/-- A store to `next`. -/
theorem MInv.storeN (h : MInv L E u bp bc br bn b x s i M) {x' : Nat} (hx : x' < 2 ^ 64) :
    MInv L E u bp bc br bn b x' s i (storeMem M bn 8 x') where
  target := h.target
  ok := h.ok.storeMem (fun blk hb => by
    obtain ⟨-, blk', hb', hs⟩ := h.nc; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext storeMem_extCalls'
  pb := (h.blocks_store h.dis.1 h.dis.2.1 h.dis.2.2 8 x').1
  rb := (h.blocks_store h.dis.1 h.dis.2.1 h.dis.2.2 8 x').2
  nc := by
    obtain ⟨hc, blk, hb, hs⟩ := h.nc
    obtain ⟨blk', hb', -, hs'⟩ := storeMem_flags hb 8 (x' : Int)
    refine ⟨?_, blk', hb', hs'.trans hs⟩
    rw [cellVal_storeMem' (cellAt_of_cellVal hc)]
    simp [wrapInt]
    bomega
  lt := h.lt
  dis := h.dis
  next := by rw [storeMem_next]; exact h.next
  cs := by rw [cellVal_storeMem_ne (show b ≠ bn by have := h.lt.2.2.2; bomega)]; exact h.cs
  ci := by rw [cellVal_storeMem_ne (show b + 1 ≠ bn by have := h.lt.2.2.2; bomega)]; exact h.ci
  sblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.sblk
    exact ⟨blk, by rw [storeMem_blocks_ne (show b ≠ bn by have := h.lt.2.2.2; bomega), hb], ha, hs⟩
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    exact ⟨blk, by rw [storeMem_blocks_ne (show b + 1 ≠ bn by have := h.lt.2.2.2; bomega), hb], ha, hs⟩

/-- **A call of `rand_seeded`** keeps `MInv`, with the new state. -/
theorem MInv.rand (h : MInv L E u bp bc br bn b x s i M) {x' : Nat} (hx : x' < 2 ^ 64) (hR : RandRet bn x' M M')
    (hok : MemOK M') : MInv L E u bp bc br bn b x' s i M' :=
  (h.storeN hx).keeps hR hok

/-- What a call of `rand_seeded` needs of the memory. -/
theorem MInv.randInv (h : MInv L E u bp bc br bn b x s i M) : RandInv u br bn x M := ⟨h.rb, h.nc⟩

/-- A call of `rand_seeded` keeps `sum`'s block. -/
theorem MInv.rand_blocks (h : MInv L E u bp bc br bn b x s i M) {x' : Nat} (hR : RandRet bn x' M M') :
    M'.blocks b = M.blocks b := by
  have hlt := h.lt.2.2.2
  rw [hR.old b (by rw [storeMem_next]; have := h.next; bomega), storeMem_blocks_ne (by bomega)]
end

end TrackerTheorems.Lcg
