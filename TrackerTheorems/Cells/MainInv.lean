/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.MainFacts
import TrackerTheorems.Cells.MainSpec
import TrackerTheorems.Logic.PutcharCall

/-!
# The memory of `main`'s loops

`CInv` says what `main`'s loops keep of the memory: it is sound, with any
definition of `putchar` already fixed one the calls agree with, the blocks of
`print_long`, `putchar`, `sum_chain` and `pool` are live, and `i` holds
`x`. Calls keep `CInv` (`CInv.keepsE`, `CInv.keeps`, `CInv.recordExt`),
and so do the stores to `i` (`CInv.storeI`) and to the pool
(`CInv.setPool`); the pool's contents are said apart (`Links`,
`Chain`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s loops**, with `i` (in the block `b`)
holding `x`: sound, with any definition of `putchar` already fixed one
the calls agree with; the blocks of `print_long`, `putchar`, `sum_chain` and
`pool` live; these four blocks below `N ≤ b` (`glob`: the bound for the
unit's other symbols is `MainLink.globals`'); `i`'s block live and
private. -/
structure CInv (L : Linked) (E : EnvSpec) (u bpool bs bp bc N : Nat) (b : BlockId) (x : Int) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PlBlocks u bp bc M
  sb : SumBlock u bs M
  pool : PoolBlock bpool M
  glob : ∀ d ∈ [bpool, bs, bp, bc], d < N
  hN : N ≤ b
  next : b < M.next
  ci : cellVal M b 4 true 4 = some x
  iblk : ∃ blk, M.blocks b = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bpool bs bp bc N : Nat} {b : BlockId} {x : Int} {M M' : Mem}

theorem CInv.pool_lt (h : CInv L E u bpool bs bp bc N b x M) : bpool < M.next := by
  have := h.glob bpool (by simp); have := h.hN; have := h.next; bomega

/-- The blocks `main`'s variables name are below `M.next`. -/
theorem CInv.refBlock_lt (h : CInv L E u bpool bs bp bc N b x M) (hg : ∀ s b', L.resolve u s = some b' → b' < N)
    {r : VarRef} {b' : BlockId} (hr : refBlock (mX L u b) r = some b') : b' < M.next := by
  have hn := h.next; have hN := h.hN
  rcases refBlock_mA hr with e | ⟨s', hs'⟩
  · bomega
  · have := hg s' b' hs'; bomega

theorem CInv.keepsE (h : CInv L E u bpool bs bp bc N b x M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : CInv L E u bpool bs bp bc N b x M' where
  target := h.target
  ok := hok
  ext := hext
  pb := h.pb.keeps hk h.ok.fresh
  sb := by obtain ⟨blk, hb, ha, hkd⟩ := h.sb; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hkd⟩
  pool := by obtain ⟨blk, hb, hp⟩ := h.pool; exact ⟨blk, hk.blocks_of h.ok.fresh hb, hp⟩
  glob := h.glob
  hN := h.hN
  next := Nat.lt_of_lt_of_le h.next hk.next_le
  ci := by rw [hk.cellVal (b := b) h.next]; exact h.ci
  iblk := by obtain ⟨blk, hb, ha, hs⟩ := h.iblk; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩

theorem CInv.keeps (h : CInv L E u bpool bs bp bc N b x M) (hk : Keeps M M') (hok : MemOK M') :
    CInv L E u bpool bs bp bc N b x M' :=
  h.keepsE (KeepsE.of_keeps hk) hok (h.ext.of_ext hk.ext)

/-- The pool's block is as it was in a memory that keeps `M`. -/
theorem CInv.pool_keepsE (h : CInv L E u bpool bs bp bc N b x M) (hk : KeepsE M M') :
    M'.blocks bpool = M.blocks bpool := by
  obtain ⟨blk, hb, -⟩ := h.pool
  rw [hk.blocks_of h.ok.fresh hb, hb]

theorem CInv.recordExt (h : CInv L E u bpool bs bp bc N b x M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    CInv L E u bpool bs bp bc N b x (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) where
  target := h.target
  ok := h.ok.recordExt _ _ _
  ext := ExtInv.recordExt rfl hx
  pb := h.pb
  sb := h.sb
  pool := h.pool
  glob := h.glob
  hN := h.hN
  next := h.next
  ci := h.ci
  iblk := h.iblk

/-- A write to a block `c` other than the callees' keeps their blocks. -/
theorem CInv.blocks_set (h : CInv L E u bpool bs bp bc N b x M) {c : BlockId} (hc : ∀ d ∈ [bs, bp, bc], d ≠ c)
    (off : Nat) (bs' : List AByte) :
    PlBlocks u bp bc (setMem M c off bs') ∧ SumBlock u bs (setMem M c off bs') := by
  obtain ⟨⟨blk, hb, ha, hk⟩, ⟨blk', hb', ha', hk'⟩⟩ := h.pb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.sb
  exact ⟨⟨⟨blk, by rw [setMem_blocks_ne (hc bp (by simp)), hb], ha, hk⟩,
    ⟨blk', by rw [setMem_blocks_ne (hc bc (by simp)), hb'], ha', hk'⟩⟩,
    ⟨blk₃, by rw [setMem_blocks_ne (hc bs (by simp)), hb₃], ha₃, hk₃⟩⟩

/-- The callees' blocks are not the pool's: theirs are functions'. -/
theorem CInv.ne_pool (h : CInv L E u bpool bs bp bc N b x M) : ∀ d ∈ [bs, bp, bc], d ≠ bpool := by
  obtain ⟨⟨blk, hb, -, hk⟩, ⟨blk', hb', -, hk'⟩⟩ := h.pb
  obtain ⟨blk₃, hb₃, -, hk₃⟩ := h.sb
  obtain ⟨blkP, hbP, hP⟩ := h.pool
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> rintro rfl
  · rw [hb₃] at hbP; cases hbP; rw [hP.kind] at hk₃; cases hk₃
  · rw [hb] at hbP; cases hbP; rw [hP.kind] at hk; cases hk
  · rw [hb'] at hbP; cases hbP; rw [hP.kind] at hk'; cases hk'

/-- The callees' blocks are not `i`'s: theirs are globals'. -/
theorem CInv.ne_i (h : CInv L E u bpool bs bp bc N b x M) : ∀ d ∈ [bs, bp, bc], d ≠ b := by
  intro d hd
  have := h.glob d (List.mem_cons_of_mem _ hd)
  have := h.hN; bomega

/-- A store to `i`. -/
theorem CInv.storeI (h : CInv L E u bpool bs bp bc N b x M) {x' : Int} (hx : Fits true 4 x') :
    CInv L E u bpool bs bp bc N b x' (storeMem M b 4 x') where
  target := h.target
  ok := h.ok.storeMem (fun blk hb => by obtain ⟨blk', hb', -, hs⟩ := h.iblk; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext storeMem_extCalls'
  pb := by rw [storeMem_eq_setMem]; exact (h.blocks_set h.ne_i _ _).1
  sb := by rw [storeMem_eq_setMem]; exact (h.blocks_set h.ne_i _ _).2
  pool := h.pool.storeMem _ _ _
  glob := h.glob
  hN := h.hN
  next := by rw [storeMem_next]; exact h.next
  ci := by rw [cellVal_storeMem' (cellAt_of_cellVal h.ci), (mLV_int h.target).wrap hx]
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 x'
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩

/-- A write to the pool's block. -/
theorem CInv.setPool (h : CInv L E u bpool bs bp bc N b x M) (off : Nat) (bs' : List AByte)
    (hbs : AmbJoin M (BytesAmb bs') := by amb_none) :
    CInv L E u bpool bs bp bc N b x (setMem M bpool off bs') where
  target := h.target
  ok := h.ok.setMem (fun blk hb => by obtain ⟨blk', hb', hp⟩ := h.pool; rw [hb] at hb'; cases hb'; exact hp.shared) _ _ hbs
  ext := h.ext.of_ext setMem_extCalls
  pb := (h.blocks_set h.ne_pool _ _).1
  sb := (h.blocks_set h.ne_pool _ _).2
  pool := h.pool.setMem _ _ _
  glob := h.glob
  hN := h.hN
  next := by rw [setMem_next]; exact h.next
  ci := by
    have : b ≠ bpool := by have := h.glob bpool (by simp); have := h.hN; bomega
    rw [cellVal_setMem_ne this]; exact h.ci
  iblk := by
    have : b ≠ bpool := by have := h.glob bpool (by simp); have := h.hN; bomega
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    exact ⟨blk, by rw [setMem_blocks_ne this, hb], ha, hs⟩
end

end TrackerTheorems.Cells
