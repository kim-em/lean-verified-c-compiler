/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.MainFacts
import TrackerTheorems.Gcdkr.GcdCall
import TrackerTheorems.Gcdkr.Print

/-!
# The memory of `main`'s body

`MInv` says what `main` keeps of the memory from its declarations on: it
is sound, the blocks of `print_ulong`, `putchar`, `gcd` and `lcm` are
live, and `i`, `j`, `l` and `sum` hold `i`, `j`, `l` and `s`. Calls keep
`MInv` (`MInv.keepsE`, `MInv.keeps`, `MInv.recordExt`), and so do the
stores to the locals (`MInv.store`).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s body**, with `i`, `j`, `l` and `sum` (in
the blocks `b` to `b + 3`) holding `i`, `j`, `l` and `s`: sound, with no
definition of `putchar` fixed but one the calls may fix; the blocks of
`print_ulong`, `putchar`, `gcd` and `lcm` live; the globals' blocks below
`N ≤ b`; the locals' blocks live and private. -/
structure MInv (L : Linked) (E : EnvSpec) (u bp bc bg bl N : Nat) (b : BlockId) (i j l s : Nat) (M : Mem) :
    Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PBlocks u bp bc M
  gb : GBlocks u bg bl M
  hN : N ≤ b
  next : b + 3 < M.next
  cell : ∀ k, k < 4 → cellVal M (b + k) 8 false 8 = some (([i, j, l, s] : List Nat)[k]! : Int)
  blk : ∀ k, k < 4 → ∃ blk, M.blocks (b + k) = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bp bc bg bl N : Nat} {b : BlockId} {i j l s : Nat} {M M' : Mem}

theorem MInv.ci (h : MInv L E u bp bc bg bl N b i j l s M) : cellVal M b 8 false 8 = some (i : Int) :=
  h.cell 0 (by decide)
theorem MInv.cj (h : MInv L E u bp bc bg bl N b i j l s M) : cellVal M (b + 1) 8 false 8 = some (j : Int) :=
  h.cell 1 (by decide)
theorem MInv.cl (h : MInv L E u bp bc bg bl N b i j l s M) : cellVal M (b + 2) 8 false 8 = some (l : Int) :=
  h.cell 2 (by decide)
theorem MInv.cs (h : MInv L E u bp bc bg bl N b i j l s M) : cellVal M (b + 3) 8 false 8 = some (s : Int) :=
  h.cell 3 (by decide)

/-- The blocks `main`'s variables name are below `M.next`. -/
theorem MInv.refBlock_lt (h : MInv L E u bp bc bg bl N b i j l s M) (hg : ∀ s b', L.resolve u s = some b' → b' < N)
    {r : VarRef} {b' : BlockId} (hr : refBlock (mX L u b) r = some b') : b' < M.next := by
  have hn := h.next; have hN := h.hN
  rcases refBlock_mA hr with ⟨-, h'⟩ | ⟨s', hs'⟩
  · bomega
  · have := hg s' b' hs'; bomega

theorem MInv.keepsE (h : MInv L E u bp bc bg bl N b i j l s M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u bp bc bg bl N b i j l s M' where
  target := h.target
  ok := hok
  ext := hext
  pb := h.pb.keeps hk h.ok.fresh
  gb := by
    obtain ⟨⟨blk, hb, ha, hkd⟩, ⟨blk', hb', ha', hkd'⟩⟩ := h.gb
    exact ⟨⟨blk, hk.blocks_of h.ok.fresh hb, ha, hkd⟩, ⟨blk', hk.blocks_of h.ok.fresh hb', ha', hkd'⟩⟩
  hN := h.hN
  next := Nat.lt_of_lt_of_le h.next hk.next_le
  cell k hk4 := by rw [hk.cellVal (b := b + k) (by have := h.next; bomega)]; exact h.cell k hk4
  blk k hk4 := by obtain ⟨blk, hb, ha, hs⟩ := h.blk k hk4; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩

theorem MInv.keeps (h : MInv L E u bp bc bg bl N b i j l s M) (hk : Keeps M M') (hok : MemOK M') :
    MInv L E u bp bc bg bl N b i j l s M' :=
  h.keepsE (KeepsE.of_keeps hk) hok (h.ext.of_ext hk.ext)

theorem MInv.recordExt (h : MInv L E u bp bc bg bl N b i j l s M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bp bc bg bl N b i j l s (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) where
  target := h.target
  ok := h.ok.recordExt _ _ _
  ext := ExtInv.recordExt rfl hx
  pb := h.pb
  gb := h.gb
  hN := h.hN
  next := h.next
  cell := h.cell
  blk := h.blk

/-- **A store to a local**, `v` in range: the local `k` holds `v`. -/
theorem MInv.store (h : MInv L E u bp bc bg bl N b i j l s M) (hlt : ∀ b', b' ∈ [bp, bc, bg, bl] → b' < N)
    {k : Nat} (hk : k < 4) {v : Nat} (hv : v < 2 ^ 64) {i' j' l' s' : Nat}
    (he : [i', j', l', s'] = ([i, j, l, s] : List Nat).set k v) :
    MInv L E u bp bc bg bl N b i' j' l' s' (storeMem M (b + k) 8 v) := by
  have hN := h.hN
  have hne : ∀ b', b' ∈ [bp, bc, bg, bl] → b + k ≠ b' := fun b' hb' => by have := hlt b' hb'; bomega
  have hst : ∀ {c blk}, M.blocks c = some blk → c ∈ [bp, bc, bg, bl] → (storeMem M (b + k) 8 v).blocks c = some blk :=
    fun hb hc => by rw [storeMem_blocks_ne (Ne.symm (hne _ hc)), hb]
  refine {
    target := h.target
    ok := h.ok.storeMem (fun blk hb => by
      obtain ⟨blk', hb', -, hs⟩ := h.blk k hk; rw [hb] at hb'; cases hb'; exact hs) _ _
    ext := h.ext.of_ext storeMem_extCalls'
    pb := ?_
    gb := ?_
    hN := h.hN
    next := by rw [storeMem_next]; exact h.next
    cell := ?_
    blk := ?_ }
  · obtain ⟨⟨blk, hb, ha, hkd⟩, blk', hb', ha', hkd'⟩ := h.pb
    exact ⟨⟨blk, hst hb (by simp), ha, hkd⟩, blk', hst hb' (by simp), ha', hkd'⟩
  · obtain ⟨⟨blk, hb, ha, hkd⟩, blk', hb', ha', hkd'⟩ := h.gb
    exact ⟨⟨blk, hst hb (by simp), ha, hkd⟩, blk', hst hb' (by simp), ha', hkd'⟩
  · intro k' hk'
    by_cases e : k' = k
    · subst e
      obtain ⟨blk, hb, -⟩ := h.blk k' hk'
      rw [cellVal_storeMem' (cellAt_of_cellVal (h.cell k' hk')), wrap_ulong hv, he]
      simp [hk']
    · rw [cellVal_storeMem_ne (show b + k' ≠ b + k by bomega), h.cell k' hk', he]
      simp [List.getElem!_eq_getElem?_getD, Ne.symm e]
  · intro k' hk'
    obtain ⟨blk, hb, ha, hs⟩ := h.blk k' hk'
    by_cases e : k' = k
    · subst e
      obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 8 (v : Int)
      exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
    · exact ⟨blk, by rw [storeMem_blocks_ne (show b + k' ≠ b + k by bomega), hb], ha, hs⟩
end

end TrackerTheorems.Gcdkr
