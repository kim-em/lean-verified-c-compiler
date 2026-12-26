/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.MainFacts

/-!
# The memory of `main`'s body, and the fill loop

`MInv` says what `main` keeps of the memory once `make_table()` has
returned: it is sound; the blocks of `putchar`, `print_hex` and `crc32`
are live; `hex` holds the digits, `table` its 256 entries (`TblTo`),
`check` the bytes of `"123456789"`; `buf` is a writable array; `i`'s
block, past the globals', is live and private. Calls keep `MInv`
(`MInv.keepsE`, `MInv.keeps`), and so do the stores to `i` and to `buf`
(`MInv.store`, `MInv.setBuf`).

The fill loop (`fill_loop`, by induction on the passes left) keeps
`MInv` with `i` holding `j` and the first `j` bytes of `buf` reading as
`bufByte` (`FillTo`); at its end (the test `i < sizeof buf` false,
C17 6.8.5.3) `buf` holds `bufBytes` (`Bytes1`).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-- **The globals' blocks as `main` uses them**: `putchar`'s,
`print_hex`'s and `crc32`'s live; `hex` holding the digits; `table` a
writable array holding its 256 entries; `check` holding the bytes of
`"123456789"`, its ten bytes passing the decay's check. -/
structure GB (u : Nat) (I : Ids) (M : Mem) : Prop where
  pc : PcBlock I.pc M
  ph : PhBlock u I.ph M
  cr : CrBlock u I.cr M
  hex : hxTable I.hex M
  tbl : ArrBlk I.tbl 1024 M
  tto : TblTo I.tbl M 256
  ck : Bytes1 I.chk checkBytes M
  ckd : ∃ blk, M.blocks I.chk = some blk ∧ DecayOK blk 10 1

theorem GB.of_blocks {u : Nat} {I : Ids} {M M' : Mem} (h : GB u I M)
    (he : ∀ c ∈ [I.pc, I.ph, I.cr, I.hex, I.tbl, I.chk], M'.blocks c = M.blocks c) : GB u I M' where
  pc := by obtain ⟨blk, hb, hr⟩ := h.pc; exact ⟨blk, (he _ (by simp)).trans hb, hr⟩
  ph := by obtain ⟨blk, hb, hr⟩ := h.ph; exact ⟨blk, (he _ (by simp)).trans hb, hr⟩
  cr := by obtain ⟨blk, hb, hr⟩ := h.cr; exact ⟨blk, (he _ (by simp)).trans hb, hr⟩
  hex := h.hex.of_blocks (he _ (by simp))
  tbl := h.tbl.of_blocks (he _ (by simp))
  tto := h.tto.of_blocks (he _ (by simp))
  ck := h.ck.of_blocks (he _ (by simp))
  ckd := by obtain ⟨blk, hb, hr⟩ := h.ckd; exact ⟨blk, (he _ (by simp)).trans hb, hr⟩

/-- **The memory of `main`'s body** after `make_table()`, with `i` in
the block `b` (module documentation). -/
structure MInv (L : Linked) (E : EnvSpec) (u : Nat) (I : Ids) (b : BlockId) (M : Mem) : Prop where
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  gb : GB u I M
  buf : ArrBlk I.buf 65536 M
  hN : I.n ≤ b
  next : b < M.next
  ci : CellAt M b 8 8
  iblk : ∃ blk, M.blocks b = some blk ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} {b : BlockId} {M M' : Mem}

/-- The globals the proofs use are below `I.n`. -/
theorem CLink.ids_lt (hL : CLink L E u I) :
    ∀ c ∈ [I.pc, I.ph, I.cr, I.hex, I.tbl, I.chk, I.buf], c < I.n := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hL.globals _ _ hL.rPc
  · exact hL.globals _ _ hL.rPh
  · exact hL.globals _ _ hL.rCr
  · exact hL.globals _ _ hL.rHex
  · exact hL.globals _ _ hL.rTbl
  · exact hL.globals _ _ hL.rChk
  · exact hL.globals _ _ hL.rBuf

/-- **`MInv` from the blocks**: a sound memory with the same blocks below
`b + 1`, with the calls' definitions agreeing. -/
theorem MInv.of_old (hL : CLink L E u I) (h : MInv L E u I b M) (hok : MemOK M') (hext : ExtInv L E u pcFty M')
    (hnext : b < M'.next) (he : ∀ c, c < b + 1 → M'.blocks c = M.blocks c) : MInv L E u I b M' where
  ok := hok
  ext := hext
  gb := h.gb.of_blocks fun c hc => he c (by
    have := hL.ids_lt c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; rcases hc with h | h | h | h | h | h <;> simp [h]); have := h.hN; bomega)
  buf := h.buf.of_blocks (he _ (by have := hL.ids_lt I.buf (by simp); have := h.hN; bomega))
  hN := h.hN
  next := hnext
  ci := by obtain ⟨blk, hb, hr⟩ := h.ci; exact ⟨blk, (he b (by bomega)).trans hb, hr⟩
  iblk := by obtain ⟨blk, hb, hr⟩ := h.iblk; exact ⟨blk, (he b (by bomega)).trans hb, hr⟩

theorem MInv.keepsE (hL : CLink L E u I) (h : MInv L E u I b M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u I b M' :=
  h.of_old hL hok hext (Nat.lt_of_lt_of_le h.next hk.next_le) fun c hc =>
    (show Keeps _ _ from hk).old c (by have := h.next; bomega)

theorem MInv.keeps (hL : CLink L E u I) (h : MInv L E u I b M) (hk : Keeps M M') (hok : MemOK M') :
    MInv L E u I b M' :=
  h.keepsE hL (KeepsE.of_keeps hk) hok (h.ext.of_ext hk.ext)

theorem CLink.ids_ne (hL : CLink L E u I) (h : I.n ≤ b) :
    ∀ c ∈ [I.pc, I.ph, I.cr, I.hex, I.tbl, I.chk], c ≠ b := fun c hc => by
  have := hL.ids_lt c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; rcases hc with h | h | h | h | h | h <;> simp [h]); bomega

/-- **A store to `i`.** -/
theorem MInv.store (hL : CLink L E u I) (h : MInv L E u I b M) (v : Int) : MInv L E u I b (storeMem M b 8 v) := by
  obtain ⟨blk, hb, hs⟩ := h.iblk
  obtain ⟨blk', hb', -, hs'⟩ := storeMem_flags hb 8 v
  have hbuf : I.buf ≠ b := by have := hL.ids_lt I.buf (by simp); have := h.hN; bomega
  exact {
    ok := h.ok.storeMem (fun blk' hb' => by rw [hb] at hb'; cases hb'; exact hs) 8 v
    ext := h.ext.of_ext storeMem_extCalls'
    gb := h.gb.of_blocks fun c hc => storeMem_blocks_ne (hL.ids_ne h.hN c hc)
    buf := h.buf.of_blocks (storeMem_blocks_ne hbuf)
    hN := h.hN
    next := by rw [storeMem_next]; exact h.next
    ci := cellAt_storeMem h.ci
    iblk := ⟨blk', hb', hs'.trans hs⟩ }

/-- **A write to `buf`.** -/
theorem MInv.setBuf (hL : CLink L E u I) (h : MInv L E u I b M) (off : Nat) (bs : List AByte)
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    MInv L E u I b (setMem M I.buf off bs) := by
  have hbuf : b ≠ I.buf := by have := hL.ids_lt I.buf (by simp); have := h.hN; bomega
  exact {
    ok := h.ok.setMem h.buf.shared off bs hbs
    ext := h.ext.of_ext setMem_extCalls
    gb := h.gb.of_blocks fun c hc => setMem_blocks_ne (hL.bufNe c hc)
    buf := h.buf.setMem _ _ _
    hN := h.hN
    next := by rw [setMem_next]; exact h.next
    ci := cellAt_setMem h.ci
    iblk := by rw [setMem_blocks_ne hbuf]; exact h.iblk }
end

/-! ### The fill loop -/

/-- The first `j` bytes of `buf` (block `bb`) read as `bufByte`. -/
def FillTo (bb : BlockId) (j : Nat) (M : Mem) : Prop :=
  ∀ k, k < j → cellValAt M bb k 1 false 1 = some (bufByte k : Int)

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} {log : List Event} {Q : State → Prop}

theorem bufBytes_getElem {k : Nat} (hk : k < bufBytes.length) : bufBytes[k] = bufByte k := by
  simp [bufBytes]

/-- **The fill loop fills `buf`** (module documentation). -/
theorem fill_loop (hL : CLink L E u I) {b : BlockId} {stk : List Frame} {K : Cont} {lc li lf : List SrcPos}
    {vm f₁ f₂ : Bool}
    (hk : ∀ M, MInv L E u I b M → Bytes1 I.buf bufBytes M → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ (n j : Nat), j + n = 65536 → ∀ M, MInv L E u I b M → cellVal M b 8 false 8 = some (j : Int) →
      FillTo I.buf j M → Exec L E log Q (.stmt (fillFor lc li lf vm f₁ f₂) K (mA u b) stk M) := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro j hj M hi hc hf
    obtain rfl : j = 65536 := by omega
    refine exec_for (pv_fillCond hT hc lc vm) (fun h1 => by simp at h1) (fun _ => hk M hi ?_)
    obtain ⟨blk, hb, ha, hkd, hs, -⟩ := hi.buf
    refine ⟨⟨blk, hb, ha, by simp [Block.isObject, hkd], by rw [bufBytes_length, hs]; exact Nat.le_refl _⟩, fun k hk => ?_⟩
    rw [bufBytes_getElem hk]
    exact ⟨bufByte_lt k, hf k (by rw [bufBytes_length] at hk; exact hk)⟩
  | succ n ih =>
    intro j hj M hi hc hf
    have hj' : j < 65536 := by omega
    refine exec_for (pv_fillCond hT hc lc vm) (fun _ => ?_) (fun h0 => by simp [hj'] at h0)
    -- `buf[i] = (unsigned char)(i * 7 + (i >> 8));`
    refine exec_assignLStmt (asgL_buf hT hL.unit hL.rBuf hi.buf hc hj' lf f₁ f₂) ?_
    generalize hM₄ : setMem M I.buf j ((bytesOfInt 1 (bufByte j : Int)).map VerifiedCC.C.AByte.int) = M₄
    have hi₄ : MInv L E u I b M₄ := hM₄ ▸ hi.setBuf hL _ _
    have hbuf : b ≠ I.buf := by have := hL.ids_lt I.buf (by simp); have := hi.hN; bomega
    have hc₄ : cellVal M₄ b 8 false 8 = some (j : Int) := by rw [← hM₄, cellVal_setMem_ne hbuf]; exact hc
    have hf₄ : FillTo I.buf (j + 1) M₄ := by
      intro k hk
      rw [← hM₄]
      by_cases e : k < j
      · rw [cellValAt_setMem_disjoint (.inl (by omega))]
        exact hf k e
      · obtain rfl : k = j := by omega
        have hr : ReadAt M I.buf k 1 1 :=
          (hi.buf.slot (by decide) (by omega) (Nat.one_dvd _) (Nat.one_dvd _) (by decide)).readAt
        rw [cellValAt_setMem_self hr]
        congr 1
        exact wrapInt_unsigned (by omega) (by have := bufByte_lt k; simp; omega)
    -- `i++`
    have hinc : Inc ⟨L, mA u b⟩ M₄ (lvV "i" tUL li[0]!) true (.unsigned 64) tUL b 8 false 8 (j : Int)
        ((j : Int) + 1) .ulong :=
      ⟨⟨.local "i", tUL, li[0]!, rfl, refBlock_mI, rfl, mA_declVol, access_tUL hT, rfl⟩, hc₄,
        .ulong, false, 64, rfl, rfl, by
          simp only [↓reduceIte]
          rw [convInt_ulong hT (by omega) (by omega), intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega)]⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_ulong hT (by omega) (by omega)]
    refine ih (j + 1) (by omega) _ (hi₄.store hL _) ?_ ?_
    · rw [cellVal_storeMem' hi₄.ci, wrapInt_unsigned (by omega) (by simp; omega)]; push_cast; rfl
    · intro k hk
      rw [cellValAt_eqB (storeMem_blocks_ne (Ne.symm hbuf))]
      exact hf₄ k hk
end

end TrackerTheorems.Crc32
