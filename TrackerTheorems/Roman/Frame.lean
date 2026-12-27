/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.RomanFacts

/-!
# `roman`'s frame

`RFr m bd k mc E F M P`: the memory `P` of `roman`'s body, from the
caller's `m` (block `bd` its `buf`): the caller's memory with the writes
into `buf` made so far (`mc`, `WrIn`), then `n` and `out` pushed (`E`),
then `len`, `place` and `unit` (`F`), then kept (`Keeps F M`: the blocks
of the `d` of earlier passes, dead), then, within a pass, `d` pushed
(`k = 1`; `k = 0` between passes, with `P = M`). A store into one of the
frame's cells, or a write into `buf`, made on each of the memories it
concerns, keeps the frame (`RFr.storeL`, `RFr.storeN`, `RFr.storeD`,
`RFr.write`, as `Keeps.storeMem`, `Pushed.storeMem` and `Pushed.store`
say); at the end of a pass `d` dies (`RFr.endPass`); at the return the
frame's blocks die, keeping the caller's memory with the writes made
(`RFr.ret`, `Keeps.frame`, C17 6.2.4p2).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **`roman`'s frame** (module documentation). -/
structure RFr (m : Mem) (bd : BlockId) (k : Nat) (mc E F M P : Mem) : Prop where
  wr : WrIn bd m mc
  pe : Pushed mc E 2
  pf : Pushed E F 3
  kf : Keeps F M
  pp : Pushed M P k
  fc : VerifiedCC.Logic.Mem.Fresh mc
  fE : VerifiedCC.Logic.Mem.Fresh E
  okM : MemOK M
  ok : MemOK P
  okm : MemOK m
  lt : bd < m.next
  priv : ∀ blk, m.blocks bd = some blk → blk.shared = false

namespace RFr

variable {m : Mem} {bd : BlockId} {k : Nat} {mc E F M P : Mem}

theorem mcn (h : RFr m bd k mc E F M P) : mc.next = m.next := h.wr.next
theorem En (h : RFr m bd k mc E F M P) : E.next = m.next + 2 := by rw [h.pe.next, h.mcn]
theorem Fn (h : RFr m bd k mc E F M P) : F.next = m.next + 5 := by rw [h.pf.next, h.En]
theorem Mn (h : RFr m bd k mc E F M P) : m.next + 5 ≤ M.next := by have := h.kf.next_le; rw [h.Fn] at this; exact this
theorem Pn (h : RFr m bd k mc E F M P) : P.next = M.next + k := h.pp.next

/-- `P`'s blocks below `F.next` are `F`'s. -/
theorem PF (h : RFr m bd k mc E F M P) {c : BlockId} (hc : c < m.next + 5) : P.blocks c = F.blocks c := by
  rw [h.pp.old c (by have := h.Mn; bomega), h.kf.old c (by rw [h.Fn]; exact hc)]

theorem PE (h : RFr m bd k mc E F M P) {c : BlockId} (hc : c < m.next + 2) : P.blocks c = E.blocks c := by
  rw [h.PF (by bomega), h.pf.old c (by rw [h.En]; exact hc)]

theorem Pmc (h : RFr m bd k mc E F M P) {c : BlockId} (hc : c < m.next) : P.blocks c = mc.blocks c := by
  rw [h.PE (by bomega), h.pe.old c (by rw [h.mcn]; exact hc)]

/-- The caller's blocks other than `buf` are as they were. -/
theorem old (h : RFr m bd k mc E F M P) {c : BlockId} (hc : c < m.next) (hne : c ≠ bd) : P.blocks c = m.blocks c := by
  rw [h.Pmc hc, h.wr.blocks_ne hne]

/-- `buf`'s block is private. -/
theorem privBd (h : RFr m bd k mc E F M P) : ∀ blk, P.blocks bd = some blk → blk.shared = false := by
  rw [h.Pmc h.lt]; exact h.wr.shared h.priv

/-- The frame's own blocks are private, in `F`. -/
theorem privFF (h : RFr m bd k mc E F M P) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 5) :
    ∀ blk, F.blocks c = some blk → blk.shared = false := by
  intro blk hb
  by_cases hc : c < m.next + 2
  · rw [h.pf.old c (by rw [h.En]; exact hc)] at hb
    obtain ⟨blk', hb', hs, -⟩ := h.pe.new c (by rw [h.mcn]; exact h1) (by rw [h.mcn]; exact hc)
    rw [hb] at hb'; cases hb'; exact hs
  · obtain ⟨blk', hb', hs, -⟩ := h.pf.new c (by rw [h.En]; bomega) (by rw [h.En]; bomega)
    rw [hb] at hb'; cases hb'; exact hs

theorem MF (h : RFr m bd k mc E F M P) {c : BlockId} (hc : c < m.next + 5) : M.blocks c = F.blocks c :=
  h.kf.old c (by rw [h.Fn]; exact hc)

/-- The frame's own blocks are private, in `P`. -/
theorem privF (h : RFr m bd k mc E F M P) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 5) :
    ∀ blk, P.blocks c = some blk → blk.shared = false := by
  rw [h.PF h2]; exact h.privFF h1 h2

theorem privFM (h : RFr m bd k mc E F M P) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 5) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  rw [h.MF h2]; exact h.privFF h1 h2

theorem privBdM (h : RFr m bd k mc E F M P) : ∀ blk, M.blocks bd = some blk → blk.shared = false := by
  have hlt := h.lt
  rw [h.MF (by bomega), h.pf.old bd (by rw [h.En]; bomega), h.pe.old bd (by rw [h.mcn]; exact hlt)]
  exact h.wr.shared h.priv

theorem privD (h : RFr m bd 1 mc E F M P) : ∀ blk, P.blocks M.next = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pp.new M.next (Nat.le_refl _) (by bomega)
  rw [hb] at hb'; cases hb'; exact hs

/-- **A store into `len`, `place` or `unit`.** -/
theorem storeL (h : RFr m bd k mc E F M P) {c : BlockId} (h1 : m.next + 2 ≤ c) (h2 : c < m.next + 5) (n : Nat)
    (v : Int) : RFr m bd k mc E (storeMem F c n v) (storeMem M c n v) (storeMem P c n v) where
  wr := h.wr
  pe := h.pe
  pf := h.pf.store (by rw [h.En]; exact h1) n v
  kf := h.kf.storeMem (by rw [h.Fn]; exact h2) n v
  pp := h.pp.storeMem (by have := h.Mn; bomega) n v
  fc := h.fc
  fE := h.fE
  okM := h.okM.storeMem (h.privFM (by bomega) h2) n v
  ok := h.ok.storeMem (h.privF (by bomega) h2) n v
  okm := h.okm
  lt := h.lt
  priv := h.priv

/-- **A store into `n`.** -/
theorem storeN (h : RFr m bd k mc E F M P) (n : Nat) (v : Int) :
    RFr m bd k mc (storeMem E m.next n v) (storeMem F m.next n v) (storeMem M m.next n v) (storeMem P m.next n v) where
  wr := h.wr
  pe := h.pe.store (by rw [h.mcn]; exact Nat.le_refl _) n v
  pf := h.pf.storeMem (by rw [h.En]; bomega) n v
  kf := h.kf.storeMem (by rw [h.Fn]; bomega) n v
  pp := h.pp.storeMem (by have := h.Mn; bomega) n v
  fc := h.fc
  fE := fresh_storeMem h.fE _ _ _
  okM := h.okM.storeMem (h.privFM (Nat.le_refl _) (by bomega)) n v
  ok := h.ok.storeMem (h.privF (Nat.le_refl _) (by bomega)) n v
  okm := h.okm
  lt := h.lt
  priv := h.priv

/-- **A store into `d`**, within a pass. -/
theorem storeD (h : RFr m bd 1 mc E F M P) (n : Nat) (v : Int) : RFr m bd 1 mc E F M (storeMem P M.next n v) where
  wr := h.wr
  pe := h.pe
  pf := h.pf
  kf := h.kf
  pp := h.pp.store (Nat.le_refl _) n v
  fc := h.fc
  fE := h.fE
  okM := h.okM
  ok := h.ok.storeMem h.privD n v
  okm := h.okm
  lt := h.lt
  priv := h.priv

/-- **A write into `buf`**, made on every memory of the frame. -/
theorem write (h : RFr m bd k mc E F M P) (off : Nat) (bs : List AByte)
    (hbs : ∀ x ∈ bs, ∀ p k, x ≠ .frag p k := by rintro _ hx _ _ rfl; simp at hx) :
    RFr m bd k (setMem mc bd off bs) (setMem E bd off bs) (setMem F bd off bs) (setMem M bd off bs)
      (setMem P bd off bs) where
  wr := .set h.wr (AmbJoin.noFrag hbs)
  pe := h.pe.setMem (by rw [h.mcn]; exact h.lt) off bs
  pf := h.pf.setMem (by rw [h.En]; have := h.lt; bomega) off bs
  kf := h.kf.setMem (by rw [h.Fn]; have := h.lt; bomega) off bs
  pp := h.pp.setMem (by have := h.Mn; have := h.lt; bomega) off bs
  fc := fresh_setMem h.fc _ _ _
  fE := fresh_setMem h.fE _ _ _
  okM := h.okM.setMem h.privBdM off bs (AmbJoin.noFrag hbs)
  ok := h.ok.setMem h.privBd off bs (AmbJoin.noFrag hbs)
  okm := h.okm
  lt := h.lt
  priv := h.priv

/-- **The start of a pass**: `d` pushed. -/
theorem startPass (h : RFr m bd 0 mc E F M M) {M₁ : Mem} (hp : Pushed M M₁ 1) (hok : MemOK M₁) :
    RFr m bd 1 mc E F M M₁ where
  wr := h.wr
  pe := h.pe
  pf := h.pf
  kf := h.kf
  pp := hp
  fc := h.fc
  fE := h.fE
  okM := h.ok
  ok := hok
  okm := h.okm
  lt := h.lt
  priv := h.priv

/-- **The end of a pass**: `d` dies. -/
theorem endPass (h : RFr m bd 1 mc E F M P) :
    RFr m bd 0 mc E F (P.freeAll (List.range' M.next 1)) (P.freeAll (List.range' M.next 1)) := by
  have hK := Keeps.callN h.okM.fresh h.pp (Keeps.refl h.ok.fresh)
  obtain ⟨pl, hpl⟩ := h.ok.minv.consistent
  have hC := Keeps.callN_consistent h.pp (Keeps.refl h.ok.fresh) hpl
  have hok := h.okM.keeps hK ⟨_, hC⟩
  exact ⟨h.wr, h.pe, h.pf, h.kf.trans hK, Pushed.refl _, h.fc, h.fE, hok, hok, h.okm, h.lt, h.priv⟩

/-- **The return**: the frame's blocks die, the locals first, keeping
the caller's memory with the writes made. -/
theorem ret (h : RFr m bd 0 mc E F M M) :
    Keeps mc ((M.freeAll (List.range' (m.next + 2) 3)).freeAll (List.range' m.next 2)) ∧
      MemOK ((M.freeAll (List.range' (m.next + 2) 3)).freeAll (List.range' m.next 2)) := by
  have hK := Keeps.frame h.fc h.fE h.pe h.pf h.kf
  obtain ⟨pl, hpl⟩ := h.ok.minv.consistent
  have hC := Keeps.frame_consistent h.fE h.pe h.pf h.kf hpl
  rw [h.En, h.mcn] at hK hC
  have hokc : MemOK mc := h.wr.memOK h.okm h.priv
  exact ⟨hK, hokc.keeps hK ⟨_, hC⟩⟩

end RFr

end TrackerTheorems.Roman
