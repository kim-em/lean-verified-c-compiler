/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Words.MainFacts

/-!
# The memory of `main`'s body

`WInv` says what `main`'s body keeps of the memory: it is sound, with any
definition of `putchar` already fixed one the calls agree with
(`ExtInv`); the blocks of `bytes_of`, `checksum` and `putchar` are live,
and `hex`'s holds the digits; `N ≤ b` (that the symbols' blocks are
below `N` is not part of `WInv`: the lemmas that need it take it as the
separate premise `hlt`); the locals' blocks `b`, `b + 1`, `b + 2`
(`data`, `s`, `i`) are private cells of at least 32, 4 and 4 bytes, aligned
to 16, 4 and 4 by their recorded alignments or fixed addresses (`CellAt`,
`BlkAligned`). Writes to
the locals keep it (`WInv.setMem`, `WInv.storeMem`, `WInv.resetOf`), and
so do calls (`WInv.keeps`, `WInv.recordExt`).

The fill loop (`fill_loop`), by induction on the passes left: after `j`
passes `i` holds `j` and `data[k]` holds `word k` for `k < j`; a pass
stores `word j` to `data[j]` (`asgL_int`), leaving the elements before
it (`cellValAt_setMem_disjoint`), then `i++`.
-/

namespace TrackerTheorems.Words

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `putchar`'s block, live. -/
abbrev PcBlock (bc : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"

/-- **The memory of `main`'s body**, its locals in the blocks `b`,
`b + 1`, `b + 2` (module documentation). -/
structure WInv (L : Linked) (E : EnvSpec) (u bb bk bc bh N : Nat) (b : BlockId) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u hxPcFty M
  bo : BoBlock u bb M
  ck : CkBlock u bk M
  pc : PcBlock bc M
  table : hxTable bh M
  hN : N ≤ b
  next : b + 2 < M.next
  cd : CellAt M b 32 16
  cs : CellAt M (b + 1) 4 4
  ci : CellAt M (b + 2) 4 4
  priv : ∀ c, b ≤ c → c < b + 3 → ∀ blk, M.blocks c = some blk → blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bb bk bc bh N : Nat} {b : BlockId} {M M' : Mem}

/-- **A memory whose blocks below `b + 3` are as they were** keeps
`WInv`, given its soundness, `ExtInv` and a `next` no lower than the old
one (`M.next ≤ M'.next`) (the globals' blocks are below `N ≤ b`). -/
theorem WInv.of_low (h : WInv L E u bb bk bc bh N b M) (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N)
    (hlow : ∀ c, c < b + 3 → M'.blocks c = M.blocks c) (hn : M.next ≤ M'.next) (hok : MemOK M')
    (hext : ExtInv L E u hxPcFty M') : WInv L E u bb bk bc bh N b M' := by
  have hN := h.hN
  have hg : ∀ b', b' ∈ [bb, bk, bc, bh] → M'.blocks b' = M.blocks b' := fun b' hb' =>
    hlow b' (by have := hlt b' hb'; bomega)
  obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := h.bo
  obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := h.ck
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.pc
  exact {
    target := h.target
    ok := hok
    ext := hext
    bo := ⟨blk₁, by rw [hg bb (by simp), hb₁], ha₁, hk₁⟩
    ck := ⟨blk₂, by rw [hg bk (by simp), hb₂], ha₂, hk₂⟩
    pc := ⟨blk₃, by rw [hg bc (by simp), hb₃], ha₃, hk₃⟩
    table := h.table.of_blocks (hg bh (by simp))
    hN := hN
    next := Nat.lt_of_lt_of_le h.next hn
    cd := cellAt_eqB (hlow b (by bomega)) h.cd
    cs := cellAt_eqB (hlow (b + 1) (by bomega)) h.cs
    ci := cellAt_eqB (hlow (b + 2) (by bomega)) h.ci
    priv := fun c h1 h2 blk hb => h.priv c h1 h2 blk (by rw [← hlow c h2]; exact hb) }

/-- A call that satisfies `Keeps` (such as the internal `checksum` call)
and returns in a sound memory (`MemOK M'`, a separate premise: `Keeps`
alone does not give it) keeps `WInv`; a `putchar` call changes the
record of the external calls instead, `WInv.recordExt`. -/
theorem WInv.keeps (h : WInv L E u bb bk bc bh N b M) (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N)
    (hk : Keeps M M') (hok : MemOK M') : WInv L E u bb bk bc bh N b M' :=
  h.of_low hlt (fun c hc => hk.old c (by have := h.next; bomega)) hk.next_le hok (h.ext.of_ext hk.ext)

/-- The binding of `putchar`'s definition by a call of it keeps `WInv`. -/
theorem WInv.recordExt (h : WInv L E u bb bk bc bh N b M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" hxPcFty [.int .int] [.int y] hh t knr) :
    WInv L E u bb bk bc bh N b (M.recordExt "putchar" hh ⟨u, hxPcFty, [.int .int], [.int y]⟩) :=
  { h with ok := h.ok.recordExt _ _ _, ext := ExtInv.recordExt rfl hx }

/-- **A memory that changes only the bytes of a local's block `c`** keeps
`WInv`, given its soundness and `ExtInv`. -/
theorem WInv.of_local (h : WInv L E u bb bk bc bh N b M) (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 3) (hne : ∀ c', c' ≠ c → M'.blocks c' = M.blocks c')
    (hflag : ∀ blk', M'.blocks c = some blk' → ∃ blk, M.blocks c = some blk ∧ blk'.shared = blk.shared)
    (hcell : ∀ n al, CellAt M c n al → CellAt M' c n al) (hn : M'.next = M.next) (hok : MemOK M')
    (hext : ExtInv L E u hxPcFty M') : WInv L E u bb bk bc bh N b M' := by
  have hN := h.hN
  have hg : ∀ b', b' ∈ [bb, bk, bc, bh] → M'.blocks b' = M.blocks b' := fun b' hb' =>
    hne b' (by have := hlt b' hb'; bomega)
  have hc' : ∀ c', ∀ {n al}, CellAt M c' n al → CellAt M' c' n al := fun c' n al hc => by
    by_cases e : c' = c
    · subst e; exact hcell n al hc
    · exact cellAt_eqB (hne c' e) hc
  obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := h.bo
  obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := h.ck
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.pc
  exact {
    target := h.target
    ok := hok
    ext := hext
    bo := ⟨blk₁, by rw [hg bb (by simp), hb₁], ha₁, hk₁⟩
    ck := ⟨blk₂, by rw [hg bk (by simp), hb₂], ha₂, hk₂⟩
    pc := ⟨blk₃, by rw [hg bc (by simp), hb₃], ha₃, hk₃⟩
    table := h.table.of_blocks (hg bh (by simp))
    hN := hN
    next := by rw [hn]; exact h.next
    cd := hc' b h.cd
    cs := hc' (b + 1) h.cs
    ci := hc' (b + 2) h.ci
    priv := fun c' h1' h2' blk hb => by
      by_cases e : c' = c
      · subst e
        obtain ⟨blk₀, hb₀, hs⟩ := hflag blk hb
        rw [hs]; exact h.priv _ h1' h2' blk₀ hb₀
      · exact h.priv c' h1' h2' blk (by rw [← hne c' e]; exact hb) }

/-- **A write to a local's block** keeps `WInv`. -/
theorem WInv.setMem (h : WInv L E u bb bk bc bh N b M) (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 3) (off : Nat) (bs : List AByte) (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    WInv L E u bb bk bc bh N b (VerifiedCC.Logic.setMem M c off bs) :=
  h.of_local hlt h1 h2 (fun c' e => setMem_blocks_ne e)
    (fun blk' hb' => by
      cases hb : M.blocks c with
      | none => rw [setMem_none hb] at hb'; cases hb'
      | some blk =>
        obtain ⟨blk'', hb'', -, hs⟩ := setMem_flags hb off bs
        rw [hb'] at hb''; cases hb''; exact ⟨blk, rfl, hs⟩)
    (fun _ _ hc => cellAt_setMem hc) setMem_next (h.ok.setMem (h.priv c h1 h2) _ _ hbs) (h.ext.of_ext setMem_extCalls)

/-- **A store to a local's block** keeps `WInv`. -/
theorem WInv.storeMem (h : WInv L E u bb bk bc bh N b M) (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 3) (n : Nat) (v : Int) :
    WInv L E u bb bk bc bh N b (VerifiedCC.Logic.storeMem M c n v) := by
  rw [storeMem_eq_setMem]; exact h.setMem hlt h1 h2 _ _

/-- **A declaration with no initialiser** (`ResetOf`) keeps `WInv`. -/
theorem WInv.resetOf (h : WInv L E u bb bk bc bh N b M) (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 3) {n : Nat} (hr : ResetOf M c n M') : WInv L E u bb bk bc bh N b M' :=
  h.of_local hlt h1 h2 (fun c' e => resetOf_blocks_ne hr e)
    (fun blk' hb' => by
      cases hb : M.blocks c with
      | none =>
        rcases hr with rfl | ⟨blk₀, hb₀, -, -, rfl⟩
        · rw [hb] at hb'; cases hb'
        · rw [hb] at hb₀; cases hb₀
      | some blk =>
        obtain ⟨blk'', hb'', -, hs⟩ := resetOf_flags hr hb
        rw [hb'] at hb''; cases hb''; exact ⟨blk, rfl, hs⟩)
    (fun _ _ hc => resetOf_cellAt hr hc) (resetOf_next hr) (h.ok.resetOf (h.priv c h1 h2) hr)
    (h.ext.of_ext (resetOf_extCalls hr))

end

/-! ### The fill loop -/

/-- `data`'s first `j` elements hold the words: `data[k] = word k`. -/
def DataTo (M : Mem) (b : BlockId) (j : Nat) : Prop :=
  ∀ k, k < j → cellValAt M b (4 * k) 4 false 4 = some (word k : Int)

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bb bk bc bh N : Nat} {b : BlockId}
  {K : Cont} {stk : List Frame}

/-- **The fill loop** (module documentation): from the test with `i`
holding `j`, after `j` passes, the loop ends with `data` holding the 8
words. -/
theorem fill_loop (hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N) {lc li lf : List SrcPos}
    (hk : ∀ M, WInv L E u bb bk bc bh N b M → DataTo M b 8 → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n (j : Nat), j + n = 8 → ∀ M, WInv L E u bb bk bc bh N b M → cellVal M (b + 2) 4 true 4 = some (j : Int) →
      DataTo M b j → Exec L E log Q (.stmt (fillLoop lc li lf) K (mA u b) stk M) := by
  intro n
  induction n with
  | zero =>
    intro j hj M hW hi hd
    obtain rfl : j = 8 := by omega
    exact exec_for (pureVal_ltC hW.target hi lc) (fun h1 => by simp at h1) (fun _ => hk M hW hd)
  | succ n ih =>
    intro j hj M hW hi hd
    have hT := hW.target
    have hj8 : j < 8 := by omega
    refine exec_for (pureVal_ltC hT hi lc) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    -- `data[i] = 0x9e3779b9u * (unsigned)(i + 1);`
    have hsl := slotAt_elem hW.cd hj8
    have hR := pureVal_fillR (u := u) hT hj8 hi lf
    have hwl := word_lt hj8
    generalize hw : word j = w at hR hwl
    have hasg := asgL_int (X := ⟨L, mA u b⟩) (locVal_elemD hT hW.cd hj8 hi lf)
      (volFree_elemD lf) rfl (access_mU hT) hsl hR
    refine exec_assignLStmt hasg ?_
    have hW' := hW.setMem hlt (Nat.le_refl _) (by bomega) (4 * j) ((bytesOfInt 4 (w : Int)).map VerifiedCC.C.AByte.int)
    have hi' : cellVal (VerifiedCC.Logic.setMem M b (4 * j) ((bytesOfInt 4 (w : Int)).map VerifiedCC.C.AByte.int)) (b + 2)
        4 true 4 = some (j : Int) := by
      rw [cellVal_setMem_ne (by bomega)]; exact hi
    -- `i++`
    have hinc : Inc ⟨L, mA u b⟩ (VerifiedCC.Logic.setMem M b (4 * j) ((bytesOfInt 4 (w : Int)).map VerifiedCC.C.AByte.int))
        (lvV "i" tI li[0]!) true (.signed 32) tI (b + 2) 4 true 4 j (j + 1) .int :=
      ⟨⟨.local "i", tI, li[0]!, rfl, mA_i u b, rfl, declVol_mA (.inr (.inr rfl)), access_mI hT, rfl⟩, hi',
        .int, true, 32, rfl, rfl, by rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by omega, by omega⟩⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_int hT (by omega) (by omega)]
    refine ih (j + 1) (by omega) _ (hW'.storeMem hlt (by bomega) (by bomega) 4 _) ?_ ?_
    · rw [cellVal_storeMem' hW'.ci, (mLV_i_int hT).wrap (by simp only [Fits, ↓reduceIte]; omega)]
      push_cast; rfl
    · intro k hk
      rw [cellValAt_storeMem_ne (by bomega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [cellValAt_setMem_disjoint (by rw [bytesInt_length]; omega)]; exact hd k hk
      · rw [cellValAt_setMem_self hsl.readAt, (mLV_s_int hT).wrap (fits_unsigned hwl), hw]
end

end TrackerTheorems.Words
