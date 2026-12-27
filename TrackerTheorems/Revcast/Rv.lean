/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.RvFacts
import TrackerTheorems.Logic.Internal

/-!
# `reverse(text + o, n)` reverses the `n` bytes of `text` from `o`

`RvSpec`: from `reverse`'s entry for a call `reverse(text + o, n)`,
`2 ≤ n`, `o + n ≤ 31`, `text`'s block a writable private 31-byte object
whose bytes are the `char`s of `f`, `reverse` returns, silently, in a
memory whose blocks below the caller's `next` other than `text`'s are
the caller's, with the caller's external definitions, `text`'s block
the same object with the bytes reversed (`revF`; `RvRet`). `rvSpecOK`
proves it.

The memory of the body is described by `RB` (sound, the caller's blocks
other than `text` as they were, `text`'s block, and the four blocks of
`s`, `len`, `lo` and `hi` live and private), which the writes into
`text` and into the frame's blocks keep (`RB.setMem`), as do the push
of `t`'s block at a pass's start (`RB.pushed`), its death at the end
(`RB.free`, C17 6.2.4p2) and the observations of a condition
(`RB.observed`). The loop's invariant (`RS`, `exec_rvLoop`, by
induction on the passes left) is that after `j` passes `lo` points at
byte `o + j`, `hi` at byte `o + n - 1 - j`, and `text` holds `swF f o n
j`, the first and last `j` bytes of the word exchanged; the test `lo <
hi` (C17 6.5.8p5) is `2 * j + 1 < n`, so the loop makes `n / 2` passes
(`swF_half`), each swapping the bytes at `lo` and `hi` through `t`
(`swF_succ`), then `lo++` and `hi--` (6.5.6p8).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem freeAll_extCalls : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).extCalls = m.extCalls
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [freeAll_extCalls]; rfl
    · exact freeAll_extCalls m bs

theorem freeAll_next : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).next = m.next
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [freeAll_next]; rfl
    · exact freeAll_next m bs

theorem TxHas.congr {m : Mem} {f g : Nat → Int} (h : TxHas m f) (e : ∀ x, x < 31 → f x = g x) : TxHas m g :=
  fun x hx => by rw [← e x hx]; exact h x hx

/-! ### The memory of the body -/

/-- **The memory `P` of `reverse`'s body**, for a call from `m`
(module documentation). -/
structure RB (m P : Mem) : Prop where
  ok : MemOK P
  ext : P.extCalls = m.extCalls
  low : ∀ c, c < m.next → c ≠ 0 → P.blocks c = m.blocks c
  tx : TxBlk P
  pos : 0 < m.next
  next : m.next + 4 ≤ P.next
  alive : ∀ c, m.next ≤ c → c < m.next + 4 → P.isAlive c
  priv : ∀ c, m.next ≤ c → c < m.next + 4 → ∀ blk, P.blocks c = some blk → blk.shared = false

namespace RB
variable {m P P' : Mem}

/-- **A write into `text` or into a block from `m.next` on**, private. -/
theorem setMem (h : RB m P) {c : BlockId} (hc : c = 0 ∨ m.next ≤ c)
    (hp : ∀ blk, P.blocks c = some blk → blk.shared = false) (off : Nat) (bs : List AByte)
    (hbs : AmbJoin P (BytesAmb bs) := by amb_none) :
    RB m (VerifiedCC.Logic.setMem P c off bs) where
  ok := h.ok.setMem hp off bs hbs
  ext := by rw [setMem_extCalls]; exact h.ext
  low c' h1 h2 := by rw [setMem_blocks_ne (by bomega)]; exact h.low c' h1 h2
  tx := by
    rcases hc with rfl | hc
    · exact h.tx.setMem off bs
    · exact h.tx.of_blocks (setMem_blocks_ne (by have := h.pos; bomega))
  pos := h.pos
  next := by rw [setMem_next]; exact h.next
  alive c' h1 h2 := isAlive_setMem (h.alive c' h1 h2)
  priv c' h1 h2 blk hb := by
    by_cases e : c' = c
    · subst e
      cases hb' : P.blocks c' with
      | none => rw [setMem_none hb'] at hb; cases hb
      | some blk₀ =>
        obtain ⟨blk₁, hb₁, -, hs⟩ := setMem_flags hb' off bs
        rw [hb] at hb₁; cases hb₁; rw [hs]; exact h.priv c' h1 h2 blk₀ hb'
    · exact h.priv c' h1 h2 blk (by rw [← setMem_blocks_ne e]; exact hb)

/-- A store into a block from `m.next` on, private. -/
theorem storeMem (h : RB m P) {c : BlockId} (hc : m.next ≤ c) (hp : ∀ blk, P.blocks c = some blk → blk.shared = false)
    (n : Nat) (v : Int) : RB m (VerifiedCC.Logic.storeMem P c n v) := by
  rw [storeMem_eq_setMem]; exact h.setMem (.inr hc) hp _ _

/-- **Blocks pushed.** -/
theorem pushed (h : RB m P) {k : Nat} (hp : Pushed P P' k) (hok : MemOK P') : RB m P' where
  ok := hok
  ext := by rw [hp.ext]; exact h.ext
  low c h1 h2 := by rw [hp.old c (by have := h.next; bomega)]; exact h.low c h1 h2
  tx := h.tx.of_blocks (hp.old 0 (by have := h.next; bomega))
  pos := h.pos
  next := by rw [hp.next]; have := h.next; bomega
  alive c h1 h2 := by
    obtain ⟨blk, hb, ha⟩ := h.alive c h1 h2
    exact ⟨blk, by rw [hp.old c (by have := h.next; bomega)]; exact hb, ha⟩
  priv c h1 h2 blk hb := h.priv c h1 h2 blk (by rw [← hp.old c (by have := h.next; bomega)]; exact hb)

/-- **An observation.** -/
theorem observed (h : RB m P) (ho : Observed P P') : RB m P' where
  ok := h.ok.observed ho
  ext := by obtain ⟨cs, rfl, -⟩ := ho; exact h.ext
  low c h1 h2 := by rw [ho.blocks]; exact h.low c h1 h2
  tx := h.tx.of_blocks (by rw [ho.blocks])
  pos := h.pos
  next := by rw [ho.next]; exact h.next
  alive c h1 h2 := by rw [Mem.isAlive, ho.blocks]; exact h.alive c h1 h2
  priv c h1 h2 blk hb := h.priv c h1 h2 blk (by rw [← ho.blocks]; exact hb)

/-- **A block from `m.next + 4` on dies.** -/
theorem free (h : RB m P) {D : BlockId} (hD : m.next + 4 ≤ D) (hal : P.isAlive D) : RB m (P.freeAll [D]) where
  ok := by obtain ⟨blk, hb, ha⟩ := hal; exact h.ok.freeAll_one hb ha
  ext := by rw [freeAll_extCalls]; exact h.ext
  low c h1 h2 := by
    rw [freeAll_blocks_notMem _ _ (b := c) (by simp; bomega)]; exact h.low c h1 h2
  tx := h.tx.of_blocks (freeAll_blocks_notMem _ _ (b := 0) (by simp; bomega))
  pos := h.pos
  next := by rw [freeAll_next]; exact h.next
  alive c h1 h2 := by
    rw [Mem.isAlive, freeAll_blocks_notMem _ _ (b := c) (by simp; bomega)]; exact h.alive c h1 h2
  priv c h1 h2 blk hb := h.priv c h1 h2 blk (by rw [← freeAll_blocks_notMem P [D] (b := c) (by simp; bomega)]; exact hb)

end RB

/-! ### The loop's states -/

/-- **`reverse`'s state between passes**, after `j` passes (module
documentation). -/
structure RS (m : Mem) (o n : Nat) (f : Nat → Int) (j : Nat) (P : Mem) : Prop where
  rb : RB m P
  has : TxHas P (swF f o n j)
  lo : ptrCellAt P (m.next + 2) 0 8 = some (.blk 0 (o + j) .whole)
  hi : ptrCellAt P (m.next + 3) 0 8 = some (.blk 0 (o + n - 1 - j) .whole)
  slo : SlotAt P (m.next + 2) 0 8 8
  shi : SlotAt P (m.next + 3) 0 8 8

theorem slotAt_eqB {m m' : Mem} {b : BlockId} {off n al : Nat} (e : m'.blocks b = m.blocks b)
    (h : SlotAt m b off n al) : SlotAt m' b off n al := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, e.trans hb, hr⟩

/-- The state stays in a memory with `RB` whose blocks of `text`, `lo`
and `hi` are as they were. -/
theorem RS.of_blocks {m P P' : Mem} {o n j : Nat} {f : Nat → Int} (h : RS m o n f j P) (hr : RB m P')
    (e₀ : P'.blocks 0 = P.blocks 0) (e₂ : P'.blocks (m.next + 2) = P.blocks (m.next + 2))
    (e₃ : P'.blocks (m.next + 3) = P.blocks (m.next + 3)) : RS m o n f j P' where
  rb := hr
  has := h.has.of_blocks e₀
  lo := by rw [ptrCellAt_eqB e₂]; exact h.lo
  hi := by rw [ptrCellAt_eqB e₃]; exact h.hi
  slo := slotAt_eqB e₂ h.slo
  shi := slotAt_eqB e₃ h.shi

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {m : Mem} {K : Cont}
  {stk : List Frame} {lw lt lsl lsh : List SrcPos} {a₁ : SrcPos} {lhl : List SrcPos} {l₁ l₂ a₂ i₁ i₂ d₁ d₂ : SrcPos}

/-- **`reverse`'s loop** (module documentation), after `j` passes, makes
the rest, then the continuation `hk` goes on from the state after
`n / 2`. -/
theorem exec_rvLoop (hL : RvLink L u) {o n : Nat} {f : Nat → Int} (hf : Chars f) (hn : 2 ≤ n) (h31 : o + n ≤ 31)
    (hk : ∀ A P, RvA u m.next A → RS m o n f (n / 2) P → Exec L E log Q (.stmt .null K A stk P)) :
    ∀ (r j : Nat), j + r = n / 2 → ∀ A P, RvA u m.next A → RS m o n f j P →
      Exec L E log Q (.stmt (.while (loLtHi lw) (swapS lt lsl lsh a₁ lhl l₁ l₂ a₂ i₁ i₂ d₁ d₂)) K A stk P) := by
  have hT := hL.target
  intro r
  induction r with
  | zero =>
    intro j hj A P hA h
    obtain rfl : j = n / 2 := by bomega
    refine exec_whileC (cv_loLtHi hT hA h.rb.tx h.lo h.hi lw) (fun _ _ h1 => ?_) fun P' ho _ =>
      hk A P' hA (h.of_blocks (h.rb.observed ho) (by rw [ho.blocks]) (by rw [ho.blocks]) (by rw [ho.blocks]))
    exfalso; apply h1; rw [ite_eq_right]; bomega
  | succ r ih =>
    intro j hj A P hA h
    have hj2 : 2 * j + 1 < n := by bomega
    refine exec_whileC (cv_loLtHi hT hA h.rb.tx h.lo h.hi lw) (fun P₁ ho _ => ?_) fun _ _ h0 => by
      rw [ite_eq_left (by bomega)] at h0; cases h0
    have h₁ : RS m o n f j P₁ := h.of_blocks (h.rb.observed ho) (by rw [ho.blocks]) (by rw [ho.blocks])
      (by rw [ho.blocks])
    -- The pass's block: `t` allocated.
    have hloc : ∀ x ∈ ["t"], ∃ lv n al, A.localVar x = some lv ∧ LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv n al := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨_, 1, 1, hA.lv_eq (by simp [rvNames]), (rvLV_t hT).obj.local _ _⟩
    obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc h₁.rb.ok
    have hcd₁ : CellAt M₁ P₁.next 1 1 := by
      simpa using hc₁ 0 (by decide) (hA.lv_eq (by simp [rvNames])) ((rvLV_t hT).obj.local _ _)
    refine exec_block hal (exec_nullSeq ?_)
    generalize hD : P₁.next = D at hcd₁ hp₁
    have hDn : m.next + 4 ≤ D := hD ▸ h₁.rb.next
    have hA' : RvA u m.next (bindFrom A ["t"] D) := hA.pass D
    have htA : (bindFrom A ["t"] D).locals "t" = some D := pass_t
    have hold : ∀ c, c < m.next + 4 → M₁.blocks c = P₁.blocks c := fun c hc => hp₁.old c (by bomega)
    have hrb₁ : RB m M₁ := h₁.rb.pushed hp₁ hok₁
    have hS₁ : RS m o n f j M₁ := h₁.of_blocks hrb₁ (hold 0 (by bomega)) (hold _ (by bomega)) (hold _ (by bomega))
    have hprivD : ∀ blk, M₁.blocks D = some blk → blk.shared = false := by
      intro blk hb
      obtain ⟨blk', hb', hs, -⟩ := hp₁.new D (by bomega) (by simp; bomega)
      rw [hb] at hb'; cases hb'; exact hs
    -- `char t = *lo;`
    have hlo₁ : o + j < 31 := by bomega
    have hhi₁ : o + n - 1 - j < 31 := by bomega
    generalize hv : swF f o n j (o + j) = v
    generalize hw : swF f o n j (o + n - 1 - j) = w
    have hvc : -128 ≤ v ∧ v < 128 := hv ▸ swF_chars hf o n j _
    have hwc : -128 ≤ w ∧ w < 128 := hw ▸ swF_chars hf o n j _
    have hpv : pureVal ⟨L, bindFrom A ["t"] D⟩ M₁ (starRd "lo" lt) = some v := by
      rw [pv_star hT hA' (by simp [rvNames]) hA'.lo hS₁.lo lt, hS₁.has _ hlo₁, hv]
    refine exec_initInt htA (hA'.lv_eq (by simp [rvNames])) (rvLV_t hT) hcd₁ hpv (exec_nullSeq ?_)
    generalize hM₂ : VerifiedCC.Logic.storeMem M₁ D 1 v = M₂
    have hrb₂ : RB m M₂ := hM₂ ▸ hrb₁.storeMem (by bomega) hprivD 1 v
    have hS₂ : RS m o n f j M₂ := hS₁.of_blocks hrb₂ (by rw [← hM₂, storeMem_blocks_ne (by bomega)])
      (by rw [← hM₂, storeMem_blocks_ne (by bomega)]) (by rw [← hM₂, storeMem_blocks_ne (by bomega)])
    have htv₂ : cellVal M₂ D 1 true 1 = some v := by
      rw [← hM₂, cellVal_storeMem' hcd₁]
      congr 1; exact wrapInt_signed (n := 1) (by simp; bomega) (by simp; bomega) (by decide)
    -- `*lo = *hi;`
    have ha₁ := asgL_int (X := ⟨L, bindFrom A ["t"] D⟩) (m := M₂) (rhs := starRd "hi" lsh)
      (lv_star hT hA' (by simp [rvNames]) hA'.lo hS₂.lo lsl) (volFree_star lsl) rfl (access_char hT)
      (hS₂.rb.tx.slot hlo₁) (by rw [pv_star hT hA' (by simp [rvNames]) hA'.hi hS₂.hi lsh, hS₂.has _ hhi₁, hw])
    refine exec_assignLStmt ha₁ (exec_nullSeq ?_)
    generalize hM₃ : VerifiedCC.Logic.setMem M₂ 0 (o + j) ((bytesOfInt 1 w).map VerifiedCC.C.AByte.int) = M₃
    have hrb₃ : RB m M₃ := hM₃ ▸ hrb₂.setMem (.inl rfl) hS₂.rb.tx.priv _ _
    have hhas₃ := hM₃ ▸ hS₂.has.write hS₂.rb.tx hlo₁ hwc
    have hlo₃ : ptrCellAt M₃ (m.next + 2) 0 8 = some (.blk 0 (o + j) .whole) := by
      rw [← hM₃, ptrCellAt_setMem_ne (by have := hrb₂.pos; bomega)]; exact hS₂.lo
    have hhi₃ : ptrCellAt M₃ (m.next + 3) 0 8 = some (.blk 0 (o + n - 1 - j) .whole) := by
      rw [← hM₃, ptrCellAt_setMem_ne (by have := hrb₂.pos; bomega)]; exact hS₂.hi
    have htv₃ : cellVal M₃ D 1 true 1 = some v := by
      rw [← hM₃, cellVal_setMem_ne (by bomega)]; exact htv₂
    -- `*hi = t;`
    have ha₂ := asgL_int (X := ⟨L, bindFrom A ["t"] D⟩) (m := M₃) (rhs := rdT l₁ l₂)
      (lv_star hT hA' (by simp [rvNames]) hA'.hi hhi₃ lhl) (volFree_star lhl) rfl (access_char hT)
      (hrb₃.tx.slot hhi₁) (pv_rdT hT hA' htA htv₃ l₁ l₂)
    refine exec_assignLStmt ha₂ (exec_nullSeq ?_)
    generalize hM₄ : VerifiedCC.Logic.setMem M₃ 0 (o + n - 1 - j) ((bytesOfInt 1 v).map VerifiedCC.C.AByte.int) = M₄
    have hrb₄ : RB m M₄ := hM₄ ▸ hrb₃.setMem (.inl rfl) hrb₃.tx.priv _ _
    have hhas₄ := hM₄ ▸ hhas₃.write hrb₃.tx hhi₁ hvc
    have hlo₄ : ptrCellAt M₄ (m.next + 2) 0 8 = some (.blk 0 (o + j) .whole) := by
      rw [← hM₄, ptrCellAt_setMem_ne (by have := hrb₂.pos; bomega)]; exact hlo₃
    have hhi₄ : ptrCellAt M₄ (m.next + 3) 0 8 = some (.blk 0 (o + n - 1 - j) .whole) := by
      rw [← hM₄, ptrCellAt_setMem_ne (by have := hrb₂.pos; bomega)]; exact hhi₃
    have hslo₄ : SlotAt M₄ (m.next + 2) 0 8 8 := hM₄ ▸ slotAt_setMem (hM₃ ▸ slotAt_setMem hS₂.slo)
    have hshi₄ : SlotAt M₄ (m.next + 3) 0 8 8 := hM₄ ▸ slotAt_setMem (hM₃ ▸ slotAt_setMem hS₂.shi)
    -- `lo++;`
    obtain ⟨blk₀, hb₀, ha₀, hk₀, hs₀, -⟩ := hrb₄.tx
    have hobj₀ : blk₀.isObject = true := by simp [Block.isObject, hk₀]
    have hpi₁ : PInc ⟨L, bindFrom A ["t"] D⟩ M₄ (.mk (.var (.local "lo")) tPC .lvalue i₁) true 1 (m.next + 2) 8
        (.blk 0 (o + j) .whole) (.blk 0 (o + (j + 1)) .whole) := by
      refine ⟨⟨.local "lo", tPC, i₁, rfl, by simp [refBlock, hA'.lo], hA'.declVol (by simp [rvNames]), rfl,
        access_pc hT⟩, hlo₄, hslo₄, ?_⟩
      simp only [addPtr, hb₀, ha₀, hobj₀, hs₀, incBy, ite_true, true_and]
      rw [ite_eq_left ⟨by bomega, by bomega, by bomega⟩]
      congr 2
    refine exec_ptrIncDecStmt hpi₁ (exec_nullSeq ?_)
    generalize hM₅ : storePtrMem M₄ (m.next + 2) 0 (.blk 0 (o + (j + 1)) .whole) = M₅
    have hrb₅ : RB m M₅ := hM₅ ▸ hrb₄.setMem (.inr (by bomega)) (hrb₄.priv _ (by bomega) (by bomega)) _ _
    have hhi₅ : ptrCellAt M₅ (m.next + 3) 0 8 = some (.blk 0 (o + n - 1 - j) .whole) := by
      rw [← hM₅, ptrCellAt_setMem_ne (by bomega)]; exact hhi₄
    have hshi₅ : SlotAt M₅ (m.next + 3) 0 8 8 := hM₅ ▸ slotAt_setMem hshi₄
    -- `hi--;`
    obtain ⟨blk₅, hb₅, ha₅, hk₅, hs₅, -⟩ := hrb₅.tx
    have hobj₅ : blk₅.isObject = true := by simp [Block.isObject, hk₅]
    have hpi₂ : PInc ⟨L, bindFrom A ["t"] D⟩ M₅ (.mk (.var (.local "hi")) tPC .lvalue d₁) false 1 (m.next + 3) 8
        (.blk 0 (o + n - 1 - j) .whole) (.blk 0 (o + n - 1 - (j + 1)) .whole) := by
      refine ⟨⟨.local "hi", tPC, d₁, rfl, by simp [refBlock, hA'.hi], hA'.declVol (by simp [rvNames]), rfl,
        access_pc hT⟩, hhi₅, hshi₅, ?_⟩
      simp only [addPtr, hb₅, ha₅, hobj₅, hs₅, incBy, Bool.false_eq_true, ite_false, true_and]
      rw [ite_eq_left ⟨by bomega, by bomega, by bomega⟩]
      congr 2; bomega
    refine exec_ptrIncDecStmt hpi₂ (exec_nullSeqEnd (exec_nullEnd (exec_nullWhile ?_)))
    generalize hM₆ : storePtrMem M₅ (m.next + 3) 0 (.blk 0 (o + n - 1 - (j + 1)) .whole) = M₆
    have hrb₆ : RB m M₆ := hM₆ ▸ hrb₅.setMem (.inr (by bomega)) (hrb₅.priv _ (by bomega) (by bomega)) _ _
    -- `t` dies; the next pass.
    have hDal : M₆.isAlive D := by
      obtain ⟨blk, hb, hok⟩ := hcd₁
      rw [← hM₆, ← hM₅, ← hM₄, ← hM₃, ← hM₂, storeMem_eq_setMem]
      exact isAlive_setMem (isAlive_setMem (isAlive_setMem (isAlive_setMem (isAlive_setMem ⟨blk, hb, hok.2.1⟩))))
    rw [show List.range' D ["t"].length = [D] from rfl]
    have hrb₇ : RB m (M₆.freeAll [D]) := hrb₆.free hDn hDal
    have e₇ : ∀ c, c ≠ D → (M₆.freeAll [D]).blocks c = M₆.blocks c := fun c hc =>
      freeAll_blocks_notMem _ _ (by simpa using hc)
    refine ih (j + 1) (by bomega) _ _ hA' ⟨hrb₇, ?_, ?_, ?_, ?_, ?_⟩
    · refine TxHas.congr (hhas₄.of_blocks ?_) fun x _ => ?_
      · rw [e₇ 0 (by bomega), ← hM₆, setMem_blocks_ne (by have := hrb₂.pos; bomega), ← hM₅,
          setMem_blocks_ne (by have := hrb₂.pos; bomega)]
      · rw [swF_succ f hj2 x, ← hv, ← hw]
    · rw [ptrCellAt_eqB (e₇ _ (by bomega)), ← hM₆, ptrCellAt_setMem_ne (by bomega), ← hM₅,
        ptrCellAt_storePtrMem hslo₄.readAt]
    · rw [ptrCellAt_eqB (e₇ _ (by bomega)), ← hM₆, ptrCellAt_storePtrMem hshi₅.readAt]
    · exact slotAt_eqB (e₇ _ (by bomega)) (hM₆ ▸ slotAt_setMem (hM₅ ▸ slotAt_setMem hslo₄))
    · exact slotAt_eqB (e₇ _ (by bomega)) (hM₆ ▸ slotAt_setMem hshi₅)
end

/-! ### The specification -/

/-- **The memory `reverse(text + o, n)` returns in**, from the caller's
`m`: the caller's external definitions and blocks below its `next`
other than `text`'s, a `next` no lower, and `text`'s block the same
object with the `n` bytes from `o` reversed. -/
def RvRet (m : Mem) (o n : Nat) (f : Nat → Int) (M : Mem) : Prop :=
  M.extCalls = m.extCalls ∧ (∀ c, c < m.next → c ≠ 0 → M.blocks c = m.blocks c) ∧ m.next ≤ M.next ∧ TxBlk M ∧
    TxHas M (revF f o n)

/-- **`reverse(text + o, n)` reverses the word** (module documentation):
for the link and environment `L`, `E`, from `reverse`'s entry, its
parameters bound on the caller's sound `m` (`rvEntry`) to the pointer
to byte `o` of `text` and `2 ≤ n` with `o + n ≤ 31`, `text`'s block
writable and private, holding the `char`s of `f`, a silent segment
(`Exec`) to its return of no value, the continuation receiving the
activation this call returns in (of which it may use `a'.fn = rvDecl`)
and the continuation `k` whose scopes `k.scopes` die at the return,
and, once they are freed, a memory `RvRet` relates to `m`, sound. -/
def RvSpec (L : Linked) (E : EnvSpec) (u : Nat) : Prop :=
  ∀ {Q : State → Prop} (o n : Nat) (f : Nat → Int), 2 ≤ n → o + n ≤ 31 → Chars f →
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m → TxBlk m → TxHas m f →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = rvDecl → RvRet m o n f (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret .void k a' stk m₂)) →
    Exec L E log Q (.stmt rvBody.body (.endBlock (List.range' m.next 2) .stop) (rvAct u m.next) stk
      (rvEntry L u m o (n : Int)))

/-- `len < 2`. -/
theorem pv_lenLt2 {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
    (hA : RvA u b A) {n : Int} (hv : cellVal M (b + 1) 4 true 4 = some n) (l : List SrcPos) :
    pureVal ⟨L, A⟩ M (lenLt2 l) = some (if n < 2 then 1 else 0) := by
  have hc : ∀ l', pureVal ⟨L, A⟩ M (cK 2 l') = some 2 := fun _ => rfl
  rw [lenLt2, pureVal]
  simp [pv_rdLen hT hA hv, hc, cmpIsInt, cmpNum, intTy]
  exact ⟨rfl, rfl⟩

/-- **`reverse`'s specification holds** at every link with `RvLink`, in
every environment. -/
theorem rvSpecOK {L : Linked} {E : EnvSpec} {u : Nat} (hL : RvLink L u) : RvSpec L E u := by
  intro Q o n f hn h31 hf m log stk hok htx hhas hk
  have hT := hL.target
  have hn0 : -2 ^ 31 ≤ (n : Int) := by bomega
  have hn1 : (n : Int) < 2 ^ 31 := by bomega
  obtain ⟨hE, hEn, hEs, hEl⟩ := rvEntry_facts (L := L) (u := u) hT m o hn0 hn1
  have hokE : MemOK (rvEntry L u m o n) := MemOK.pushArgs (rvArgs_fit hT o hn0 hn1) hok
  have hpos : 0 < m.next := by
    obtain ⟨blk, hb, -⟩ := htx
    exact Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at hb; cases hb
  obtain ⟨l2, lc₁, lc₂, ll, a, c, d, lw, lt, lsl, lsh, a₁, lhl, l₁, l₂, a₂, i₁, i₂, d₁, d₂, hbody⟩ := rvBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["lo", "hi"], ∃ lv n al, (rvAct u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (rvAct u m.next).unit) (L.enums (rvAct u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 8, 8, rfl, (rvLV_ptr hT (x := "lo") (.inl rfl)).obj.local _ _⟩
    · exact ⟨_, 8, 8, rfl, (rvLV_ptr hT (x := "hi") (.inr rfl)).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal (exec_nullSeq ?_)
  have hA : RvA u m.next (rvBAct u m.next) := rvA_start
  have hclo : CellAt M₁ (m.next + 2) 8 8 := by
    simpa using hc₁ 0 (by decide) rfl ((rvLV_ptr hT (x := "lo") (.inl rfl)).obj.local _ _)
  have hchi : CellAt M₁ (m.next + 3) 8 8 := by
    have := hc₁ 1 (by decide) rfl ((rvLV_ptr hT (x := "hi") (.inr rfl)).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hold : ∀ c, c < m.next + 2 → M₁.blocks c = (rvEntry L u m o n).blocks c := fun c hc =>
    hp₁.old c (by rw [hEn]; exact hc)
  have hs₁ : ptrCellAt M₁ m.next 0 8 = some (.blk 0 o .whole) := by rw [ptrCellAt_eqB (hold _ (by bomega))]; exact hEs
  have hl₁ : cellVal M₁ (m.next + 1) 4 true 4 = some (n : Int) := by
    rw [cellVal_eqB (hold _ (by bomega))]; exact hEl
  have htx₁ : TxBlk M₁ := htx.of_blocks ((hold 0 (by bomega)).trans (hE.old 0 hpos))
  -- `if (len < 2) return;`
  refine exec_ite (pv_lenLt2 hT hA hl₁ l2) (fun h1 => ?_) fun _ => exec_nullSeq ?_
  · exfalso; apply h1; rw [ite_eq_right]; bomega
  -- `char *lo = (char *)s;`
  refine exec_initPtrVar hA.lo (hA.lv_eq (by simp [rvNames])) (rvLV_ptr hT (.inl rfl)) hclo
    (pv_castS hT hA hs₁ lc₁) (exec_nullSeq ?_)
  generalize hM₂ : storePtrMem M₁ (m.next + 2) 0 (.blk 0 o .whole) = M₂
  have e₂ : ∀ c, c ≠ m.next + 2 → M₂.blocks c = M₁.blocks c := fun c hc => by rw [← hM₂, setMem_blocks_ne hc]
  have hs₂ : ptrCellAt M₂ m.next 0 8 = some (.blk 0 o .whole) := by rw [ptrCellAt_eqB (e₂ _ (by bomega))]; exact hs₁
  have hl₂ : cellVal M₂ (m.next + 1) 4 true 4 = some (n : Int) := by
    rw [cellVal_eqB (e₂ _ (by bomega))]; exact hl₁
  -- `char *hi = (char *)s + len - 1;`
  refine exec_initPtrVar hA.hi (hA.lv_eq (by simp [rvNames])) (rvLV_ptr hT (.inr rfl)) (cellAt_eqB (e₂ _ (by bomega)) hchi)
    (pv_hiE hT hA (htx₁.of_blocks (e₂ 0 (by bomega))) hs₂ hl₂ (by bomega) h31 lc₂ ll a c d) (exec_nullSeq ?_)
  generalize hM₃ : storePtrMem M₂ (m.next + 3) 0 (.blk 0 (o + n - 1) .whole) = M₃
  have e₃ : ∀ c, c ≠ m.next + 2 → c ≠ m.next + 3 → M₃.blocks c = M₁.blocks c := fun c h2 h3 => by
    rw [← hM₃, setMem_blocks_ne h3, e₂ c h2]
  -- The loop's first state.
  have hrb₁ : RB m M₁ := {
    ok := hok₁
    ext := hp₁.ext.trans hE.ext
    low c h1 _ := (hold c (by bomega)).trans (hE.old c h1)
    tx := htx₁
    pos := hpos
    next := by rw [hp₁.next, hEn]; simp only [List.length_cons, List.length_nil]; bomega
    alive c h1 h2 := by
      have hc : c = m.next ∨ c = m.next + 1 ∨ c = m.next + 2 ∨ c = m.next + 3 := by bomega
      rcases hc with rfl | rfl | rfl | rfl
      · obtain ⟨blk, hb, hr, -⟩ := ptrCellAt_some hs₁; exact ⟨blk, hb, hr.2.1⟩
      · obtain ⟨blk, hb, hc⟩ := cellAt_of_cellVal hl₁; exact ⟨blk, hb, hc.2.1⟩
      · obtain ⟨blk, hb, hc⟩ := hclo; exact ⟨blk, hb, hc.2.1⟩
      · obtain ⟨blk, hb, hc⟩ := hchi; exact ⟨blk, hb, hc.2.1⟩
    priv c h1 h2 blk hb := by
      by_cases e : c < m.next + 2
      · rw [hold c e] at hb
        obtain ⟨blk', hb', hs, -⟩ := hE.new c h1 e
        rw [hb] at hb'; cases hb'; exact hs
      · obtain ⟨blk', hb', hs, -⟩ := hp₁.new c (by rw [hEn]; bomega) (by rw [hEn]; simp; bomega)
        rw [hb] at hb'; cases hb'; exact hs }
  have hrb₃ : RB m M₃ := by
    rw [← hM₃, ← hM₂]
    exact (hrb₁.setMem (.inr (by bomega)) (hrb₁.priv _ (by bomega) (by bomega)) _ _).setMem (.inr (by bomega))
      ((hrb₁.setMem (.inr (by bomega)) (hrb₁.priv _ (by bomega) (by bomega)) _ _).priv _ (by bomega) (by bomega)) _ _
  have hS₀ : RS m o n f 0 M₃ := {
    rb := hrb₃
    has := by
      refine TxHas.congr (hhas.of_blocks ?_) fun x _ => (swF_zero f o n x).symm
      rw [e₃ 0 (by bomega) (by bomega), hold 0 (by bomega), hE.old 0 hpos]
    lo := by
      rw [← hM₃, ptrCellAt_setMem_ne (by bomega), ← hM₂, ptrCellAt_storePtrMem (slotAt_of_cellAt hclo).readAt]
      rfl
    hi := by
      rw [← hM₃, ptrCellAt_storePtrMem (slotAt_of_cellAt (cellAt_eqB (e₂ _ (by bomega)) hchi)).readAt]
      rfl
    slo := hM₃ ▸ slotAt_setMem (hM₂ ▸ slotAt_setMem (slotAt_of_cellAt hclo))
    shi := hM₃ ▸ slotAt_setMem (slotAt_of_cellAt (cellAt_eqB (e₂ _ (by bomega)) hchi)) }
  -- The loop, then the blocks of `lo` and `hi`, then of `s` and `len`, die.
  refine exec_rvLoop hL hf hn h31 (fun A P hA' h => ?_) (n / 2) 0 (by bomega) _ _ hA hS₀
  refine exec_nullSeqEnd (exec_nullEnd (exec_nullEnd (only_nullStop.exec ?_)))
  have hr₁ : (List.range' (m.next + 2) ["lo", "hi"].length) = [m.next + 2, m.next + 3] := by
    simp [List.range', Nat.add_assoc]
  have hr₂ : List.range' m.next 2 = [m.next, m.next + 1] := by simp [List.range']
  rw [hr₁, hr₂]
  generalize hF : (P.freeAll [m.next + 2, m.next + 3]).freeAll [m.next, m.next + 1] = F
  have eF : ∀ c, c < m.next → F.blocks c = P.blocks c := fun c hc => by
    rw [← hF, freeAll_blocks_notMem _ [m.next, m.next + 1] (b := c) (by simp; bomega),
      freeAll_blocks_notMem _ [m.next + 2, m.next + 3] (b := c) (by simp; bomega)]
  refine hk .stop F _ hA'.fn ?_ ?_
  · show RvRet m o n f F
    refine ⟨?_, fun c h1 h2 => ?_, ?_, h.rb.tx.of_blocks (eF 0 hpos),
      TxHas.congr (h.has.of_blocks (eF 0 hpos)) fun x _ => swF_half f o n x⟩
    · rw [← hF, freeAll_extCalls, freeAll_extCalls]; exact h.rb.ext
    · rw [eF c h1]; exact h.rb.low c h1 h2
    · rw [← hF, freeAll_next, freeAll_next]; have := h.rb.next; bomega
  · show MemOK F
    have hal₁ : ∀ c ∈ [m.next + 2, m.next + 3], P.isAlive c := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact h.rb.alive _ (by bomega) (by bomega)
    have hok₂ := h.rb.ok.freeAll_alive (by simp) hal₁
    rw [← hF]
    refine hok₂.freeAll_alive (by simp) fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have hal := h.rb.alive c (by bomega) (by bomega)
    rw [Mem.isAlive, freeAll_blocks_notMem _ _ (b := c) (by simp; bomega)]
    exact hal

end TrackerTheorems.Revcast
