/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Exprs

/-!
# `hanoi`'s body

**A call of `hanoi(n, s, d, v)` leaves the count and checksum of the
moves `moves n s d v`** (`body_spec`): from a call with `n < 2 ^ 31`
and pegs below 3, in a memory meeting `Pre` whose cells of `moves` and
`check` are readable with values below `2 ^ 64`, every execution of the
body returns, its stores into `moves` and `check` only, with `moves`
advanced by the number of moves modulo `2 ^ 64` and each move, in order,
folded into `check` (`Ends`), by induction on `n`. At the body's
checkpoints (before and after each statement, outside the recursive
calls) the memory is the entry memory with stores into the statics,
then a frame of it (`Mid`), which a store into a static and a recursive
call (`exec_hanoiCall`, this theorem for `n - 1`) keep.
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem foldl_step_lt : ∀ (l : List (Nat × Nat)) {C : Nat}, C < 2 ^ 64 → l.foldl step C < 2 ^ 64
  | [], _, h => h
  | mv :: l, C, _ => foldl_step_lt l (Nat.mod_lt _ (by decide) : step C mv < 2 ^ 64)

theorem moves_succ (n s d v : Nat) : moves (n + 1) s d v = moves n s v d ++ [(s, d)] ++ moves n v d s := rfl

/-- **The memory `m'` at the body's checkpoints** of a call from `m`,
entered in `E`: `E` with stores into the statics, then a frame of it,
placed by `pl'` with the live blocks below the next call's slot,
`X + 16`, agreeing with the caller's placement `pl` below `m.next`. -/
structure Mid (bm bk : BlockId) (m E : Mem) (pl : BlockId → Nat) (X : Nat) (pl' : BlockId → Nat) (m' : Mem) :
    Prop where
  frame : ∃ e, Stores [bm, bk] E e ∧ Keeps e m'
  cons : Consistent m' pl'
  below : Below m' pl' (X + 16)
  agree : ∀ b, b < m.next → pl' b = pl b

section
variable {L : Linked} {u bh bm bk N : Nat} {m E m' : Mem} {pl pl' : BlockId → Nat} {X : Nat}

theorem Mid.next (h : Mid bm bk m E pl X pl' m') : E.next ≤ m'.next := by
  obtain ⟨e, hs, hk⟩ := h.frame
  rw [← hs.next]; exact hk.next_le

/-- A recursive call from `m'` meets `Pre`, at the next slot. -/
theorem Mid.pre (hL : Link L u bh bm bk N) (hp : Pre u bh N m pl X) {pl₀ : BlockId → Nat} {Y : Nat}
    (hsl : Slot E pl₀ Y) (hEn : m.next ≤ E.next) (hEb : ∀ b, b < m.next → E.blocks b = m.blocks b)
    (h : Mid bm bk m E pl X pl' m') : Pre u bh N m' pl' (X + 16) where
  cons := h.cons
  fresh := by obtain ⟨e, hs, hk⟩ := h.frame; exact hk.fresh
  clocked := by obtain ⟨e, hs, hk⟩ := h.frame; exact hk.clocked (hs.clocked hsl.clocked)
  below := h.below
  consBelow := by
    obtain ⟨e, hs, hk⟩ := h.frame
    exact (hk.consBelow (hs.consBelow hsl.consBelow)).mono h.next
  hN := by have := hp.hN; have := h.next; bomega
  fblk := by
    obtain ⟨e, hs, hk⟩ := h.frame
    have hlt : bh < m.next := Nat.lt_of_lt_of_le hp.bhN hp.hN
    rw [hk.old bh (by rw [hs.next]; bomega), hs.blocks_notMem (by simp [hL.hm_ne, hL.hk_ne]), hEb bh hlt]
    exact hp.fblk
  bhN := hp.bhN
  align := by have := hp.align; omega
  pos := by have := hp.pos; omega

/-- The parameters' cells hold what they held at the entry. -/
theorem Mid.param (h : Mid bm bk m E pl X pl' m') {b : BlockId} (hlt : b < E.next) (hbm : bm < b) (hbk : bk < b)
    (n : Nat) (s : Bool) (al : Nat) : cellVal m' b n s al = cellVal E b n s al := by
  obtain ⟨e, hs, hk⟩ := h.frame
  rw [hk.cellVal (by rw [hs.next]; exact hlt), hs.cellVal_notMem (by simp; bomega)]

/-- A store into a static keeps `Mid`. -/
theorem Mid.store (h : Mid bm bk m E pl X pl' m') {b : BlockId} (hb : b ∈ [bm, bk]) (hlt : b < E.next) (n : Nat)
    (w : Int) : Mid bm bk m E pl X pl' (storeMem m' b n w) where
  frame := by
    obtain ⟨e, hs, hk⟩ := h.frame
    exact ⟨_, .store hs hb, hk.storeMem (by rw [hs.next]; exact hlt) n w⟩
  cons := consistent_storeMem h.cons _ _ _
  below := below_storeMem h.below _ _ _
  agree := h.agree

/-- A recursive call keeps `Mid`. -/
theorem Mid.call (h : Mid bm bk m E pl X pl' m') (hEn : m.next ≤ E.next) (hbm : bm < E.next) (hbk : bk < E.next)
    {n s d v A C : Nat} {M : Mem} (he : Ends bm bk m' pl' n s d v A C M) : ∃ pl₂, Mid bm bk m E pl X pl₂ M := by
  obtain ⟨⟨m'', hs', hk'⟩, -, -, pl₂, hc₂, hag₂⟩ := he
  obtain ⟨e, hs, hk⟩ := h.frame
  obtain ⟨e₂, hs₂, hk₂⟩ := hs'.keeps hk (by
    intro b hb; rw [hs.next]; simp at hb; rcases hb with rfl | rfl <;> assumption)
  refine ⟨pl₂, ⟨e₂, hs.trans hs₂, hk₂.trans hk'⟩, hc₂,
    Keeps.below hk' (hs'.placedBelow h.below) (fun b hb => hag₂ b (by rw [hs'.next] at hb; exact hb)),
    fun b hb => ?_⟩
  have := h.next
  rw [hag₂ b (by bomega)]; exact h.agree b hb

/-- At the end of the body, the parameters' blocks die, leaving stores
into the statics and a frame of the caller's memory. -/
theorem Mid.finish (h : Mid bm bk m E pl X pl' m') (hEp : Pushed m E 4) (hf : VerifiedCC.Logic.Mem.Fresh m)
    (hbm : bm < m.next) (hbk : bk < m.next) :
    (∃ m₀, Stores [bm, bk] m m₀ ∧ Keeps m₀ (m'.freeAll (hBlocks m))) ∧
      ∃ pl₂, Consistent (m'.freeAll (hBlocks m)) pl₂ ∧ ∀ b, b < m.next → pl₂ b = pl b := by
  obtain ⟨e, hs, hk⟩ := h.frame
  obtain ⟨m₀, hs₀, hp₀⟩ := hs.pushed hEp (by intro b hb; simp at hb; rcases hb with rfl | rfl <;> assumption)
  have hk₀ := Keeps.callN (hs₀.fresh hf) hp₀ hk
  have hc₀ := Keeps.callN_consistent hp₀ hk h.cons
  rw [hs₀.next, ← hBlocks_eq] at hk₀ hc₀
  exact ⟨⟨m₀, hs₀, hk₀⟩, pl', hc₀, h.agree⟩
end

/-! ### The body -/

section
variable {L : Linked} {u bh bm bk N : Nat}

/-- **`hanoi`'s body leaves the count and checksum of the moves** (module documentation). -/
theorem body_spec (hL : Link L u bh bm bk N) (E : EnvSpec) [E.PreTrue] (log : List Event) :
    ∀ n, n < 2 ^ 31 → BodySpec L E log u bh bm bk N n := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro hn m pl X stk s d v A C hp hs hd hv hA hC hcm hck
    obtain ⟨fnT, pT, gnT, gT, l₀, l₁, l₂, lm, l₃, a₁, b₁, c₁, d₁, e₁, f₁, g₁, h₁, i₁, j₁, hb⟩ := hanoiBody_body'
    have hbm : bm < m.next := Nat.lt_of_lt_of_le hL.bm_lt hp.hN
    have hbk : bk < m.next := Nat.lt_of_lt_of_le hL.bk_lt hp.hN
    have hc := hEntry_cell (ty := L.declTy u tInt) (m := m) (args_range hn hs hd hv)
    obtain ⟨pl₀, hsl, hag⟩ := hp.slot.entry (L.declTy u tInt) ((0 : Nat) : Int) s d v
    have hmid : Mid bm bk m (hEntry (L.declTy u tInt) m ((0 : Nat) : Int) s d v) pl X pl₀ (hEntry (L.declTy u tInt) m ((0 : Nat) : Int) s d v) :=
      ⟨⟨_, .refl, Keeps.refl hsl.fresh⟩, hsl.cons, hsl.below, hag⟩
    rw [hb]
    refine exec_block_nil (exec_nullSeq (exec_ite (pv_condN hT hc.1 l₀) (fun _ => ?_) (fun h => by simp at h)))
    refine only_retNone.exec (.done ⟨_, _, rfl, ?_⟩)
    simp only [Cont.scopes, List.nil_append, List.append_nil]
    obtain ⟨hfr, pl₂, hc₂, hag₂⟩ := hmid.finish (hEntry_pushed m _ _ _ _) hp.fresh hbm hbk
    refine ⟨hfr, ?_, ?_, pl₂, hc₂, hag₂⟩
    · rw [cellVal_freeAll (by simp; bomega), hEntry_cellVal_lt hbm, hcm]
      simp [moves, Nat.mod_eq_of_lt hA]
    · rw [cellVal_freeAll (by simp; bomega), hEntry_cellVal_lt hbk, hck]
      simp [moves]
  | succ n ih =>
    intro hn m pl X stk s d v A C hp hs hd hv hA hC hcm hck
    have ih := ih (by omega)
    obtain ⟨fnT, pT, gnT, gT, l₀, l₁, l₂, lm, l₃, a₁, b₁, c₁, d₁, e₁, f₁, g₁, h₁, i₁, j₁, hb⟩ := hanoiBody_body'
    have hbm : bm < m.next := Nat.lt_of_lt_of_le hL.bm_lt hp.hN
    have hbk : bk < m.next := Nat.lt_of_lt_of_le hL.bk_lt hp.hN
    have hEn := hEntry_next (ty := L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v
    have hEb : ∀ b, b < m.next → (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v).blocks b = m.blocks b :=
      fun b hb => hEntry_blocks_lt hb _ _ _ _
    obtain ⟨c0, c1, c2, c3⟩ := hEntry_cell (ty := L.declTy u tInt) (m := m) (args_range hn hs hd hv)
    obtain ⟨pl₀, hsl, hag⟩ := hp.slot.entry (L.declTy u tInt) ((n + 1 : Nat) : Int) s d v
    have hmid₀ : Mid bm bk m (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v) pl X pl₀
        (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v) :=
      ⟨⟨_, .refl, Keeps.refl hsl.fresh⟩, hsl.cons, hsl.below, hag⟩
    have hEle : m.next ≤ (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v).next := by rw [hEn]; bomega
    have hbmE : bm < (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v).next := by rw [hEn]; bomega
    have hbkE : bk < (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v).next := by rw [hEn]; bomega
    -- the parameters' cells, during the body
    have hpar : ∀ {pl' m'}, Mid bm bk m (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v) pl X pl' m' →
        cellVal m' m.next 4 true 4 = some ((n + 1 : Nat) : Int) ∧ cellVal m' (m.next + 1) 4 true 4 = some (s : Int) ∧
          cellVal m' (m.next + 2) 4 true 4 = some (d : Int) ∧ cellVal m' (m.next + 3) 4 true 4 = some (v : Int) := by
      intro pl' m' h
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h.param (by rw [hEn]; bomega) (by bomega) (by bomega)]
      all_goals first | exact c0 | exact c1 | exact c2 | exact c3
    rw [hb]
    refine exec_block_nil (exec_nullSeq (exec_ite (pv_condN hT c0 l₀) (fun h => absurd (ite_eq_right_iff.2 fun hp => absurd hp (by omega)) h) (fun _ => ?_)))
    refine exec_nullSeq ?_
    -- `hanoi(n - 1, from, via, to)`
    have hcmE : cellVal (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v) bm 8 false 8 = some (A : Int) := by
      rw [hEntry_cellVal_lt hbm, hcm]
    have hckE : cellVal (hEntry (L.declTy u tInt) m ((n + 1 : Nat) : Int) s d v) bk 8 false 8 = some (C : Int) := by
      rw [hEntry_cellVal_lt hbk, hck]
    refine exec_hanoiCall hL ih (by omega) hs hv hd hA hC rfl (hmid₀.pre hL hp hsl hEle hEb) hcmE hckE
      (pv_recArgs hT (by omega) c0 (.inr (.inl rfl)) ref_from c1 (.inr (.inr (.inr rfl))) ref_via c3
        (.inr (.inr (.inl rfl))) ref_to c2 l₁) rfl (fun M₁ he₁ => ?_)
    obtain ⟨pl₁, hmid₁⟩ := hmid₀.call hEle hbmE hbkE he₁
    obtain ⟨-, hcm₁, hck₁, -⟩ := he₁
    obtain ⟨p0, p1, p2, p3⟩ := hpar hmid₁
    refine exec_nullSeq ?_
    -- `moves++`
    have hA₁ : (A + (moves n s v d).length) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    refine exec_incDecStmt (inc_moves hT hL rfl hA₁ hcm₁) ?_
    rw [convInt_ull hT (by omega) (by omega)]
    have hmid₂ := hmid₁.store (b := bm) (by simp) hbmE 8
      (((((A + (moves n s v d).length) % 2 ^ 64 : Nat) : Int) + 1) % 2 ^ 64)
    obtain ⟨q0, q1, q2, q3⟩ := hpar hmid₂
    refine exec_nullSeq ?_
    -- `check = …`
    have hC₁ := foldl_step_lt (moves n s v d) hC
    refine exec_assignStmt (asg_check hT hL hs hd (by rw [cellVal_storeMem_ne hL.mk_ne.symm]; exact hck₁) q1 q2
      l₂ lm) ?_
    have hmid₃ := hmid₂.store (b := bk) (by simp) hbkE 8 (((step ((moves n s v d).foldl step C) (s, d)) : Nat) : Int)
    obtain ⟨r0, r1, r2, r3⟩ := hpar hmid₃
    refine exec_nullSeq ?_
    -- `hanoi(n - 1, via, to, from)`
    have hA₂ : ((A + (moves n s v d).length) % 2 ^ 64 + 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hC₂ : step ((moves n s v d).foldl step C) (s, d) < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hcm₃ : cellVal (storeMem (storeMem M₁ bm 8
        (((((A + (moves n s v d).length) % 2 ^ 64 : Nat) : Int) + 1) % 2 ^ 64)) bk 8 (((step ((moves n s v d).foldl step C) (s, d)) : Nat) : Int)) bm 8 false 8 =
        some (((((A + (moves n s v d).length) % 2 ^ 64 + 1) % 2 ^ 64 : Nat) : Int)) := by
      rw [cellVal_storeMem_ne hL.mk_ne, cellVal_storeMem' (cellAt_of_cellVal hcm₁)]
      simp only [wrapInt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      rw [BitVec.toNat_ofInt]
      omega
    have hck₃ : cellVal (storeMem (storeMem M₁ bm 8
        (((((A + (moves n s v d).length) % 2 ^ 64 : Nat) : Int) + 1) % 2 ^ 64)) bk 8 (((step ((moves n s v d).foldl step C) (s, d)) : Nat) : Int)) bk 8 false 8 =
        some (((step ((moves n s v d).foldl step C) (s, d)) : Nat) : Int) := by
      rw [cellVal_storeMem' (cellAt_storeMem_ne hL.mk_ne.symm (cellAt_of_cellVal hck₁))]
      simp only [wrapInt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      rw [BitVec.toNat_ofInt]
      omega
    refine exec_hanoiCall hL ih (by omega) hv hd hs hA₂ hC₂ rfl (hmid₃.pre hL hp hsl hEle hEb) hcm₃ hck₃
      (pv_recArgs hT (by omega) r0 (.inr (.inr (.inr rfl))) ref_via r3 (.inr (.inr (.inl rfl))) ref_to r2
        (.inr (.inl rfl)) ref_from r1 l₃) rfl (fun M₄ he₄ => ?_)
    obtain ⟨pl₄, hmid₄⟩ := hmid₃.call hEle hbmE hbkE he₄
    obtain ⟨-, hcm₄, hck₄, -⟩ := he₄
    refine exec_nullSeqEnd (exec_nullEnd (exec_nullEnd (only_nullStop.exec (.done ⟨_, _, rfl, ?_⟩))))
    simp only [Cont.scopes]
    rw [show (M₄.freeAll []).freeAll (hBlocks m) = M₄.freeAll (hBlocks m) from rfl,
      show (M₄.freeAll (hBlocks m)).freeAll [] = M₄.freeAll (hBlocks m) from rfl]
    obtain ⟨hfr, pl₅, hc₅, hag₅⟩ := hmid₄.finish (hEntry_pushed m _ _ _ _) hp.fresh hbm hbk
    refine ⟨hfr, ?_, ?_, pl₅, hc₅, hag₅⟩
    · rw [cellVal_freeAll (by simp; bomega), hcm₄, moves_succ]
      simp only [List.length_append, List.length_singleton, Option.some.injEq, Int.natCast_inj]
      omega
    · rw [cellVal_freeAll (by simp; bomega), hck₄, moves_succ]
      simp [List.foldl_append]
end

end TrackerTheorems.Hanoi
