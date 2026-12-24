/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.MainCalls
import TrackerTheorems.Logic.Observed

/-!
# `main`'s declarations

On entry to its body, `main` allocates `i`, `j`, `l` and `sum`, in that
order, in four new blocks from `m₀.next` on (`allocLocals_main`), of
indeterminate value (C17 6.2.4p6). Until each of them has been assigned,
the memory is described by `MPre m₀ f`: sound, the blocks below
`m₀.next` unchanged, the four blocks live, private and of 8 bytes, the
local `k` holding `v` where `f k = some v`. The declarations of `i` and
`j`, with no initialiser, reset theirs (`MPre.reset`, C17 6.7.9p10); the
stores to the locals set theirs (`MPre.store`); once all four are set,
`MInv` holds (`MPre.toMInv`).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The block of `main`'s local `x`, of 8 bytes, allocated in `M`. -/
abbrev lAlloc (L : Linked) (u : Nat) (x : String) (M : Mem) : Mem × BlockId :=
  M.alloc 8 (localAlign L.target (L.comps u) (L.enums u) (mLV x)) (L.declTy u (mLV x).type)
    (.object true) .unit (regLikeIn mainBody (mLV x))

/-- The memory once `main`'s four locals are allocated. -/
abbrev mAlloc (L : Linked) (u : Nat) (M : Mem) : Mem :=
  (lAlloc L u "sum" (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).1).1

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem lAlloc_eq {x : String} (hx : x ∈ mNames) (M : Mem) :
    lAlloc L u x M = M.alloc 8 8 (L.declTy u tULong) (.object true) .unit (regLikeIn mainBody (mLV x)) := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> (simp only [lAlloc]; rw [hT]; rfl)

theorem lAlloc_ok {x : String} (hx : x ∈ mNames) {M : Mem} (h : MemOK M) : MemOK (lAlloc L u x M).1 := by
  rw [lAlloc_eq hT hx]; exact h.alloc (by decide) (by decide)

/-- **`main`'s locals allocated**, `i`, `j`, `l` and `sum` at `M.next`
on. -/
theorem allocLocals_main {M : Mem} (hok : MemOK M) :
    AllocLocals L (Act.start u mainDecl mainBody) M ["i", "j", "l", "sum"] (mA u M.next) (mAlloc L u M)
      [M.next, M.next + 1, M.next + 2, M.next + 3] := by
  have h₁ := lAlloc_ok (u := u) hT (x := "i") (by simp [mNames]) hok
  have h₂ := lAlloc_ok (u := u) hT (x := "j") (by simp [mNames]) h₁
  have h₃ := lAlloc_ok (u := u) hT (x := "l") (by simp [mNames]) h₂
  have h₄ := lAlloc_ok (u := u) hT (x := "sum") (by simp [mNames]) h₃
  have h : AllocLocals L (Act.start u mainDecl mainBody) M ["i", "j", "l", "sum"]
      (((((Act.start u mainDecl mainBody).bind "i" (lAlloc L u "i" M).2).bind "j"
        (lAlloc L u "j" (lAlloc L u "i" M).1).2).bind "l"
        (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).2).bind "sum"
        (lAlloc L u "sum" (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).1).2)
      (mAlloc L u M)
      [(lAlloc L u "i" M).2, (lAlloc L u "j" (lAlloc L u "i" M).1).2,
        (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).2,
        (lAlloc L u "sum" (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).1).2] := AllocLocals.cons (mLV_eq u (x := "i") (by simp [mNames])) (by rw [mLV_type (by simp [mNames]), hT]; rfl)
    h₁.minv.consistent
    (AllocLocals.cons (mLV_eq u (x := "j") (by simp [mNames])) (by rw [mLV_type (by simp [mNames]), hT]; rfl)
      h₂.minv.consistent
      (AllocLocals.cons (mLV_eq u (x := "l") (by simp [mNames])) (by rw [mLV_type (by simp [mNames]), hT]; rfl)
        h₃.minv.consistent
        (AllocLocals.cons (mLV_eq u (x := "sum") (by simp [mNames])) (by rw [mLV_type (by simp [mNames]), hT]; rfl)
          h₄.minv.consistent .nil)))
  have e₁ : (lAlloc L u "i" M).2 = M.next := by simp [Mem.alloc]
  have e₂ : (lAlloc L u "j" (lAlloc L u "i" M).1).2 = M.next + 1 := by simp [Mem.alloc]
  have e₃ : (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).2 = M.next + 2 := by simp [Mem.alloc]
  have e₄ : (lAlloc L u "sum" (lAlloc L u "l" (lAlloc L u "j" (lAlloc L u "i" M).1).1).1).2 = M.next + 3 := by
    simp [Mem.alloc]
  rw [e₁, e₂, e₃, e₄] at h
  exact h
end

/-- **The memory before all of `main`'s locals are set** (module
documentation). -/
structure MPre (m₀ : Mem) (f : Nat → Option Nat) (M : Mem) : Prop where
  ok : MemOK M
  next : M.next = m₀.next + 4
  old : ∀ c, c < m₀.next → M.blocks c = m₀.blocks c
  ext : M.extCalls = m₀.extCalls
  cell : ∀ k, k < 4 → CellAt M (m₀.next + k) 8 8
  val : ∀ k, k < 4 → ∀ v, f k = some v → cellVal M (m₀.next + k) 8 false 8 = some (v : Int)
  blk : ∀ k, k < 4 → ∃ blk, M.blocks (m₀.next + k) = some blk ∧ blk.alive = true ∧ blk.shared = false

/-- The allocations so far: `n` blocks from `m₀.next` on. -/
structure Allocd (m₀ : Mem) (n : Nat) (M : Mem) : Prop where
  ok : MemOK M
  next : M.next = m₀.next + n
  old : ∀ c, c < m₀.next → M.blocks c = m₀.blocks c
  ext : M.extCalls = m₀.extCalls
  cell : ∀ k, k < n → CellAt M (m₀.next + k) 8 8
  blk : ∀ k, k < n → ∃ blk, M.blocks (m₀.next + k) = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {m₀ M M' : Mem} {f : Nat → Option Nat}

theorem Allocd.zero (h : MemOK m₀) : Allocd m₀ 0 m₀ where
  ok := h
  next := rfl
  old _ _ := rfl
  ext := rfl
  cell _ h := absurd h (Nat.not_lt_zero _)
  blk _ h := absurd h (Nat.not_lt_zero _)

theorem Allocd.step {n : Nat} (h : Allocd m₀ n M) {ty : DeclTy} (hvty : tyVolFree ty = true) (hty : tyConstFree ty = true) {rl : Bool} :
    Allocd m₀ (n + 1) (M.alloc 8 8 ty (.object true) .unit rl).1 where
  ok := h.ok.alloc (by decide) (by decide)
  next := by simp [Mem.alloc, h.next, Nat.add_assoc]
  old c hc := by rw [alloc_blocks_ne (by rw [h.next]; bomega), h.old c hc]
  ext := h.ext
  cell k hk := by
    by_cases e : k = n
    · subst e; rw [← h.next]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) hvty hty
    · obtain ⟨blk, hb, hr⟩ := h.cell k (by omega)
      exact ⟨blk, by rw [alloc_blocks_ne (by rw [h.next]; bomega), hb], hr⟩
  blk k hk := by
    by_cases e : k = n
    · subst e; rw [← h.next]; simp [Mem.alloc, Mem.update]
    · obtain ⟨blk, hb, hr⟩ := h.blk k (by omega)
      exact ⟨blk, by rw [alloc_blocks_ne (by rw [h.next]; bomega), hb], hr⟩

/-- At the allocation of the four locals, none is set. -/
theorem Allocd.toPre (h : Allocd m₀ 4 M) : MPre m₀ (fun _ => none) M where
  ok := h.ok
  next := h.next
  old := h.old
  ext := h.ext
  cell := h.cell
  val _ _ _ e := by cases e
  blk := h.blk

theorem mPre_alloc {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux) (h : MemOK m₀) :
    MPre m₀ (fun _ => none) (mAlloc L u m₀) := by
  simp only [mAlloc, lAlloc_eq hT (show "i" ∈ mNames by simp [mNames]), lAlloc_eq hT (show "j" ∈ mNames by simp [mNames]),
    lAlloc_eq hT (show "l" ∈ mNames by simp [mNames]), lAlloc_eq hT (show "sum" ∈ mNames by simp [mNames])]
  have hvf : tyVolFree (L.declTy u tULong) = true := tyVolFree_declared rfl rfl
  have hcf : tyConstFree (L.declTy u tULong) = true := tyConstFree_declared rfl rfl
  exact (((((Allocd.zero h).step hvf hcf).step hvf hcf).step hvf hcf).step hvf hcf).toPre

/-- **A store to a local**, `v` in range: the local `k` holds `v`. -/
theorem MPre.store (h : MPre m₀ f M) {k : Nat} (hk : k < 4) {v : Nat} (hv : v < 2 ^ 64) :
    MPre m₀ (fun k' => if k' = k then some v else f k') (storeMem M (m₀.next + k) 8 v) where
  ok := h.ok.storeMem (fun blk hb => by
    obtain ⟨blk', hb', -, hs⟩ := h.blk k hk; rw [hb] at hb'; cases hb'; exact hs) _ _
  next := by rw [storeMem_next]; exact h.next
  old c hc := by rw [storeMem_blocks_ne (by bomega), h.old c hc]
  ext := storeMem_extCalls'.trans h.ext
  cell k' hk' := by
    by_cases e : k' = k
    · subst e; exact cellAt_of_cellVal (cellVal_storeMem' (s := false) (h.cell k' hk') (v : Int))
    · exact cellAt_storeMem_ne (by bomega) (h.cell k' hk')
  val k' hk' v' hv' := by
    by_cases e : k' = k
    · subst e; simp only [↓reduceIte, Option.some.injEq] at hv'; subst hv'
      rw [cellVal_storeMem' (h.cell k' hk'), wrap_ulong hv]
    · simp only [e, ↓reduceIte] at hv'
      rw [cellVal_storeMem_ne (show m₀.next + k' ≠ m₀.next + k by bomega)]; exact h.val k' hk' v' hv'
  blk k' hk' := by
    obtain ⟨blk, hb, ha, hs⟩ := h.blk k' hk'
    by_cases e : k' = k
    · subst e
      obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 8 (v : Int)
      exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
    · exact ⟨blk, by rw [storeMem_blocks_ne (show m₀.next + k' ≠ m₀.next + k by bomega), hb], ha, hs⟩

/-- **A declaration with no initialiser** of a local not set resets its
bytes. -/
theorem MPre.reset (h : MPre m₀ f M) {k : Nat} (hk : k < 4) (hf : f k = none)
    (hr : ResetOf M (m₀.next + k) 8 M') : MPre m₀ f M' where
  ok := h.ok.resetOf (fun blk hb => by
    obtain ⟨blk', hb', -, hs⟩ := h.blk k hk; rw [hb] at hb'; cases hb'; exact hs) hr
  next := by rw [resetOf_next hr]; exact h.next
  old c hc := by rw [resetOf_blocks_ne hr (by bomega), h.old c hc]
  ext := (resetOf_extCalls hr).trans h.ext
  cell k' hk' := resetOf_cellAt hr (h.cell k' hk')
  val k' hk' v' hv' := by
    by_cases e : k' = k
    · subst e; rw [hf] at hv'; cases hv'
    · rw [resetOf_cellVal_ne hr (show m₀.next + k' ≠ m₀.next + k by bomega)]; exact h.val k' hk' v' hv'
  blk k' hk' := by
    obtain ⟨blk, hb, ha, hs⟩ := h.blk k' hk'
    by_cases e : k' = k
    · subst e
      obtain ⟨blk', hb', ha', hs'⟩ := resetOf_flags hr hb
      exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
    · exact ⟨blk, by rw [resetOf_blocks_ne hr (show m₀.next + k' ≠ m₀.next + k by bomega), hb], ha, hs⟩

/-- `x = k;` for the local `x` of index `n`, before all are set. -/
theorem asgP {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux) (h : MPre m₀ f M) {x : String} {n : Nat}
    (hx : mNames[n]? = some x) (hn : n < 4) {k : Int} (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) (lp : List SrcPos) :
    Asg (mX L u m₀.next) M (lvU x lp[0]!) (.mk (.conv .assign (cI k lp[1]!) false false []) tULong .rvalue lp[2]!)
      (m₀.next + n) 8 false 8 k := by
  have hxm : x ∈ mNames := List.mem_of_getElem? hx
  refine ⟨⟨.local x, tULong, lp[0]!, rfl, ?_, rfl, declVol_mA hxm, access_ulong hT⟩, h.cell n hn, pv_cS hT h0 h1 _ _⟩
  show (mA u m₀.next).locals x = some (m₀.next + n)
  obtain ⟨hn', rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact bindFrom_locals (xs := mNames) _ n hn' (by decide)

/-- **All four set**: `MInv`. -/
theorem MPre.toMInv {E : EnvSpec} {L : Linked} {u bp bc bg bl N : Nat} {i j l s : Nat} (h : MPre m₀ f M)
    (hok₀ : MemOK m₀) (hT : L.target = Target.x86_64_linux) (hext : ExtInv L E u pcFty m₀) (hpb : PBlocks u bp bc m₀)
    (hgb : GBlocks u bg bl m₀) (hN : N ≤ m₀.next)
    (hf : ∀ k, k < 4 → f k = some (([i, j, l, s] : List Nat)[k]!)) :
    MInv L E u bp bc bg bl N m₀.next i j l s M where
  target := hT
  ok := h.ok
  ext := hext.of_ext h.ext
  pb := by
    have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
      Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
    obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := hpb
    exact ⟨⟨blk, by rw [h.old _ (hfr hb), hb], ha, hk⟩, blk', by rw [h.old _ (hfr hb'), hb'], ha', hk'⟩
  gb := by
    have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
      Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
    obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := hgb
    exact ⟨⟨blk, by rw [h.old _ (hfr hb), hb], ha, hk⟩, blk', by rw [h.old _ (hfr hb'), hb'], ha', hk'⟩
  hN := hN
  next := by rw [h.next]; bomega
  cell k hk := h.val k hk _ (hf k hk)
  blk := h.blk
end

end TrackerTheorems.Gcdkr
