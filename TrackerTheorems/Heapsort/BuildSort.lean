/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainInv
import TrackerTheorems.Heapsort.SiftCall
import TrackerTheorems.Heapsort.SiftFacts
import TrackerTheorems.Heapsort.Swap
import TrackerTheorems.Logic.KeepsScope

/-!
# `main`'s build and sort loops

    for (i = N / 2 - 1; i >= 0; i--)
      sift(i, N);
    for (n = N - 1; n > 0; n--) {
      struct rec t = { 0, 0 };
      t = heap[0]; heap[0] = heap[n]; heap[n] = t;
      sift(0, n);
    }

* **The build loop** (`build_loop`, and with its block and first clause
  `build_block`): with `k` passes left, `i` holds `k - 1` and the heap
  holds records `a'` with `buildL N a' k = buildL N a (N / 2)`
  (`buildL N a' (k + 1) = buildL N (siftL a' k N) k`); each pass is the
  call `sift(i, N)` (`exec_siftCall`), its memory kept from the heap set
  to `siftL a' k N` (`MInv.sift`), then `i--`. By induction on the passes
  left, it ends with `i` holding `-1` and the heap `buildL N a (N / 2)`.
* **The sort loop** (`sort_loop`, and with its block and first clause
  `sort_block`): with `n` holding `m`, the heap holds `a'` with
  `downL a' m = downL a (N - 1)` (`downL a' (m + 1) = downL (siftL
  (swapA a' 0 (m + 1)) 0 (m + 1)) m`). Each pass (`exec_sortPass`)
  enters the block of `t` (C17 6.8.2, 6.2.4p6: a new object for each
  pass, `t` bound to it in the activation, which keeps the binding, dead,
  after the block), zeroes it (`exec_initT`), exchanges the records `0`
  and `m` through it (`exec_swapRecs`, `0 ≠ m`), calls `sift(0, m)`, and
  frees `t`'s block: the memory is then kept from the caller's with the
  heap set to the new records, but for placement constraints
  (`KeepsP.scope`, `OneMore`). Then `n--`. It ends with `n` holding `0`
  and the heap `downL a (N - 1)`.

Both loops keep `main`'s invariant `MInv` and are stated for every
activation of `main`'s body (`MA`); the sort loop's continuation is given
the activation with `t` rebound.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Records that fit -/

theorem Fits.siftL {a : Arr} (h : Fits a) (i : Nat) {n : Nat} (hn : n ≤ 5000) : Fits (siftL a i n) :=
  siftL_within (P := fun r => r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32) i hn h

theorem Fits.swapA {a : Arr} (h : Fits a) {i j : Nat} (hi : i < 5000) (hj : j < 5000) : Fits (swapA a i j) :=
  swapA_within (P := fun r => r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32) hi hj h

/-! ### Decrements of `i` and `n` -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem}

/-- **`x--`** for `main`'s `int` local `x` holding `v > -2 ^ 31`: it
stores `v - 1` (no overflow, C17 6.5.6p5). -/
theorem inc_decI (hT : L.target = Target.x86_64_linux) (hA : MA u b A) {x : String} (hx : IsI x) {bx : BlockId}
    (hb : A.locals x = some bx) {v : Int} (hc : cellVal M bx 4 true 4 = some v) (h0 : -2 ^ 31 < v)
    (h1 : v < 2 ^ 31) (l : SrcPos) :
    Inc ⟨L, A⟩ M (lvI x l) false (.signed 32) tInt bx 4 true 4 v (v - 1) .int where
  var := ⟨.local x, tInt, l, rfl, hb, rfl, hA.declVol (isI_mem hx), access_int hT, rfl⟩
  cell := hc
  arith := ⟨.int, true, 32, rfl, rfl, by
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [convInt_int' hT (by omega) h1, intArith_sub_signed ⟨by omega, by omega⟩]⟩
end

/-! ### The build loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bp bc bs bh : Nat} {b : BlockId}
  {x sr sm : Nat} {n : Option Int} {stk : List Frame} {K : Cont}

/-- **The build loop**, with `k ≤ N / 2` passes left: `i` holding
`k - 1`, the heap `a'` with `buildL N a' k` the heap build of `a`; it
ends in the continuation (`hk`) with `i` holding `-1` and the heap
`buildL N a (N / 2)`. -/
theorem build_loop [E.PreTrue] (hL : SiftLink L u bs bh) (hs : SiftSpec L E u bh) (a : Arr)
    {sT sP : QualType} {lc : List SrcPos} {l₁ l₂ : SrcPos} {la ls : List SrcPos}
    (hk : ∀ A M, MA u b A → MInv L E u bp bc bs bh b x sr sm (-1) n (buildL 5000 a 2500) M →
      Exec L E log Q (.stmt .null K A stk M)) :
    ∀ k : Nat, k ≤ 2500 → ∀ A a' M, MA u b A → MInv L E u bp bc bs bh b x sr sm ((k : Int) - 1) n a' M →
      buildL 5000 a' k = buildL 5000 a 2500 →
      Exec L E log Q (.stmt (buildFor sT sP lc l₁ l₂ la ls) K A stk M) := by
  have hT := hL.target
  intro k
  induction k with
  | zero =>
    intro _ A a' M hA hi he
    rw [buildL.eq_1] at he
    rw [he] at hi
    refine exec_for (mpv_cmpI hT hA .ge (.inl rfl) hA.i hi.ci 0 lc) (fun h => by simp [cmpNum] at h) fun _ => ?_
    exact hk A M hA (by rw [show ((0 : Nat) : Int) - 1 = -1 from rfl] at hi; exact hi)
  | succ k ih =>
    intro hk' A a' M hA hi he
    refine exec_for (mpv_cmpI hT hA .ge (.inl rfl) hA.i hi.ci 0 lc) (fun _ => ?_) fun h => by
      simp [cmpNum] at h
    -- `sift(i, N);`
    have hci : cellVal M (b + 3) 4 true 4 = some ((k : Nat) : Int) := by
      rw [hi.ci]; congr 1; push_cast; omega
    have hes : argVals ⟨L, A⟩ M (#[rdI "i" la[0]! la[1]!, cI 5000 la[2]!] : Array Ast.Expr).toList =
        some [.int (k : Int), .int ((5000 : Nat) : Int)] := by
      simp [argVals, argVal, mpv_rdI hT hA (.inl rfl) hA.i hci, mpv_cI]
    refine exec_siftCall hL hs (by omega) (Nat.le_refl _) hi.fits hA.unit hi.ok hi.sb hi.hh hes rfl fun M' hK hok' => ?_
    have hi₁ := hi.sift hK hok' (hi.fits.siftL k (Nat.le_refl _))
    have hci₁ : cellVal M' (b + 3) 4 true 4 = some (k : Int) := by
      rw [hi₁.ci]; congr 1; push_cast; omega
    -- `i--`
    refine exec_nullForIncDec (inc_decI hT hA (.inl rfl) hA.i hci₁ (by omega) (by omega) l₁) ?_
    rw [convInt_int' hT (by omega) (by omega)]
    exact ih (by omega) A _ _ hA (hi₁.storeI (by omega) (by omega)) (by rw [← he]; rfl)
end

end TrackerTheorems.Heapsort
