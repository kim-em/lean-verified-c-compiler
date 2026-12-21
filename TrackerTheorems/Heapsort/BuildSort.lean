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

/-- **The build loop's block**: `i = N / 2 - 1`, then the loop
(`build_loop`, all `N / 2` passes); the continuation (`hk`) after the
block has `i` holding `-1` and the heap `buildL N a (N / 2)`. -/
theorem build_block [E.PreTrue] (hL : SiftLink L u bs bh) (hs : SiftSpec L E u bh) {A : Act} (hA : MA u b A)
    {i : Int} {a : Arr} {M : Mem} (hi : MInv L E u bp bc bs bh b x sr sm i n a M)
    {sT sP : QualType} {b₀ lc : List SrcPos} {l₁ l₂ : SrcPos} {la ls : List SrcPos}
    (hk : ∀ A M, MA u b A → MInv L E u bp bc bs bh b x sr sm (-1) n (buildL 5000 a 2500) M →
      Exec L E log Q (.stmt .null K A stk M)) :
    Exec L E log Q (.stmt (.block #[] #[.expr (buildInit b₀), buildFor sT sP lc l₁ l₂ la ls]) K A stk M) := by
  have hT := hL.target
  refine exec_block_nil (exec_nullSeq ?_)
  have hv : pureVal ⟨L, A⟩ M (.mk (.arith .sub (.signed 32) (arC .div 5000 2 b₀[1]! b₀[2]! b₀[3]!) (cI 1 b₀[4]!) false)
      tInt .rvalue b₀[5]!) = some 2499 := by
    simp (config := { decide := true }) [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty, QualType.quals,
      intArith, checkS]
  refine exec_assignStmt ⟨⟨.local "i", tInt, b₀[0]!, rfl, hA.i, rfl, hA.declVol (by simp), access_int hT⟩,
    cellAt_of_cellVal hi.ci, hv⟩ ?_
  refine exec_nullSeq ?_
  refine build_loop hL hs a (fun A' M' hA' hi' => exec_nullSeqEnd (exec_nullEnd (hk A' M' hA' hi'))) 2500
    (Nat.le_refl _) A a _ hA ?_ rfl
  exact hi.storeI (i' := 2499) (by decide) (by decide)
end

/-! ### A pass of the sort loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bp bc bs bh : Nat} {b : BlockId}
  {x sr sm : Nat} {stk : List Frame}

theorem mLV_t_type : (mLV "t").type = tRec := rfl

theorem MA.localVar_t {u : Nat} {b : BlockId} {A : Act} (hA : MA u b A) : A.localVar "t" = some (mLV "t") := by
  simp only [Act.localVar, hA.body, mLV]; rfl

/-- **A pass of the sort loop's body** (module documentation), for `n`
holding `0 < m < N`: the block of `t` runs to its end, the continuation
(`hk`, in the activation with `t` bound to the block it had, now dead)
given the memory with the heap `siftL (swapA a 0 m) 0 m` and `MInv`. -/
theorem exec_sortPass [E.PreTrue] (hL : SiftLink L u bs bh) (hs : SiftSpec L E u bh) {A : Act} (hA : MA u b A)
    {i : Int} {a : Arr} {M : Mem} {m : Nat} (hm0 : 0 < m) (hm : m < 5000)
    (hi : MInv L E u bp bc bs bh b x sr sm i (some (m : Int)) a M)
    {sT sP : QualType} {lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls' : List SrcPos} {K : Cont}
    (hk : ∀ M', MInv L E u bp bc bs bh b x sr sm i (some (m : Int)) (siftL (swapA a 0 m) 0 m) M' →
      Exec L E log Q (.stmt .null K (A.bind "t" M.next) stk M')) :
    Exec L E log Q (.stmt (sortBody sT sP lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls') K A stk M) := by
  have hT := hL.target
  have hX := hA.heapCtx hL
  have hC : L.comps A.unit = program.composites := hX.comps
  have hbh : bh < b := hi.lt.2.2.2
  have hbs : bs < b := hi.lt.2.2.1
  have hnx := hi.next
  have hobj : LocalObj L.target (L.comps A.unit) (mLV "t") 8 4 := by
    rw [hC, hT]; exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, .inl (by decide), by decide⟩
  -- the block of `t`
  obtain ⟨m₁, hal, -, hcell, hok₁⟩ := allocLocals_memOK (L := L) (xs := ["t"]) (a := A)
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy
        exact ⟨_, 8, 4, hA.localVar_t, hobj⟩) hi.ok
  obtain ⟨lv, n', -, -, -, -, hm₁⟩ := allocLocals_one hal
  have hO₁ : OneMore M m₁ := by rw [hm₁]; exact OneMore.alloc _ _ _ _ _ _ _ _
  have hc₁ : CellAt m₁ M.next 8 4 := by simpa using hcell 0 (by simp) hA.localVar_t hobj
  refine exec_block hal ?_
  have hA' : MA u b (A.bind "t" M.next) := hA.bindT M.next
  show Exec L E log Q (.stmt .null (.seq _ (.endBlock [M.next] K)) (A.bind "t" M.next) stk m₁)
  have hX' := hA'.heapCtx hL
  have htb : (A.bind "t" M.next).locals "t" = some M.next := by simp [Act.bind]
  have hlvt : (A.bind "t" M.next).localVar "t" = some (mLV "t") := hA.localVar_t
  have htv : declVol ⟨L, A.bind "t" M.next⟩ (.local "t") = false := by simp only [declVol, hlvt]; rfl
  have hbt : M.next ≠ bh := by bomega
  -- `struct rec t = { 0, 0 };`
  refine exec_nullSeq (exec_initT hX' htb hlvt mLV_t_type hc₁ lt ?_)
  have hO₂ : OneMore M (zeroMem m₁ M.next 8) := hO₁.setNew 0 _
  have hold₂ : ∀ c, c < M.next → (zeroMem m₁ M.next 8).blocks c = M.blocks c := hO₂.old
  have hH₂ : HeapHolds bh (zeroMem m₁ M.next 8) a := hi.hh.of_blocks (hold₂ bh (by bomega))
  have hts₂ : SlotAt (zeroMem m₁ M.next 8) M.next 0 8 4 := slotAt_setMem (slotAt_of_cellAt hc₁)
  have hcn₂ : cellVal (zeroMem m₁ M.next 8) (b + 4) 4 true 4 = some (m : Int) := by
    rw [cellVal_eqB (hold₂ (b + 4) hnx)]; exact hi.cnv
  have hn₂ : ∀ M', SameBut M.next bh (zeroMem m₁ M.next 8) M' → ∀ l₁ l₂,
      pureVal ⟨L, A.bind "t" M.next⟩ M' (rdI "n" l₁ l₂) = some (m : Int) := fun M' hS l₁ l₂ =>
    (pureVal_rdLocal_sameBut hS hA'.n (by bomega) (by bomega) _ _ _ _ _ _ _).trans
      (mpv_rdI hT hA' (.inr rfl) hA'.n hcn₂ l₁ l₂)
  -- `t = heap[0]; heap[0] = heap[n]; heap[n] = t;`
  refine exec_nullSeq (exec_swapRecs hX' hH₂ htb htv hbt hts₂ (i := 0) (c := m) (by decide) hm (by omega)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun M' hS => hn₂ M' hS _ _) (fun M' hS => hn₂ M' hS _ _) ?_)
  refine exec_nullSeq ?_
  -- `sift(0, n);`
  have hS₃ := swapMem_sameBut (M := zeroMem m₁ M.next 8) (bt := M.next) (bh := bh) (a := a) (i := 0) (c := m)
  have hshT : ∀ blk, (zeroMem m₁ M.next 8).blocks M.next = some blk → blk.shared = false := fun blk hb => by
    obtain ⟨blk', hb', hs', -⟩ := hO₂.new; rw [hb] at hb'; cases hb'; exact hs'
  have hshH : ∀ blk, (zeroMem m₁ M.next 8).blocks bh = some blk → blk.shared = false := fun blk hb => by
    obtain ⟨blk', hb', hokb, -⟩ := hH₂; rw [hb] at hb'; cases hb'; exact hokb.shared
  have hok₃ := MemOK.swapMem (a := a) (i := 0) (c := m) (hok₁.setMem (fun blk hb => by
    obtain ⟨blk', hb', hs', -⟩ := hO₁.new; rw [hb] at hb'; cases hb'; exact hs') 0 (zeroBytes 8)) hshT hshH hbt
  have hsb₃ : SiftBlock u bs (swapMem (zeroMem m₁ M.next 8) M.next bh a 0 m) := by
    obtain ⟨blk, hb, hal', hkd⟩ := hi.sb
    exact ⟨blk, by rw [hS₃ bs (by bomega) (Ne.symm hi.dis.2.2), hold₂ bs (by bomega), hb], hal', hkd⟩
  have hcn₃ : cellVal (swapMem (zeroMem m₁ M.next 8) M.next bh a 0 m) (b + 4) 4 true 4 = some (m : Int) := by
    rw [cellVal_eqB (hS₃ (b + 4) (by bomega) (by bomega))]; exact hcn₂
  have hes : argVals ⟨L, A.bind "t" M.next⟩ (swapMem (zeroMem m₁ M.next 8) M.next bh a 0 m)
      (#[cI 0 ls[0]!, rdI "n" ls[1]! ls[2]!] : Array Ast.Expr).toList = some [.int ((0 : Nat) : Int), .int (m : Int)] := by
    simp [argVals, argVal, mpv_rdI hT hA' (.inr rfl) hA'.n hcn₃, mpv_cI]
  have hfa := hi.fits.swapA (i := 0) (j := m) (by decide) hm
  refine exec_siftCall hL hs hm0 (by omega) hfa hA'.unit hok₃ hsb₃ (swapMem_heapHolds hH₂ hbt) hes rfl
    fun M₄ hK hok₄ => ?_
  -- the end of the block: `t` dies
  refine exec_nullSeqEnd (exec_nullEnd ?_)
  have hH₂' : HeapHolds bh (setMem (zeroMem m₁ M.next 8) M.next 0 (recBytes (a 0))) a :=
    hH₂.of_blocks (setMem_blocks_ne (Ne.symm hbt))
  rw [show heapSet (swapMem (zeroMem m₁ M.next 8) M.next bh a 0 m) bh (siftL (swapA a 0 m) 0 m) =
      heapSet (setMem (zeroMem m₁ M.next 8) M.next 0 (recBytes (a 0))) bh (siftL (swapA a 0 m) 0 m) from
    hH₂'.heapSet_heapSet _ _] at hK
  have hO₄ : OneMore (heapSet M bh (siftL (swapA a 0 m) 0 m))
      (heapSet (setMem (zeroMem m₁ M.next 8) M.next 0 (recBytes (a 0))) bh (siftL (swapA a 0 m) 0 m)) :=
    (hO₂.setNew 0 _).setOld (by bomega) 0 _
  have hKs : KeepsP (heapSet M bh (siftL (swapA a 0 m) 0 m)) (M₄.freeAll [M.next]) := by
    have := KeepsP.scope hO₄ hK
    rwa [show (heapSet M bh (siftL (swapA a 0 m) 0 m)).next = M.next by rw [heapSet, setMem_next]] at this
  have hokF : MemOK (M₄.freeAll [M.next]) := by
    obtain ⟨blk, hb, -, -, hal'⟩ := hO₄.new
    rw [show (heapSet M bh (siftL (swapA a 0 m) 0 m)).next = M.next by rw [heapSet, setMem_next]] at hb
    exact hok₄.freeAll_one (blk := blk) (by rw [hK.old (by rw [hO₄.next, heapSet, setMem_next]; bomega)]; exact hb) hal'
  exact hk _ (hi.sift hKs hokF (hfa.siftL 0 (by omega)))
end

/-! ### The sort loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bp bc bs bh : Nat} {b : BlockId}
  {x sr sm : Nat} {i : Int} {stk : List Frame} {K : Cont}

/-- **The sort loop**, from `n` holding `m < N`, the heap `a'` with
`downL a' m` the sort-down of `a` from `N - 1`: it ends in the
continuation (`hk`) with `n` holding `0` and the heap `downL a (N - 1)`. -/
theorem sort_loop [E.PreTrue] (hL : SiftLink L u bs bh) (hs : SiftSpec L E u bh) (a : Arr)
    {sT sP : QualType} {lc : List SrcPos} {l₁ l₂ : SrcPos} {lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls' : List SrcPos}
    (hk : ∀ A M, MA u b A → MInv L E u bp bc bs bh b x sr sm i (some 0) (downL a 4999) M →
      Exec L E log Q (.stmt .null K A stk M)) :
    ∀ m : Nat, m < 5000 → ∀ A a' M, MA u b A → MInv L E u bp bc bs bh b x sr sm i (some (m : Int)) a' M →
      downL a' m = downL a 4999 →
      Exec L E log Q (.stmt (sortFor sT sP lc l₁ l₂ lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls') K A stk M) := by
  have hT := hL.target
  intro m
  induction m with
  | zero =>
    intro _ A a' M hA hi he
    rw [downL.eq_1] at he
    rw [he] at hi
    refine exec_for (mpv_cmpI hT hA .gt (.inr rfl) hA.n hi.cnv 0 lc) (fun h => by simp [cmpNum] at h) fun _ => ?_
    exact hk A M hA hi
  | succ m ih =>
    intro hm A a' M hA hi he
    refine exec_for (mpv_cmpI hT hA .gt (.inr rfl) hA.n hi.cnv 0 lc) (fun _ => ?_) fun h => by
      simp [cmpNum] at h
    refine exec_sortPass hL hs hA (by omega) hm hi fun M' hi' => ?_
    -- `n--`
    have hA' := hA.bindT M.next
    refine exec_nullForIncDec (inc_decI hT hA' (.inr rfl) hA'.n hi'.cnv (by omega) (by omega) l₁) ?_
    rw [convInt_int' hT (by omega) (by omega)]
    have hi₂ := hi'.storeN (n' := ((m + 1 : Nat) : Int) - 1) (by omega) (by omega)
    rw [show ((m + 1 : Nat) : Int) - 1 = (m : Int) by push_cast; omega] at hi₂ ⊢
    exact ih (by omega) _ _ _ hA' hi₂ (by rw [← he]; rfl)

/-- **The sort loop's block**: `n = N - 1`, then the loop (`sort_loop`,
from `N - 1`); the continuation (`hk`) after the block has `n` holding
`0` and the heap `downL a (N - 1)`. -/
theorem sort_block [E.PreTrue] (hL : SiftLink L u bs bh) (hs : SiftSpec L E u bh) {A : Act} (hA : MA u b A)
    {n : Option Int} {a : Arr} {M : Mem} (hi : MInv L E u bp bc bs bh b x sr sm i n a M)
    {sT sP : QualType} {s₀ lc : List SrcPos} {l₁ l₂ : SrcPos} {lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls' : List SrcPos}
    (hk : ∀ A M, MA u b A → MInv L E u bp bc bs bh b x sr sm i (some 0) (downL a 4999) M →
      Exec L E log Q (.stmt .null K A stk M)) :
    Exec L E log Q (.stmt (.block #[] #[.expr (sortInit s₀),
      sortFor sT sP lc l₁ l₂ lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls']) K A stk M) := by
  have hT := hL.target
  refine exec_block_nil (exec_nullSeq ?_)
  have hv : pureVal ⟨L, A⟩ M (arC .sub 5000 1 s₀[1]! s₀[2]! s₀[3]!) = some 4999 := by
    simp (config := { decide := true }) [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty, QualType.quals,
      intArith, checkS]
  refine exec_assignStmt ⟨⟨.local "n", tInt, s₀[0]!, rfl, hA.n, rfl, hA.declVol (by simp), access_int hT⟩,
    hi.cn, hv⟩ ?_
  refine exec_nullSeq ?_
  refine sort_loop hL hs a (fun A' M' hA' hi' => exec_nullSeqEnd (exec_nullEnd (hk A' M' hA' hi'))) 4999
    (by decide) A a _ hA ?_ rfl
  exact hi.storeN (n' := 4999) (by decide) (by decide)
end

end TrackerTheorems.Heapsort
