/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Decimal
import TrackerTheorems.Math.Word

/-!
# heapsort: the fact about the model

Word 0 of line 1 of `outputS` is `12497500` (`output_word`), and
`outputS`'s characters are bytes (`output_bytes`). The module imports
only the model, `TrackerTheorems/Text.lean` and `TrackerTheorems/Math/*`
(docs/design/TRACKER-THEOREMS.md, section 10.1). It holds the general
facts about the heap sort the fact is proved from, which the C proofs
use too, then the facts about the output.

## What the heap sort of `Model.lean` does

General facts about `swapA`, `siftL`, `buildL`, `downL` and `heapsortL`,
for every length `n` and array `a`, proved with no evaluation.

* **It only exchanges records below the length.** `SwapsBelow n a b`
  says `b` is `a` after finitely many exchanges `swapA _ i j` with
  `i, j < n`. Each function's result is such an `a`
  (`siftL_swaps`, `buildL_swaps`, `downL_swaps`, `heapsortL_swaps`), so:
  - a property of every record below `n` stays true (`Within`:
    `swapA_within`, `siftL_within`, `buildL_within`, `downL_within`,
    `heapsortL_within`), which the C proof uses to keep every key and
    serial it copies below `2 ^ 32`;
  - the sum of any `f : Rec → Nat` over the first `n` records is kept
    (`sumBelow`: `siftL_sumBelow`, ..., `heapsortL_sumBelow`), and so is
    the serial sum (`heapsortL_serialsUpTo` and the like);
  - the records at `n` and above are untouched (`SwapsBelow.frame`, `siftL_frame`).
* **It sorts by key** (`heapsortL_sorted`). `HeapFrom a lo n` is the
  max-heap order on the edges from a parent `p ≥ lo` to a child below
  `n`; `HeapBut a lo i n` is the same with the edges from `i` exempt,
  and with `i`'s children at most `i`'s parent. A sift-down at `i`
  turns `HeapBut` into `HeapFrom` (`siftL_heap`). The build phase sifts
  `n / 2 - 1, ..., 0`, each sift extending the heap one parent down
  (`buildL_heap`). In the sort-down phase, `SortInv a m n` holds with
  the first `m + 1` records a heap, the records `m + 1, ..., n - 1` in
  order, and each of those at least every record of the heap part
  (`downL_sorted`).
-/

namespace TrackerTheorems.Heapsort

/-! ### Exchanges below the length -/

/-- **Every record below `n` of `a` has the property `P`.** -/
def Within (n : Nat) (P : Rec → Prop) (a : Arr) : Prop := ∀ j < n, P (a j)

/-- **The sum of `f` over the first `k` records of `a`.** -/
def sumBelow (f : Rec → Nat) (a : Arr) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f a k + f (a k)

/-- **`b` is `a` after finitely many exchanges** of two records below
`n`. -/
inductive SwapsBelow (n : Nat) : Arr → Arr → Prop
  | refl (a : Arr) : SwapsBelow n a a
  | swap {a b : Arr} (i j : Nat) : i < n → j < n → SwapsBelow n (swapA a i j) b → SwapsBelow n a b

theorem SwapsBelow.trans {n : Nat} {a b c : Arr} (h₁ : SwapsBelow n a b) (h₂ : SwapsBelow n b c) :
    SwapsBelow n a c := by
  induction h₁ with
  | refl => exact h₂
  | swap i j hi hj _ ih => exact .swap i j hi hj (ih h₂)

theorem SwapsBelow.mono {n n' : Nat} {a b : Arr} (h : SwapsBelow n' a b) (hn : n' ≤ n) :
    SwapsBelow n a b := by
  induction h with
  | refl => exact .refl _
  | swap i j hi hj _ ih => exact .swap i j (by omega) (by omega) ih

theorem SwapsBelow.single {n : Nat} (a : Arr) {i j : Nat} (hi : i < n) (hj : j < n) :
    SwapsBelow n a (swapA a i j) := .swap i j hi hj (.refl _)

/-- An exchange below `n` keeps every property of every record below `n`. -/
theorem swapA_within {n : Nat} {P : Rec → Prop} {a : Arr} {i j : Nat} (hi : i < n) (hj : j < n)
    (h : Within n P a) : Within n P (swapA a i j) := by
  intro k hk
  unfold swapA
  split
  · exact h j hj
  · split
    · exact h i hi
    · exact h k hk

theorem SwapsBelow.within {n : Nat} {P : Rec → Prop} {a b : Arr} (hs : SwapsBelow n a b)
    (h : Within n P a) : Within n P b := by
  induction hs with
  | refl => exact h
  | swap i j hi hj _ ih => exact ih (swapA_within hi hj h)

/-- **Exchanges below `n` leave the records at `n` and above alone.** -/
theorem SwapsBelow.frame {n : Nat} {a b : Arr} (hs : SwapsBelow n a b) {k : Nat} (hk : n ≤ k) :
    b k = a k := by
  induction hs with
  | refl => rfl
  | swap i j hi hj _ ih =>
    rw [ih]; simp [swapA, Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hk), Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hk)]

theorem sumBelow_congr (f : Rec → Nat) {a b : Arr} :
    ∀ k, (∀ j < k, a j = b j) → sumBelow f a k = sumBelow f b k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumBelow]
    rw [sumBelow_congr f k (fun j hj => h j (by omega)), h k (by omega)]

/-- The sum over the first `k` records after replacing the record at
`i < k` by `r`, plus the old record's `f`, is the old sum plus `f r`. -/
theorem sumBelow_update (f : Rec → Nat) (a : Arr) (i : Nat) (r : Rec) :
    ∀ k, i < k → sumBelow f (updA a i r) k + f (a i) = sumBelow f a k + f r
  | 0, h => absurd h (by omega)
  | k + 1, h => by
    simp only [sumBelow]
    by_cases hik : i = k
    · subst hik
      have hc : sumBelow f (updA a i r) i = sumBelow f a i :=
        sumBelow_congr f i fun j hj => by simp [updA, Nat.ne_of_lt hj]
      simp only [hc, updA, ite_true]; omega
    · have := sumBelow_update f a i r k (by omega)
      have hk : updA a i r k = a k := by simp [updA, Ne.symm hik]
      rw [hk]; omega

/-- **An exchange below `k` keeps the sum of `f` over the first `k`
records**: it is two replacements (`swapA_eq_updA`). -/
theorem sumBelow_swapA (f : Rec → Nat) (a : Arr) {i j k : Nat} (hi : i < k) (hj : j < k) :
    sumBelow f (swapA a i j) k = sumBelow f a k := by
  by_cases hij : i = j
  · subst hij
    exact sumBelow_congr f k fun x _ => by unfold swapA; split <;> simp_all
  · have h1 := sumBelow_update f a i (a j) k hi
    have h2 := sumBelow_update f (updA a i (a j)) j (a i) k hj
    have ha' : updA a i (a j) j = a j := by simp [updA, Ne.symm hij]
    rw [ha'] at h2; rw [swapA_eq_updA a hij]; omega

theorem SwapsBelow.sumBelow {n : Nat} {a b : Arr} (hs : SwapsBelow n a b) (f : Rec → Nat) :
    Heapsort.sumBelow f b n = Heapsort.sumBelow f a n := by
  induction hs with
  | refl => rfl
  | swap i j hi hj _ ih => rw [ih, sumBelow_swapA f _ hi hj]

theorem serialsUpTo_eq_sumBelow (a : Arr) : ∀ k, serialsUpTo a k = sumBelow (·.2) a k
  | 0 => rfl
  | k + 1 => by simp only [serialsUpTo, sumBelow, serialsUpTo_eq_sumBelow a k]

/-! ### The functions only exchange records -/

theorem child_cases (a : Arr) (i n : Nat) : child a i n = 2 * i + 1 ∨ child a i n = 2 * i + 2 := by
  unfold child; split <;> simp

theorem child_lt {a : Arr} {i n : Nat} (h : 2 * i + 1 < n) : child a i n < n := by
  unfold child; split <;> omega

/-- **`siftL a i n` is `a` after exchanges below `n`.** -/
theorem siftL_swaps (a : Arr) (i n : Nat) : SwapsBelow n a (siftL a i n) := by
  fun_induction siftL a i n with
  | case1 a i h₁ h₂ => exact .refl _
  | case2 a i h₁ h₂ ih => exact .swap _ _ (by omega) (child_lt h₁) ih
  | case3 a i h₁ => exact .refl _

/-- **A sift-down in the heap of `n` records leaves the records at `n`
and above alone.** -/
theorem siftL_frame (a : Arr) (i : Nat) {n k : Nat} (hk : n ≤ k) : siftL a i n k = a k :=
  (siftL_swaps a i n).frame hk

/-- **`buildL n a k` is `a` after exchanges below `n`.** -/
theorem buildL_swaps (n : Nat) : ∀ (a : Arr) (k : Nat), SwapsBelow n a (buildL n a k)
  | _, 0 => .refl _
  | a, k + 1 => (siftL_swaps a k n).trans (buildL_swaps n _ k)

/-- **`downL a m` is `a` after exchanges below `m + 1`.** -/
theorem downL_swaps : ∀ (a : Arr) (m : Nat), SwapsBelow (m + 1) a (downL a m)
  | a, 0 => .refl _
  | a, m + 1 =>
    (SwapsBelow.single a (by omega) (by omega)).trans
      (((siftL_swaps _ 0 (m + 1)).mono (by omega)).trans ((downL_swaps _ m).mono (by omega)))

/-- **`heapsortL n a` is `a` after exchanges below `n`.** -/
theorem heapsortL_swaps (n : Nat) (a : Arr) : SwapsBelow n a (heapsortL n a) := by
  unfold heapsortL
  rcases n with _ | n
  · exact .refl _
  · exact (buildL_swaps _ a _).trans ((downL_swaps _ _).mono (by omega))

/-! ### Properties of every record are kept -/

/-- A sift-down in the heap of `n' ≤ n` records keeps a property of
every record below `n`. -/
theorem siftL_within {n n' : Nat} {P : Rec → Prop} {a : Arr} (i : Nat) (hn : n' ≤ n)
    (h : Within n P a) : Within n P (siftL a i n') :=
  ((siftL_swaps a i n').mono hn).within h

/-- The heap build of `n` records keeps a property of every record
below `n`. -/
theorem buildL_within {n : Nat} {P : Rec → Prop} {a : Arr} (k : Nat) (h : Within n P a) :
    Within n P (buildL n a k) :=
  (buildL_swaps n a k).within h

/-- The sort-down from `m`, for `m < n`, keeps a property of every
record below `n`. -/
theorem downL_within {n m : Nat} {P : Rec → Prop} {a : Arr} (hm : m < n) (h : Within n P a) :
    Within n P (downL a m) :=
  ((downL_swaps a m).mono hm).within h

/-- **The heap sort of the first `n` records keeps a property of every
record below `n`.** -/
theorem heapsortL_within {n : Nat} {P : Rec → Prop} {a : Arr} (h : Within n P a) :
    Within n P (heapsortL n a) :=
  (heapsortL_swaps n a).within h

/-! ### Sums are kept -/

theorem siftL_sumBelow (f : Rec → Nat) (a : Arr) (i : Nat) {n n' : Nat} (hn : n' ≤ n) :
    sumBelow f (siftL a i n') n = sumBelow f a n :=
  ((siftL_swaps a i n').mono hn).sumBelow f

theorem buildL_sumBelow (f : Rec → Nat) (n : Nat) (a : Arr) (k : Nat) :
    sumBelow f (buildL n a k) n = sumBelow f a n :=
  (buildL_swaps n a k).sumBelow f

theorem downL_sumBelow (f : Rec → Nat) (a : Arr) {n m : Nat} (hm : m < n) :
    sumBelow f (downL a m) n = sumBelow f a n :=
  ((downL_swaps a m).mono hm).sumBelow f

/-- **The heap sort keeps the sum of `f` over the first `n` records.** -/
theorem heapsortL_sumBelow (f : Rec → Nat) (n : Nat) (a : Arr) :
    sumBelow f (heapsortL n a) n = sumBelow f a n :=
  (heapsortL_swaps n a).sumBelow f

theorem siftL_serialsUpTo (a : Arr) (i : Nat) {n n' : Nat} (hn : n' ≤ n) :
    serialsUpTo (siftL a i n') n = serialsUpTo a n := by
  rw [serialsUpTo_eq_sumBelow, serialsUpTo_eq_sumBelow, siftL_sumBelow _ _ _ hn]

theorem buildL_serialsUpTo (n : Nat) (a : Arr) (k : Nat) :
    serialsUpTo (buildL n a k) n = serialsUpTo a n := by
  rw [serialsUpTo_eq_sumBelow, serialsUpTo_eq_sumBelow, buildL_sumBelow]

theorem downL_serialsUpTo (a : Arr) {n m : Nat} (hm : m < n) :
    serialsUpTo (downL a m) n = serialsUpTo a n := by
  rw [serialsUpTo_eq_sumBelow, serialsUpTo_eq_sumBelow, downL_sumBelow _ _ hm]

/-- **The heap sort keeps the sum of the serials of the first `n`
records.** -/
theorem heapsortL_serialsUpTo (n : Nat) (a : Arr) :
    serialsUpTo (heapsortL n a) n = serialsUpTo a n := by
  rw [serialsUpTo_eq_sumBelow, serialsUpTo_eq_sumBelow, heapsortL_sumBelow]

/-! ### The heap order -/

/-- `c` is a child of `p` in the heap: `2 p + 1` or `2 p + 2`. -/
def Edge (p c : Nat) : Prop := c = 2 * p + 1 ∨ c = 2 * p + 2

/-- **The max-heap order from `lo` in the first `n` records**: on every
edge from a parent `p ≥ lo` to a child below `n`, the child's key is at
most the parent's. -/
def HeapFrom (a : Arr) (lo n : Nat) : Prop :=
  ∀ p c, lo ≤ p → Edge p c → c < n → (a c).1 ≤ (a p).1

/-- **The heap order from `lo` but at `i`**, the state of a sift-down
at `i`: `HeapFrom a lo n` on the edges from parents other than `i`, and
each child of `i` below `n` has a key at most that of `i`'s parent (if
it is at least `lo`). -/
def HeapBut (a : Arr) (lo i n : Nat) : Prop :=
  (∀ p c, lo ≤ p → p ≠ i → Edge p c → c < n → (a c).1 ≤ (a p).1) ∧
  (∀ p c, lo ≤ p → Edge p i → Edge i c → c < n → (a c).1 ≤ (a p).1)

theorem edge_child (a : Arr) (i n : Nat) : Edge i (child a i n) := child_cases a i n

/-- The child the sift-down picks has the largest key among `i`'s
children below `n`. -/
theorem le_child {a : Arr} {i n c : Nat} (he : Edge i c) (hc : c < n) :
    (a c).1 ≤ (a (child a i n)).1 := by
  unfold child Edge at *
  split
  · rcases he with rfl | rfl <;> omega
  · rcases he with rfl | rfl
    · exact Nat.le_refl _
    · omega

theorem swapA_left (a : Arr) (i j : Nat) : swapA a i j i = a j := by simp [swapA]

theorem swapA_right (a : Arr) (i j : Nat) : swapA a i j j = a i := by
  unfold swapA; split <;> simp_all

theorem swapA_other (a : Arr) {i j k : Nat} (hi : k ≠ i) (hj : k ≠ j) : swapA a i j k = a k := by
  simp [swapA, hi, hj]

/-- **A sift-down at `i ≥ lo` restores the heap order from `lo`.** -/
theorem siftL_heap {lo n : Nat} (a : Arr) (i : Nat) (hi : lo ≤ i) (h : HeapBut a lo i n) :
    HeapFrom (siftL a i n) lo n := by
  revert hi h
  fun_induction siftL a i n with
  | case1 a i h₁ h₂ =>
    intro _ h p c hp he hc
    by_cases hpi : p = i
    · subst hpi; exact Nat.le_trans (le_child he hc) h₂
    · exact h.1 p c hp hpi he hc
  | case2 a i h₁ h₂ ih =>
    intro hi h
    have hci := edge_child a i n
    have hcn := child_lt (a := a) h₁
    have hmax : ∀ d, Edge i d → d < n → (a d).1 ≤ (a (child a i n)).1 := fun d hd hdn => le_child hd hdn
    revert ih hci hcn hmax h₂
    generalize child a i n = ch
    intro h₂ ih hci hcn hmax
    have hlt : (a i).1 < (a ch).1 := by omega
    have hne : ch ≠ i := by unfold Edge at hci; omega
    apply ih (by unfold Edge at hci; omega)
    refine ⟨?_, ?_⟩
    · intro p d hp hpc he hd
      by_cases hpi : p = i
      · subst hpi
        rw [swapA_left]
        by_cases hdc : d = ch
        · subst hdc; rw [swapA_right]; omega
        · rw [swapA_other a (by unfold Edge at he; omega) hdc]; exact hmax d he hd
      · rw [swapA_other a hpi hpc]
        by_cases hdi : d = i
        · subst hdi; rw [swapA_left]; exact h.2 p ch hp he hci hcn
        · have hdc : d ≠ ch := by unfold Edge at he hci; omega
          rw [swapA_other a hdi hdc]; exact h.1 p d hp hpi he hd
    · intro p d hp hpc hcd hd
      have hpi : p = i := by unfold Edge at hpc hci; omega
      subst hpi
      rw [swapA_left, swapA_other a (by unfold Edge at hcd hci; omega) (by unfold Edge at hcd; omega)]
      exact h.1 ch d (by unfold Edge at hci; omega) hne hcd hd
  | case3 a i h₁ =>
    intro _ h p c hp he hc
    by_cases hpi : p = i
    · subst hpi; unfold Edge at he; omega
    · exact h.1 p c hp hpi he hc

/-! ### The build phase -/

/-- No record at or above `n / 2` has a child below `n`. -/
theorem heapFrom_half (a : Arr) (n : Nat) : HeapFrom a (n / 2) n := by
  intro p c hp he hc; unfold Edge at he; omega

/-- **The heap build from `k` sifts makes the heap order from 0**, given
the order from `k`. -/
theorem buildL_heap (n : Nat) : ∀ (a : Arr) (k : Nat), HeapFrom a k n → HeapFrom (buildL n a k) 0 n
  | _, 0, h => h
  | a, k + 1, h => by
    apply buildL_heap n _ k
    apply siftL_heap a k (Nat.le_refl _)
    refine ⟨fun p c hp hpk he hc => h p c (by omega) he hc, ?_⟩
    intro p c hp hpk; unfold Edge at hpk; omega

/-- **After the build, the first `n` records are a max-heap.** -/
theorem buildL_half_heap (n : Nat) (a : Arr) : HeapFrom (buildL n a (n / 2)) 0 n :=
  buildL_heap n a _ (heapFrom_half a n)

/-! ### The sort-down phase -/

/-- **The root of a heap of `n` records has the largest key.** -/
theorem heap_root_max {a : Arr} {n : Nat} (h : HeapFrom a 0 n) : ∀ j, j < n → (a j).1 ≤ (a 0).1 := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    rcases j with _ | j
    · exact Nat.le_refl _
    · have hp : j / 2 < j + 1 := by omega
      have he : Edge (j / 2) (j + 1) := by unfold Edge; omega
      exact Nat.le_trans (h _ _ (Nat.zero_le _) he hj) (ih _ hp (by omega))

/-- **The sort-down's invariant** before the step from `m`, in the first
`n` records: the first `m + 1` are a max-heap, the records `m + 1` to
`n - 1` are in key order, and each of those has a key at least that of
every record of the heap part. -/
def SortInv (a : Arr) (m n : Nat) : Prop :=
  HeapFrom a 0 (m + 1) ∧
  (∀ j, m + 1 < j → j < n → (a (j - 1)).1 ≤ (a j).1) ∧
  (∀ i j, i ≤ m → m < j → j < n → (a i).1 ≤ (a j).1)

/-- **The first `n` records of `a` are in key order.** -/
def SortedBelow (a : Arr) (n : Nat) : Prop := ∀ j, 0 < j → j < n → (a (j - 1)).1 ≤ (a j).1

/-- One step of the sort-down keeps its invariant. -/
theorem sortInv_step {a : Arr} {m n : Nat} (h : SortInv a (m + 1) n) :
    SortInv (siftL (swapA a 0 (m + 1)) 0 (m + 1)) m n := by
  obtain ⟨hh, ht, hs⟩ := h
  have hfr : ∀ k, m + 1 ≤ k → siftL (swapA a 0 (m + 1)) 0 (m + 1) k = swapA a 0 (m + 1) k :=
    fun _ hk => siftL_frame _ 0 hk
  have hroot := heap_root_max hh
  refine ⟨?_, ?_, ?_⟩
  · apply siftL_heap _ 0 (Nat.le_refl _)
    refine ⟨?_, ?_⟩
    · intro p c _ hp0 he hc
      have : p < c := by unfold Edge at he; omega
      rw [swapA_other a hp0 (by omega), swapA_other a (by omega) (by omega)]
      exact hh p c (Nat.zero_le _) he (by omega)
    · intro p c _ hp; unfold Edge at hp; omega
  · intro j hj hjn
    rw [hfr j (by omega)]
    by_cases hj2 : j = m + 2
    · subst hj2
      rw [show m + 2 - 1 = m + 1 by omega, hfr _ (Nat.le_refl _), swapA_right,
        swapA_other a (by omega) (by omega)]
      exact hs 0 (m + 2) (Nat.zero_le _) (by omega) hjn
    · rw [hfr (j - 1) (by omega), swapA_other a (by omega) (by omega),
        swapA_other a (by omega) (by omega)]
      exact ht j (by omega) hjn
  · intro i j hi hj hjn
    have hw : Within (m + 1) (fun r => r.1 ≤ (siftL (swapA a 0 (m + 1)) 0 (m + 1) j).1)
        (swapA a 0 (m + 1)) := by
      intro x hx
      by_cases hjm : j = m + 1
      · subst hjm
        rw [hfr _ (Nat.le_refl _), swapA_right]
        by_cases hx0 : x = 0
        · subst hx0; rw [swapA_left]; exact hroot _ (by omega)
        · rw [swapA_other a hx0 (by omega)]; exact hroot _ (by omega)
      · rw [hfr j (by omega), swapA_other a (k := j) (by omega) (by omega)]
        by_cases hx0 : x = 0
        · subst hx0; rw [swapA_left]; exact hs _ _ (Nat.le_refl _) (by omega) hjn
        · rw [swapA_other a hx0 (by omega)]; exact hs _ _ (by omega) (by omega) hjn
    exact siftL_within 0 (Nat.le_refl _) hw i (by omega)

/-- **The sort-down from `m` sorts the first `n` records**, given its
invariant. -/
theorem downL_sorted {n : Nat} : ∀ (a : Arr) (m : Nat), SortInv a m n → SortedBelow (downL a m) n
  | a, 0, h => by
    intro j hj hjn
    by_cases hj1 : j = 1
    · subst hj1; exact h.2.2 0 1 (Nat.le_refl _) (by omega) hjn
    · exact h.2.1 j (by omega) hjn
  | a, m + 1, h => downL_sorted _ m (sortInv_step h)

/-- **The heap sort sorts the first `n` records by key.** -/
theorem heapsortL_sortedBelow (n : Nat) (a : Arr) : SortedBelow (heapsortL n a) n := by
  rcases n with _ | n
  · intro j _ hj; omega
  · unfold heapsortL
    apply downL_sorted
    refine ⟨?_, fun j hj hjn => by omega, fun i j _ hj hjn => by omega⟩
    rw [show n + 1 - 1 + 1 = n + 1 by omega]
    exact buildL_half_heap _ a

/-- **The heap sort sorts the first `n` records by key**: each key is at
least the one before. -/
theorem heapsortL_sorted (n : Nat) (a : Arr) :
    ∀ j, 0 < j → j < n → (heapsortL n a (j - 1)).1 ≤ (heapsortL n a j).1 :=
  heapsortL_sortedBelow n a

/-!
## The facts about the output

The facts the proofs of the heapsort statements use, from the general
properties of the heap sort above, with no evaluation of the 5000
records.

* The records: every key of `initL` is below 1000 and its serial is its
  index (`initL_key_lt`, `initL_serial`), so the serials of the first `n`
  sum to `n (n - 1) / 2` (`two_mul_serialsUpTo_initL`).
* The sorted records (`sorted`): the keys are in order (`sorted_le`), below
  1000 (`sorted_key_lt`), and the serials below 5000 (`sorted_serial_lt`).
  The heap sort only exchanges records, so the serial sum is that of
  `initL`, `5000 * 4999 / 2 = 12497500` (`serialSum_eq`); the partial
  sums are at most `5000 i` (`sorted_serialsUpTo_le`) and the
  fingerprint is below `2 ^ 32` (`fpUpTo_lt`, `fingerprint_lt`).
* The text: line 0 (`line0`) has exactly one newline, at its end
  (`line0_eq`), since a decimal text has none
  (`Common.newline_not_mem_decimal`). So line 1 of `output` is the serial
  sum, a space and the fingerprint (`output_line1`), and its word 0 is
  `12497500` (`output_word`), since a decimal text has no space
  (`Common.space_not_mem_decimal`). Every character of `output` is a byte
  (`output_bytes`).
-/

open TrackerTheorems.Common TrackerTheorems.Text

/-! ### The records -/

theorem initL_key_lt (i : Nat) : (initL i).1 < 1000 := Nat.mod_lt _ (by decide)

theorem initL_serial (i : Nat) : (initL i).2 = i := rfl

/-- **The serials of the first `n` records of `initL` sum to
`n (n - 1) / 2`.** -/
theorem two_mul_serialsUpTo_initL : ∀ n, 2 * serialsUpTo initL n = n * (n - 1)
  | 0 => rfl
  | n + 1 => by
    rw [serialsUpTo, initL_serial, Nat.mul_add, two_mul_serialsUpTo_initL n]
    rcases n with _ | n
    · rfl
    · simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-! ### The sorted records -/

/-- **The sorted keys are in order.** -/
theorem sorted_le : ∀ j, 0 < j → j < 5000 → (sorted (j - 1)).1 ≤ (sorted j).1 :=
  heapsortL_sorted nRec initL

/-- **The sorted records' keys are below 1000 and their serials below
5000.** -/
theorem sorted_within : Within nRec (fun r => r.1 < 1000 ∧ r.2 < 5000) sorted :=
  heapsortL_within fun j hj => ⟨initL_key_lt j, hj⟩

theorem sorted_key_lt : ∀ j < 5000, (sorted j).1 < 1000 := fun j hj => (sorted_within j hj).1

theorem sorted_serial_lt : ∀ j < 5000, (sorted j).2 < 5000 := fun j hj => (sorted_within j hj).2

/-- The serials of the first `i` sorted records sum to at most `5000 i`. -/
theorem sorted_serialsUpTo_le : ∀ i, i ≤ 5000 → serialsUpTo sorted i ≤ 5000 * i
  | 0, _ => Nat.zero_le _
  | i + 1, h => by
    have := sorted_serialsUpTo_le i (by omega)
    have := sorted_serial_lt i (by omega)
    rw [serialsUpTo]; omega

/-- **The serial sum is `0 + 1 + ... + 4999 = 12497500`**: the heap sort
keeps the serials. -/
theorem serialSum_eq : serialSum = 12497500 := by
  have h : 2 * serialsUpTo initL 5000 = 5000 * (5000 - 1) := two_mul_serialsUpTo_initL 5000
  unfold serialSum sorted
  rw [heapsortL_serialsUpTo]
  show serialsUpTo initL 5000 = 12497500
  omega

theorem serialSum_lt : serialSum < 2 ^ 64 := by rw [serialSum_eq]; decide

/-- Every fingerprint is below `2 ^ 32` (`fpStep` is a remainder). -/
theorem fpUpTo_lt (a : Arr) : ∀ i, fpUpTo a i < 2 ^ 32
  | 0 => Nat.two_pow_pos 32
  | _ + 1 => Nat.mod_lt _ (by decide)

theorem fingerprint_lt : fingerprint < 2 ^ 32 := fpUpTo_lt _ _

/-! ### The text -/

theorem newline_not_mem_pieces : ∀ k, k ≤ 9 → '\n' ∉ pieces k
  | 0, _ => by simp [pieces]
  | k + 1, hk => by
    rw [pieces_succ, piece]
    simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨newline_not_mem_pieces k (by omega), newline_not_mem_decimal _, ?_⟩
    split
    · omega
    · decide

/-- **Line 0 is text with no newline, then a newline.** -/
theorem line0_eq : ∃ P, '\n' ∉ P ∧ line0 = P ++ ['\n'] := by
  refine ⟨pieces 9 ++ decimal (sorted (9 * 500)).1, ?_, ?_⟩
  · simp only [List.mem_append, not_or]
    exact ⟨newline_not_mem_pieces 9 (Nat.le_refl _), newline_not_mem_decimal _⟩
  · rw [line0, pieces_succ, piece, List.append_assoc]
    rfl

/-- The characters of line 1 before its newline: the serial sum, a space,
and the fingerprint. -/
def line1Text : List Char := decimal serialSum ++ ' ' :: decimal fingerprint

theorem newline_not_mem_line1Text : '\n' ∉ line1Text := by
  simp only [line1Text, List.mem_append, List.mem_cons, not_or]
  exact ⟨newline_not_mem_decimal _, by decide, newline_not_mem_decimal _⟩

theorem append_space_append_nl (D E : List Char) : D ++ [' '] ++ E ++ ['\n'] = (D ++ ' ' :: E) ++ ['\n'] := by
  simp

/-- Line 1 is `line1Text` and a newline (proved for any texts in place of
the serial sum's and the fingerprint's, so nothing evaluates them). -/
theorem line1_eq : line1 = line1Text ++ ['\n'] := append_space_append_nl _ _

/-- **Line 1 of `output`** is the serial sum, a space, and the
fingerprint. -/
theorem output_line1 : Piece '\n' 1 (String.ofList line1Text) output := by
  obtain ⟨P, hP, h0⟩ := line0_eq
  unfold Piece
  rw [String.toList_ofList, output, h0, line1_eq, List.append_assoc, List.singleton_append,
    List.splitOn_append_cons_self_of_not_mem hP,
    List.splitOn_append_cons_self_of_not_mem newline_not_mem_line1Text]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- Word 0 of line 1 of `output` is `12497500`: the serial sum. -/
theorem output_wordL : Word '\n' 1 ' ' 0 "12497500" output := by
  refine ⟨_, output_line1, ?_⟩
  unfold Piece
  rw [String.toList_ofList, line1Text, List.splitOn_append_cons_self_of_not_mem (space_not_mem_decimal _),
    serialSum_eq]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  decide

theorem bytes_char {c : Char} (h : c.toNat < 256) : Bytes [c] := by
  intro ch hc; simp only [List.mem_singleton] at hc; subst hc; exact h

/-- `output`'s characters are bytes. -/
theorem output_bytesL : Bytes output := by
  have hp : ∀ k, Bytes (pieces k) := by
    intro k
    induction k with
    | zero => intro ch h; simp [pieces] at h
    | succ k ih =>
      rw [pieces_succ]
      exact Bytes.append ih (Bytes.append (decimal_bytes _) (bytes_char (by split <;> decide)))
  exact Bytes.append (hp 10)
    (Bytes.append (Bytes.append (Bytes.append (decimal_bytes _) (bytes_char (by decide))) (decimal_bytes _))
      (bytes_char (by decide)))

/-- **Word 0 of line 1 of `outputS` is `12497500`**: the serial sum. -/
theorem output_word : Common.Word '\n' 1 ' ' 0 "12497500" outputS.toList := by
  rw [outputS_toList]; exact output_wordL

/-- **`outputS`'s characters are bytes.** -/
theorem output_bytes : Text.Bytes outputS.toList := by
  rw [outputS_toList]; exact output_bytesL

end TrackerTheorems.Heapsort
