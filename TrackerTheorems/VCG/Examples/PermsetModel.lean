/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FirstBitFacts

/-!
# The model of nautil.c's `permset`

`permset(set1, set2, m, perm)` writes into `set2` the `m` words of the set
`{perm[i] | i ∈ set1}`. The model is pure: sets as lists of 64-bit words
(`sMem`, nauty's bit order, `wBit`), the image (`imgMem`), and its words
(`permsetModel`, by `bitsOf`). `model_mem` says the model's set is the
image. The rest are the facts the proof's loop invariants use: the image of
the elements marked so far (`imgUpTo`, `Img`), the marks of the loops
(`done`), and the step of `TAKEBIT` (`done_take`).
-/

namespace VerifiedCC.Logic.VCG.Examples
open VerifiedCC.Logic.VCG

/-! ### The model -/

/-- Position `k` of a 64-bit word, in nauty's order (`bit[k]`, of value
`2 ^ (63 - k)`). -/
def wBit (x k : Nat) : Bool := x.testBit (63 - k)

/-- `bit[k]`, the word of position `k` alone. -/
def bitN (k : Nat) : Nat := 2 ^ (63 - k)

theorem bitN_lt (k : Nat) : bitN k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)

attribute [c_bound] bitN_lt

/-- Element `v` of the set whose words are `ws` (nauty's `ISELEMENT`). -/
def sMem (ws : List Nat) (v : Nat) : Bool := wBit (ws.getD (v / 64) 0) (v % 64)

/-- `v` is `perm[i]` for an element `i < n` of `ws`'s set with `D i`. -/
def imgUpTo (n : Nat) (ws ps : List Nat) (D : Nat → Bool) (v : Nat) : Bool :=
  (List.range n).any fun i => D i && sMem ws i && ps.getD i 0 == v

/-- `v ∈ {perm[i] | i ∈ set1}`, `i < n`. -/
abbrev imgMem (n : Nat) (ws ps : List Nat) (v : Nat) : Bool := imgUpTo n ws ps (fun _ => true) v

/-- The number of `t` bits whose bit `i` is `g i`. -/
def bitsOf (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => bitsOf g t + if g t then 2 ^ t else 0

/-- **The model of `permset`**: the `mw` words of the set
`{perm[i] | i ∈ set1}`, `set1`'s words `ws`, `perm`'s entries `ps`, its
first `n`. -/
def permsetModel (n mw : Nat) (ws ps : List Nat) : List Nat :=
  (List.range mw).map fun j => bitsOf (fun i => imgMem n ws ps (64 * j + (63 - i))) 64

/-! ### The model's facts -/

theorem bitsOf_lt (g : Nat → Bool) : ∀ t, bitsOf g t < 2 ^ t
  | 0 => by simp [bitsOf]
  | t + 1 => by
    have := bitsOf_lt g t
    simp only [bitsOf, Nat.pow_succ]; split <;> omega

theorem testBit_bitsOf (g : Nat → Bool) : ∀ t i, (bitsOf g t).testBit i = (decide (i < t) && g i)
  | 0, i => by simp [bitsOf]
  | t + 1, i => by
    have hlt := bitsOf_lt g t
    have e : bitsOf g (t + 1) = 2 ^ t * (if g t then 1 else 0) + bitsOf g t := by
      simp only [bitsOf]; split <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, testBit_bitsOf g t i]
    by_cases h : i < t
    · simp [h, Nat.lt_succ_of_lt h]
    · by_cases h' : i = t
      · subst h'; cases g i <;> simp
      · have h1 : 1 < 2 ^ (i - t) := Nat.one_lt_two_pow (by omega)
        have h2 : ¬ i < t + 1 := by omega
        split
        · simp [h, h2, Nat.testBit_lt_two_pow h1]
        · simp only [h2, decide_false, Bool.false_and]
          split
          · exact Nat.testBit_lt_two_pow h1
          · exact Nat.zero_testBit _

theorem sMem_any {ws : List Nat} {i : Nat} (h : sMem ws i = true) : i / 64 < ws.length := by
  unfold sMem at h
  refine Nat.lt_of_not_le fun hc => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at h
  simp [wBit] at h

/-- The positions of a word of the model. -/
theorem model_bit {n mw : Nat} {ws ps : List Nat} {j : Nat} (hj : j < mw) {k : Nat} (hk : k < 64) :
    wBit ((permsetModel n mw ws ps).getD j 0) k = imgMem n ws ps (64 * j + k) := by
  simp only [permsetModel, wBit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some, testBit_bitsOf]
  have : 63 - (63 - k) = k := by omega
  simp [this, show 63 - k < 64 by omega]

theorem model_length (n mw : Nat) (ws ps : List Nat) : (permsetModel n mw ws ps).length = mw := by
  simp [permsetModel]

theorem model_lt (n mw : Nat) (ws ps : List Nat) : ∀ c ∈ permsetModel n mw ws ps, c < 2 ^ 64 := by
  intro c hc; simp only [permsetModel, List.mem_map] at hc
  obtain ⟨_, -, rfl⟩ := hc; exact bitsOf_lt _ 64

/-- **The model is the image**: `v` is an element of the model's set iff
it is `perm[i]` for an element `i < n` of `set1`'s. -/
theorem model_mem {n mw : Nat} {ws ps : List Nat} {v : Nat} (hv : v < 64 * mw) :
    sMem (permsetModel n mw ws ps) v = true ↔ ∃ i < n, sMem ws i = true ∧ ps.getD i 0 = v := by
  rw [show sMem (permsetModel n mw ws ps) v = wBit ((permsetModel n mw ws ps).getD (v / 64) 0) (v % 64) from rfl,
    model_bit (by omega) (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
  simp only [imgUpTo, List.any_eq_true, List.mem_range, Bool.and_true, Bool.true_and, beq_iff_eq, Bool.and_eq_true]

/-! ### Invariant facts -/

/-- The words `cs` hold the image of the elements `D` marks. -/
def Img (n : Nat) (ws ps : List Nat) (D : Nat → Bool) (cs : List Nat) : Prop :=
  (∀ c ∈ cs, c < 2 ^ 64) ∧ ∀ v, v < 64 * cs.length → sMem cs v = imgUpTo n ws ps D v

/-- **No element marked**: zero words hold the image. -/
theorem img_empty {n : Nat} {ws ps : List Nat} {D : Nat → Bool} (h : ∀ i, sMem ws i = true → D i = false)
    (mw : Nat) : Img n ws ps D (List.replicate mw 0) := by
  refine ⟨by simp, fun v _ => ?_⟩
  have e1 : sMem (List.replicate mw 0) v = false := by
    unfold sMem wBit
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
  rw [e1]; symm
  unfold imgUpTo
  rw [List.any_eq_false]
  intro i _
  by_cases hs : sMem ws i = true
  · simp [h i hs]
  · simp at hs; simp [hs]

/-- A word list's entries, below a bound, by `getD`. -/
theorem getD_lt {ws : List Nat} {B : Nat} (h : ∀ x ∈ ws, x < B) (hB : 0 < B) (i : Nat) : ws.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? e)

/-- The elements `D` marks matter only among `set1`'s. -/
theorem imgUpTo_congr {n : Nat} {ws ps : List Nat} {D D' : Nat → Bool} (h : ∀ i, sMem ws i = true → D i = D' i)
    (v : Nat) : imgUpTo n ws ps D v = imgUpTo n ws ps D' v := by
  unfold imgUpTo
  congr 1; funext i
  by_cases hs : sMem ws i = true
  · rw [h i hs]
  · simp at hs; simp [hs]

/-- `Img` with the marks changed off `set1`'s elements. -/
theorem img_congr {n : Nat} {ws ps cs : List Nat} {D D' : Nat → Bool} (h : ∀ i, sMem ws i = true → D i = D' i)
    (hi : Img n ws ps D cs) : Img n ws ps D' cs :=
  ⟨hi.1, fun v hv => (hi.2 v hv).trans (imgUpTo_congr h v)⟩

/-- One more element marked. -/
theorem imgUpTo_mark {n : Nat} {ws ps : List Nat} {D : Nat → Bool} {i₀ : Nat} (hi : i₀ < n) (hs : sMem ws i₀ = true)
    (v : Nat) : imgUpTo n ws ps (fun i => D i || i == i₀) v = (imgUpTo n ws ps D v || ps.getD i₀ 0 == v) := by
  unfold imgUpTo
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi', ⟨⟨hD | rfl, hs'⟩, he⟩⟩
    · exact .inl ⟨i, hi', ⟨hD, hs'⟩, he⟩
    · exact .inr he
  · rintro (⟨i, hi', ⟨hD, hs'⟩, he⟩ | he)
    · exact ⟨i, hi', ⟨.inl hD, hs'⟩, he⟩
    · exact ⟨i₀, hi, ⟨.inr rfl, hs⟩, he⟩

/-- **A word with one more position**, `cs[j] | bit[k]`. -/
theorem sMem_or {cs : List Nat} {j k : Nat} (hj : j < cs.length) (hk : k < 64) (v : Nat) :
    sMem (cs.set j (cs[j] ||| bitN k)) v = (sMem cs v || v == 64 * j + k) := by
  unfold sMem
  by_cases e : v / 64 = j
  · subst e
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hj, Option.getD_some,
      List.getElem?_eq_getElem hj, wBit, bitN, Nat.testBit_or, Nat.testBit_two_pow]
    have hv := Nat.div_add_mod v 64
    have hm := Nat.mod_lt v (show 64 > 0 by omega)
    by_cases e2 : v % 64 = k
    · subst e2; simp; omega
    · have : (63 - k = 63 - v % 64) = False := by simp; omega
      simp [this]; omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD]
    have : (v == 64 * j + k) = false := by simp; omega
    rw [this, Bool.or_false]

/-- The marks of the outer loop at word `w` with the word's rest `x`. -/
def done (w x i : Nat) : Bool := decide (i / 64 < w) || (i / 64 == w && !wBit x (i % 64))

/-- At the start of word `w`, the marks are the words before it. -/
theorem done_start {ws : List Nat} (w : Nat) (i : Nat) (hs : sMem ws i = true) :
    done w (ws.getD w 0) i = decide (i / 64 < w) := by
  unfold done
  by_cases e : i / 64 = w
  · subst e; unfold sMem at hs; rw [hs]; simp
  · have e' : (i / 64 == w) = false := by simp [e]
    simp [e']

/-- At its end, the words up to it. -/
theorem done_end (w i : Nat) : done w 0 i = decide (i / 64 < w + 1) := by
  unfold done
  by_cases e : i / 64 = w
  · subst e; simp [wBit]
  · have e' : (i / 64 == w) = false := by simp [e]
    have : decide (i / 64 < w) = decide (i / 64 < w + 1) := by
      apply Bool.eq_iff_iff.mpr; simp; omega
    simp [e', this]

/-- **`TAKEBIT`**: the position `fbN x` of the word's rest `x` taken. -/
theorem done_take {w x : Nat} (h0 : x ≠ 0) (hx : x < 2 ^ 64) (i : Nat) :
    done w (x ^^^ 2 ^ (63 - fbN x)) i = (done w x i || i == 64 * w + fbN x) := by
  obtain ⟨hb, -, -⟩ := xor_fb h0 hx
  have hl := (fbN_spec h0 hx).1
  have ht := (fbN_spec h0 hx).2
  unfold done wBit
  rw [hb]
  have hv := Nat.div_add_mod i 64
  have hm := Nat.mod_lt i (show 64 > 0 by omega)
  by_cases e : i / 64 = w
  · subst e
    by_cases e2 : i % 64 = fbN x
    · have h2 : (i == 64 * (i / 64) + fbN x) = true := by simp; omega
      simp [h2, e2]
    · have h1 : (63 - i % 64 != 63 - fbN x) = true := by simp; omega
      have h2 : (i == 64 * (i / 64) + fbN x) = false := by simp; omega
      simp [h1, h2]
  · have : (i == 64 * w + fbN x) = false := by simp; omega
    have e' : (i / 64 == w) = false := by simp [e]
    simp [e', this]

/-- **A pass of the inner loop**: the element `64 w + fbN x` taken from the
word's rest `x` and its image `p` added to the words, `cs[p / 64] |= bit[p % 64]`. -/
theorem img_step {n mw w x : Nat} {ws ps cs : List Nat} (himg : Img n ws ps (done w x) cs) (hl : cs.length = mw)
    (h0 : x ≠ 0) (hx : x < 2 ^ 64) (hsub : ∀ k, wBit x k = true → wBit (ws.getD w 0) k = true)
    (hlt : ∀ v, sMem ws v = true → v < n) (hpl : ∀ i < n, ps.getD i 0 < 64 * mw) :
    Img n ws ps (done w (x ^^^ 2 ^ (63 - fbN x)))
      (cs.set (ps.getD (64 * w + fbN x) 0 / 64)
        (cs.getD (ps.getD (64 * w + fbN x) 0 / 64) 0 ||| bitN (ps.getD (64 * w + fbN x) 0 % 64))) := by
  obtain ⟨hb64, ht⟩ := fbN_spec h0 hx
  have hs : sMem ws (64 * w + fbN x) = true := by
    unfold sMem
    rw [show (64 * w + fbN x) / 64 = w by omega, show (64 * w + fbN x) % 64 = fbN x by omega]
    exact hsub _ ht
  have hi := hlt _ hs
  have hp := hpl _ hi
  generalize hpd : ps.getD (64 * w + fbN x) 0 = p at hp
  have hj : p / 64 < cs.length := by rw [hl]; omega
  have hk : p % 64 < 64 := Nat.mod_lt _ (by omega)
  have hg : cs.getD (p / 64) 0 = cs[p / 64] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hg]
  refine ⟨fun c hc => ?_, fun v hv => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hc with hc | rfl
    · exact himg.1 c hc
    · exact Nat.or_lt_two_pow (himg.1 _ (List.getElem_mem hj)) (bitN_lt _)
  · rw [List.length_set] at hv
    rw [sMem_or hj hk, himg.2 v hv, Nat.div_add_mod]
    have e : imgUpTo n ws ps (done w (x ^^^ 2 ^ (63 - fbN x))) v =
        imgUpTo n ws ps (fun i => done w x i || i == 64 * w + fbN x) v := by
      unfold imgUpTo; congr 1; funext i; rw [done_take h0 hx]
    rw [e, imgUpTo_mark hi hs, hpd]
    congr 1
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩

/-- The word's rest after `TAKEBIT` has no position the rest before lacked. -/
theorem sub_step {x : Nat} {P : Nat → Prop} (h0 : x ≠ 0) (hx : x < 2 ^ 64) (hsub : ∀ k, wBit x k = true → P k) :
    ∀ k, wBit (x ^^^ 2 ^ (63 - fbN x)) k = true → P k := by
  intro k hk
  unfold wBit at hk
  rw [(xor_fb h0 hx).1] at hk
  simp only [Bool.and_eq_true] at hk
  exact hsub k hk.1

/-- At the end of the outer loop every element is marked. -/
theorem done_all {ws : List Nat} {mw : Nat} (hl : ws.length = mw) (i : Nat) (hs : sMem ws i = true) :
    decide (i / 64 < mw) = true := by
  have := sMem_any hs; simp; omega

/-- **The words are the model's**, once every element is marked. -/
theorem img_model {n mw : Nat} {ws ps cs : List Nat} (hl : cs.length = mw) (h : Img n ws ps (fun _ => true) cs) :
    cs = permsetModel n mw ws ps := by
  apply List.ext_getElem (by rw [hl, model_length])
  intro j h1 h2
  have hc := h.1 _ (List.getElem_mem h1)
  have hm := model_lt n mw ws ps _ (List.getElem_mem h2)
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · have e1 := h.2 (64 * j + (63 - i)) (by omega)
    have e2 := model_bit (n := n) (ws := ws) (ps := ps) (hl ▸ h1) (show 63 - i < 64 by omega)
    unfold sMem at e1
    have d : (64 * j + (63 - i)) / 64 = j := by omega
    have r : (64 * j + (63 - i)) % 64 = 63 - i := by omega
    rw [d, r] at e1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getElem?_eq_getElem h2, wBit] at e1 e2
    have : 63 - (63 - i) = i := by omega
    rw [this] at e1 e2
    rw [e1, e2]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))]

end VerifiedCC.Logic.VCG.Examples
