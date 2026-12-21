/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Decimal

/-!
# roman: the output the program is meant to write

The specification of `roman.c` in Lean, with no reference to how the C
code computes it. `letter i` is the `i`th character of `"IVXLCDM"`.
`digitText p d` is the text `roman` writes for the digit `d` (below 10)
at the place whose unit letter is `letter p` (`p` = 6, 4, 2, 0 for the
thousands, hundreds, tens and units): `letter p` and `letter (p + 2)`
for 9, `letter p` and `letter (p + 1)` for 4, otherwise `letter (p + 1)`
for a digit of at least 5, then `letter p` once for each unit of the
rest. `numeral n`, for `n < 10000`, is the four places' texts, the
digits of `n` most significant first (`digitOf n j`, the `j`th from the
thousands). `line n` is the text `main` passes to `putchar` for `n`:
the numeral and a newline when it is shown (`shown n`: `n ≤ 50`, a
multiple of 500 or 3999), nothing otherwise; `output` is the lines of 1
to 3999 and the checksum (`checksum`: the characters' codes folded by
`s ↦ (s * 31 + c) % 2 ^ 32`, C17 6.2.5p9 on the 64-bit `unsigned long`,
reduced by the mask) in decimal and a newline.

The statements state one fact about it, its line 57
(`output_piece57`: `MMMCMXCIX`, the numeral of 3999). Its proof
evaluates only the lines of the shown numbers (`lines_split`), not the
checksum.
-/

namespace TrackerTheorems.Roman

open TrackerTheorems.Common

/-- The numeral letters, `"IVXLCDM"`. -/
def letters : List Char := ['I', 'V', 'X', 'L', 'C', 'D', 'M']

/-- The `i`th letter (a space past the last, unused). -/
def letter (i : Nat) : Char := letters.getD i ' '

/-- **The text of the digit `d` at the place of `letter p`** (module
documentation). -/
def digitText (p d : Nat) : List Char :=
  if d = 9 then [letter p, letter (p + 2)]
  else if d = 4 then [letter p, letter (p + 1)]
  else if 5 ≤ d then letter (p + 1) :: List.replicate (d - 5) (letter p)
  else List.replicate d (letter p)

/-- The `j`th decimal digit of `n` from the thousands (`j < 4`). -/
def digitOf (n j : Nat) : Nat := n % 10 ^ (4 - j) / 10 ^ (3 - j)

/-- The text of the first `j` places of `n`. -/
def placesText (n : Nat) : Nat → List Char
  | 0 => []
  | j + 1 => placesText n j ++ digitText (6 - 2 * j) (digitOf n j)

/-- **The numeral of `n`** (module documentation). -/
def numeral (n : Nat) : List Char := placesText n 4

/-- Whether `main` shows `n`. -/
def shown (n : Nat) : Bool := n ≤ 50 || n % 500 == 0 || n == 3999

/-- The text `main` writes for `n`. -/
def line (n : Nat) : List Char := if shown n then numeral n ++ ['\n'] else []

/-- The text of the numbers `1` to `k`. -/
def lines : Nat → List Char
  | 0 => []
  | k + 1 => lines k ++ line (k + 1)

/-- The checksum's step for one character. -/
def ckStep (s : Nat) (c : Char) : Nat := (s * 31 + c.toNat) % 2 ^ 32

/-- The checksum after the numerals of `1` to `k`. -/
def checksum : Nat → Nat
  | 0 => 0
  | k + 1 => (numeral (k + 1)).foldl ckStep (checksum k)

/-- **The output the program is meant to write** (module documentation). -/
def output : List Char := lines 3999 ++ (decimal (checksum 3999) ++ ['\n'])

/-- A number that is not shown has no line. -/
theorem line_of_not_shown {n : Nat} (h : shown n = false) : line n = [] := by simp [line, h]

/-- The lines from `a + 1` to `a + k` are none when no number among them is shown. -/
theorem lines_add_none (a : Nat) : ∀ k, (∀ i < k, shown (a + i + 1) = false) → lines (a + k) = lines a
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, lines, lines_add_none a k (fun i hi => h i (by omega)),
      line_of_not_shown (h k (by omega)), List.append_nil]

theorem shown_false {n : Nat} (h₁ : 50 < n) (h₂ : n % 500 ≠ 0) (h₃ : n ≠ 3999) : shown n = false := by
  simp [shown]; omega

/-- The lines of 1 to 3998 are those of 1 to 50 and of the multiples of
500 up to 3500. -/
theorem lines_3998 : lines 3998 = lines 50 ++ (line 500 ++ line 1000 ++ line 1500 ++ line 2000 ++ line 2500 ++
    line 3000 ++ line 3500) := by
  have step : ∀ a, a % 500 = 0 → 0 < a → a ≤ 3000 → lines (a + 499) = lines a := fun a ha ha' ha'' =>
    lines_add_none a 499 fun i hi => shown_false (by omega) (by omega) (by omega)
  have h50 : lines 499 = lines 50 :=
    lines_add_none 50 449 fun i hi => shown_false (by omega) (by omega) (by omega)
  have hl : ∀ a, lines (a + 1) = lines a ++ line (a + 1) := fun _ => rfl
  rw [show 3998 = 3500 + 498 from rfl,
    lines_add_none 3500 498 fun i hi => shown_false (by omega) (by omega) (by omega)]
  rw [show 3500 = 3499 + 1 from rfl, hl, show 3499 = 3000 + 499 from rfl, step 3000 rfl (by decide) (by decide),
    show 3000 = 2999 + 1 from rfl, hl, show 2999 = 2500 + 499 from rfl, step 2500 rfl (by decide) (by decide),
    show 2500 = 2499 + 1 from rfl, hl, show 2499 = 2000 + 499 from rfl, step 2000 rfl (by decide) (by decide),
    show 2000 = 1999 + 1 from rfl, hl, show 1999 = 1500 + 499 from rfl, step 1500 rfl (by decide) (by decide),
    show 1500 = 1499 + 1 from rfl, hl, show 1499 = 1000 + 499 from rfl, step 1000 rfl (by decide) (by decide),
    show 1000 = 999 + 1 from rfl, hl, show 999 = 500 + 499 from rfl, step 500 rfl (by decide) (by decide),
    show 500 = 499 + 1 from rfl, hl, h50]
  simp only [List.append_assoc]

/-- `output` is the 57 lines before 3999's (`P`, without the newline
ending the last), a newline, 3999's numeral, a newline, and the rest. -/
theorem output_cons : ∃ P rest, output = P ++ '\n' :: (numeral 3999 ++ '\n' :: rest) ∧ (P.splitOn '\n').length = 57 := by
  have hP : lines 3998 = (lines 3998).dropLast ++ ['\n'] := by rw [lines_3998]; decide +kernel
  refine ⟨(lines 3998).dropLast, decimal (checksum 3999) ++ ['\n'], ?_, by rw [lines_3998]; decide +kernel⟩
  have h : line 3999 = numeral 3999 ++ ['\n'] := rfl
  unfold output
  rw [show (3999 : Nat) = 3998 + 1 from rfl, lines, h]
  generalize (lines 3998).dropLast = D at hP ⊢
  rw [hP]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Line 57 of `output`** is `MMMCMXCIX`: the numeral of 3999. -/
theorem output_piece57 : Piece '\n' 57 "MMMCMXCIX" output := by
  obtain ⟨P, rest, h, hl⟩ := output_cons
  have hn : '\n' ∉ numeral 3999 := by decide
  unfold Piece
  rw [h, List.splitOn_append_cons_self, List.splitOn_append_cons_self_of_not_mem hn,
    List.getElem?_append_right (by omega), hl]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
  decide

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem letter_bytes (i : Nat) : (letter i).toNat < 256 := by
  unfold letter letters
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> decide

theorem digitText_bytes (p d : Nat) : Bytes (digitText p d) := by
  have hr : ∀ (n i : Nat), Bytes (List.replicate n (letter i)) := by
    intro n i ch h; rw [(List.mem_replicate.1 h).2]; exact letter_bytes _
  intro ch h
  unfold digitText at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact letter_bytes _
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact letter_bytes _
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact letter_bytes _
        · exact hr _ _ ch h
      · exact hr _ _ ch h

theorem numeral_bytes (n : Nat) : Bytes (numeral n) := by
  have : ∀ j, Bytes (placesText n j) := by
    intro j
    induction j with
    | zero => intro ch h; simp [placesText] at h
    | succ j ih => exact bytes_append ih (digitText_bytes _ _)
  exact this 4

theorem lines_bytes (k : Nat) : Bytes (lines k) := by
  induction k with
  | zero => intro ch h; simp [lines] at h
  | succ k ih =>
    refine bytes_append ih ?_
    unfold line; split
    · exact bytes_append (numeral_bytes _) (by intro ch h; simp at h; subst h; decide)
    · intro ch h; simp at h

/-- `output`'s characters are bytes. -/
theorem output_bytes : Bytes output :=
  bytes_append (lines_bytes _) (bytes_append (decimal_bytes _) (by intro ch h; simp at h; subst h; decide))

end TrackerTheorems.Roman
