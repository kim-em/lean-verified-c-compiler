/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Model
import TrackerTheorems.Text
import TrackerTheorems.Math.Decimal

/-!
# roman: the fact about the model

Line 57 of `output` is `MMMCMXCIX`, the numeral of 3999
(`output_piece57`), and `output`'s characters are bytes
(`output_bytes`; those of each numeral, `numeral_bytes`, which `main`'s
proof also uses). The proof of the line evaluates only the lines of the
shown numbers (`lines_3998`, `output_cons`), not the checksum. The
module imports only the model, `TrackerTheorems/Text.lean` and
`TrackerTheorems/Math/Decimal.lean` (docs/design/TRACKER-THEOREMS.md,
section 10.1).
-/

namespace TrackerTheorems.Roman

open TrackerTheorems.Common TrackerTheorems.Text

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
theorem output_piece57 : Piece '\n' 57 "MMMCMXCIX" outputS.toList := by
  obtain ⟨P, rest, h, hl⟩ := output_cons
  have hn : '\n' ∉ numeral 3999 := by decide
  unfold Piece
  rw [outputS_toList, h, List.splitOn_append_cons_self, List.splitOn_append_cons_self_of_not_mem hn,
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
theorem output_bytes : Bytes outputS.toList :=
  outputS_toList ▸ bytes_append (lines_bytes _) (bytes_append (decimal_bytes _) (by intro ch h; simp at h; subst h; decide))

end TrackerTheorems.Roman
