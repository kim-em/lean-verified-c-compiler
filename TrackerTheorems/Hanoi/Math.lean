/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Model
import TrackerTheorems.Text

/-!
# hanoi: the fact about the model

The first number of `output`, up to its first space, is `134217727`
(`output_first`): the number of moves for 27 discs is `2 ^ 27 - 1`
(`run_length`), and the decimal digits of a number (`digits`) include no
space. `output`'s characters are bytes (`output_bytes`). The module
imports only the model and `TrackerTheorems/Text.lean`
(docs/design/TRACKER-THEOREMS.md, section 10.1).
-/

namespace TrackerTheorems.Hanoi

/-! ### The number of moves -/

theorem length_moves : ∀ n s d v, (moves n s d v).length + 1 = 2 ^ n
  | 0, _, _, _ => rfl
  | n + 1, s, d, v => by
    have h₁ := length_moves n s v d
    have h₂ := length_moves n v d s
    simp only [moves, List.length_append, List.length_singleton, Nat.pow_succ]
    omega

theorem run_length : run.length = 2 ^ 27 - 1 := by
  have := length_moves 27 0 2 1
  show (moves 27 0 2 1).length = _
  omega

/-! ### Digits -/

/-- The decimal digits of `v`. -/
def digits (v : Nat) : List Char := (toString v).toList

theorem digits_eq (v : Nat) : digits v = Nat.toDigits 10 v := by
  simp [digits, toString, Nat.toList_repr]

/-- The decimal digits of a number include no space. -/
theorem space_not_mem_digits (n : Nat) : ' ' ∉ digits n := by
  rw [digits_eq]; intro h
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)

/-- The decimal digits of a number are bytes. -/
theorem digits_bytes (n : Nat) : Text.Bytes (digits n) := by
  intro c hc
  rw [digits_eq] at hc
  have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have : c.val ≤ '9'.val := h.2
  simp only [Char.toNat]
  have : c.val.toNat ≤ 57 := by simpa [UInt32.le_iff_toNat_le] using this
  omega

/-! ### The output -/

theorem toList_out (r : List (Nat × Nat)) :
    (toString r.length ++ " " ++ toString (r.foldl step 0) ++ "\n").toList =
      (digits r.length ++ [' ']) ++ (digits (r.foldl step 0) ++ ['\n']) := by
  simp [digits, String.toList_append]

/-- The output's characters: the number of moves, a space, the checksum,
a newline. -/
theorem output_toList :
    output.toList = (digits run.length ++ [' ']) ++ (digits (run.foldl step 0) ++ ['\n']) :=
  toList_out run

/-- **The first field of `output`**, up to its first space, is the
decimal representation of `run.length`, `2 ^ 27 - 1`: `134217727`. -/
theorem output_first : Text.Piece ' ' 0 "134217727" output.toList := by
  unfold Text.Piece
  rw [output_toList, run_length]
  generalize run.foldl step 0 = c
  rw [List.append_assoc, List.singleton_append, List.splitOn_append_cons_self_of_not_mem (space_not_mem_digits _)]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  rw [digits_eq]
  decide +kernel

/-- `output`'s characters are bytes (ASCII digits, a space and a newline). -/
theorem output_bytes : Text.Bytes output.toList := by
  rw [output_toList]
  generalize run.foldl step 0 = c
  generalize run.length = n
  intro ch hch
  simp only [List.mem_append, List.mem_singleton] at hch
  rcases hch with (h | rfl) | (h | rfl)
  · exact digits_bytes n ch h
  · decide
  · exact digits_bytes c ch h
  · decide

end TrackerTheorems.Hanoi
