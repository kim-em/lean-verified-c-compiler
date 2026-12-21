/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Heap

/-!
# heapsort: the facts about the output

The facts the proofs of the heapsort statements use, from the general
properties of the heap sort (`Heap.lean`), with no evaluation of the 5000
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

namespace TrackerTheorems.Heapsort

open TrackerTheorems.Common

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

/-- **Word 0 of line 1 of `output` is `12497500`**: the serial sum. -/
theorem output_word : Word '\n' 1 ' ' 0 "12497500" output := by
  refine ⟨_, output_line1, ?_⟩
  unfold Piece
  rw [String.toList_ofList, line1Text, List.splitOn_append_cons_self_of_not_mem (space_not_mem_decimal _),
    serialSum_eq]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  decide

theorem bytes_append {a b : List Char} (ha : Bytes a) (hb : Bytes b) : Bytes (a ++ b) := by
  intro ch hch
  rcases List.mem_append.1 hch with h | h
  · exact ha ch h
  · exact hb ch h

theorem bytes_char {c : Char} (h : c.toNat < 256) : Bytes [c] := by
  intro ch hc; simp only [List.mem_singleton] at hc; subst hc; exact h

/-- **`output`'s characters are bytes.** -/
theorem output_bytes : Bytes output := by
  have hp : ∀ k, Bytes (pieces k) := by
    intro k
    induction k with
    | zero => intro ch h; simp [pieces] at h
    | succ k ih =>
      rw [pieces_succ]
      exact bytes_append ih (bytes_append (decimal_bytes _) (bytes_char (by split <;> decide)))
  exact bytes_append (hp 10)
    (bytes_append (bytes_append (bytes_append (decimal_bytes _) (bytes_char (by decide))) (decimal_bytes _))
      (bytes_char (by decide)))

end TrackerTheorems.Heapsort
