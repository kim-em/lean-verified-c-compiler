/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.RvFacts
import TrackerTheorems.Revcast.Output

/-!
# What `main`'s first loop computes

`text`'s bytes at startup, read as `char`s, are `tx₀` (the codes of
`text`, then 0s). The first loop's pass `i` sees `text[i]` and, when it
is a space or the terminating null, reverses the word from `start` to
`i` (`revF`) and sets `start` to `i + 1`: `scanSt i` is the pair of
`start` and the bytes before pass `i`. The facts the proof of `main`
uses of it are evaluations on this instance (`decide`): `start ≤ i`,
each word reversed has at least 2 bytes, no pass but the last (30) sees
the null, and after the last pass the bytes are the codes of `reversed`
(`Output.lean`), then 0.
-/

namespace TrackerTheorems.Revcast

/-- `text`'s bytes at startup, read as `char`s. -/
def tx₀ (x : Nat) : Int := if x < 30 then ((text.getD x ' ').toNat : Int) else 0

/-- Whether a byte ends a word: a space or the null. -/
def isSep (c : Int) : Bool := c == 32 || c == 0

/-- **`start` and the bytes before pass `i`** of the first loop. -/
def scanSt : Nat → Nat × (Nat → Int)
  | 0 => (0, tx₀)
  | i + 1 =>
    match scanSt i with
    | (s, g) => if isSep (g i) then (i + 1, revF g s (i - s)) else (s, g)

/-- The codes of `reversed`, then 0. -/
def rvCodes (x : Nat) : Int := if x < 30 then ((reversed.getD x ' ').toNat : Int) else 0

theorem tx₀_chars : Chars tx₀ := by
  intro x
  unfold tx₀
  split
  · rename_i h
    have : ∀ y, y < 30 → ((text.getD y ' ').toNat : Int) < 128 := by decide
    have := this x h
    omega
  · decide

theorem scanSt_chars : ∀ i, Chars (scanSt i).2
  | 0 => tx₀_chars
  | i + 1 => by
    have ih := scanSt_chars i
    simp only [scanSt]
    split
    · exact revF_chars ih _ _
    · exact ih

theorem scanSt_start : ∀ i, i ≤ 30 → (scanSt i).1 ≤ i := by decide

/-- A word reversed at pass `i` has at least 2 bytes. -/
theorem scanSt_len : ∀ i, i ≤ 30 → isSep ((scanSt i).2 i) = true → 2 ≤ i - (scanSt i).1 := by decide

/-- No pass before the last sees the null. -/
theorem scanSt_nonNull : ∀ i, i < 30 → (scanSt (i + 1)).2 i ≠ 0 := by decide

/-- The last pass sees the null. -/
theorem scanSt_null : (scanSt 30).2 30 = 0 := by decide

theorem scanSt_sep30 : isSep ((scanSt 30).2 30) = true := by decide

/-- **After the last pass**, the bytes are the codes of `reversed`, then 0. -/
theorem scanSt_final : ∀ x, x < 31 → revF (scanSt 30).2 (scanSt 30).1 (30 - (scanSt 30).1) x = rvCodes x := by
  decide

theorem reversed_length : reversed.length = 30 := by decide

end TrackerTheorems.Revcast
