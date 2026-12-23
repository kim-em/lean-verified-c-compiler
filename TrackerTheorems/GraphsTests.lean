/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Graphs
/-! Fixtures for `Graphs.lean`'s encodings (untrusted). -/
namespace TrackerTheorems.GraphsTests
open TrackerTheorems.Graphs

/-- The path 0 - 1 - 2. -/
def p3 : Graph 3 where
  adj i j := (i.val + 1 == j.val) || (j.val + 1 == i.val)
  symm i j := by cases i; cases j; simp [Bool.or_comm]
  loopless i := by cases i; simp

-- Row 0 is {1}: bit 62, 0x4000000000000000; row 1 is {0, 2}: 0xa000000000000000;
-- row 2 is {1}. Each word is 8 bytes, low byte first.
example : p3.word ⟨0, by decide⟩ 0 = 0x4000000000000000#64 := by decide
example : p3.word ⟨1, by decide⟩ 0 = 0xa000000000000000#64 := by decide
example : p3.bytes = [0, 0, 0, 0, 0, 0, 0, 0x40, 0, 0, 0, 0, 0, 0, 0, 0xa0, 0, 0, 0, 0, 0, 0, 0, 0x40] := by
  decide
example : words 64 = 1 ∧ words 65 = 2 ∧ words 1 = 1 := by decide

/-- 65 vertices, one edge 0 - 64: the second word of row 0 is `0x8000000000000000`. -/
def e65 : Graph 65 where
  adj i j := (i.val == 0 && j.val == 64) || (i.val == 64 && j.val == 0)
  symm i j := by cases i; cases j; simp [Bool.or_comm, Bool.and_comm]
  loopless i := by cases i; simp; omega
example : e65.word ⟨0, by decide⟩ 1 = 0x8000000000000000#64 ∧ e65.word ⟨0, by decide⟩ 0 = 0#64 := by
  decide

end TrackerTheorems.GraphsTests
