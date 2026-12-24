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
example : words 64 = 1 ∧ words 65 = 2 ∧ words 1 = 1 ∧ words 128 = 2 ∧ words 129 = 3 := by decide

-- Byte order within a word and an `int`: every byte distinct.
example : le64 0x0807060504030201#64 = [1, 2, 3, 4, 5, 6, 7, 8] := by decide
example : le32 0x04030201#32 = [1, 2, 3, 4] := by decide

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def c3 : Perm 3 where
  fn i := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  inv i := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  inv_fn i := by revert i; decide
  fn_inv i := by revert i; decide

-- Relabelling's direction: vertex `i` of `p3.relabel c3` is vertex `c3 i` of `p3`, so
-- the middle vertex 1 of the path is vertex 0 of the result (relabelling by the
-- inverse would put it at 2).
example : (p3.relabel c3).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
    (p3.relabel c3).adj ⟨0, by decide⟩ ⟨2, by decide⟩ = true ∧
    (p3.relabel c3).adj ⟨1, by decide⟩ ⟨2, by decide⟩ = false := by decide

-- A labelling's bytes: `lab = [1, 2, 0]`, each a 4-byte `int`, low byte first.
example : c3.bytes = [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] := by decide

-- `Iso`: a graph is isomorphic to its relabelling; the edge on two vertices is not
-- isomorphic to the edgeless graph.
example : Iso p3 (p3.relabel c3) := ⟨c3, rfl⟩

/-- The edge on two vertices. -/
def k2 : Graph 2 where
  adj i j := i != j
  symm i j := by revert i j; decide
  loopless i := by revert i; decide

/-- The edgeless graph on two vertices. -/
def e2 : Graph 2 where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

example : ¬ Iso k2 e2 := by
  rintro ⟨σ, h⟩
  have h01 := congrFun (congrFun (congrArg Graph.adj h) ⟨0, by decide⟩) ⟨1, by decide⟩
  have hσ : σ.fn ⟨0, by decide⟩ = σ.fn ⟨1, by decide⟩ := by
    simpa [Graph.relabel, k2, e2] using h01
  have := congrArg σ.inv hσ
  rw [σ.inv_fn, σ.inv_fn] at this
  exact absurd this (by decide)

/-- 64 vertices, one edge 0 - 63: vertex 63 is bit 0 of row 0's word. -/
def e64 : Graph 64 where
  adj i j := (i.val == 0 && j.val == 63) || (i.val == 63 && j.val == 0)
  symm i j := by cases i; cases j; simp [Bool.or_comm, Bool.and_comm]
  loopless i := by cases i; simp; omega
example : e64.word ⟨0, by decide⟩ 0 = 0x1#64 := by decide

/-- 65 vertices, one edge 0 - 64: the second word of row 0 is `0x8000000000000000`. -/
def e65 : Graph 65 where
  adj i j := (i.val == 0 && j.val == 64) || (i.val == 64 && j.val == 0)
  symm i j := by cases i; cases j; simp [Bool.or_comm, Bool.and_comm]
  loopless i := by cases i; simp; omega
example : e65.word ⟨0, by decide⟩ 1 = 0x8000000000000000#64 ∧ e65.word ⟨0, by decide⟩ 0 = 0#64 := by
  decide
-- Its bytes: 65 rows of 2 words, row 0 first. Row 0 is word 0 (empty), then word 1
-- (vertex 64: its top bit, the word's last byte); row 64 is word 0 (vertex 0: its top
-- bit), then word 1 (empty).
example : e65.bytes.length = 8 * 65 * 2 := by decide +kernel
example : e65.bytes.take 16 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80] := by decide +kernel
example : (e65.bytes.drop (64 * 16)).take 16 = [0, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

end TrackerTheorems.GraphsTests
