/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# The representatives of linked ambiguities (`Mem.ambRep`)

`Mem.link` makes two distinct ambiguities with the same candidates follow
one recorded choice (`Mem.SameObj.ambLink`, issue #440). The choice an
identifier follows is its representative's (`Mem.choiceOf`); idempotence
(`RepIdem`) makes every representative a fixed point of `ambRep`, so a
class has one representative to record its choice under: the initial
memory gives that (`InitMem.ambRepId`), `link` keeps it (`link_repIdem`),
and `commit` leaves it as it was (`commit_ambRep`). Linking two
identifiers already linked changes nothing (`link_same`), and a link leaves
an identifier outside `j`'s class as it was (`link_other`); in
particular a fixed point outside `j`'s class keeps it (`link_fresh`;
`j` and every member of its class take `i`'s representative),
though a link into its class can add members to it. Idempotence alone does not say an identifier is
fresh: `ambRep 2 = 0`, with every other identifier its own
representative, is idempotent.
-/

namespace VerifiedCC.C.MemRep

open VerifiedCC.C

/-- Every representative is its own. -/
def RepIdem (m : Mem) : Prop := ∀ k, m.ambRep (m.ambRep k) = m.ambRep k

theorem repIdem_of_id {m : Mem} (h : ∀ k, m.ambRep k = k) : RepIdem m := fun k => by rw [h, h]

theorem link_ambRep (m : Mem) (i j k : Nat) :
    (m.link i j).ambRep k = if m.ambRep k = m.ambRep j then m.ambRep i else m.ambRep k := rfl

/-- `link` keeps every representative its own. -/
theorem link_repIdem {m : Mem} (h : RepIdem m) (i j : Nat) : RepIdem (m.link i j) := by
  intro k
  simp only [link_ambRep]
  by_cases hk : m.ambRep k = m.ambRep j
  · simp only [hk, ite_true, h i]
    split <;> rfl
  · simp only [hk, ite_false, h k]

/-- After `link i j`, `j` follows `i`'s representative. -/
theorem link_follows (m : Mem) (i j : Nat) : (m.link i j).ambRep j = m.ambRep i := by
  simp [link_ambRep]

/-- After `link i j`, `i` keeps its representative. -/
theorem link_keeps (m : Mem) (i j : Nat) : (m.link i j).ambRep i = m.ambRep i := by
  simp only [link_ambRep]; split <;> simp_all

/-- Linking two identifiers already linked changes nothing. -/
theorem link_same {m : Mem} {i j : Nat} (h : m.ambRep i = m.ambRep j) : m.link i j = m := by
  have : (fun k => if m.ambRep k = m.ambRep j then m.ambRep i else m.ambRep k) = m.ambRep := by
    funext k; split <;> simp_all
  cases m; simp only [Mem.link] at this ⊢; rw [this]

/-- A link leaves an identifier outside `j`'s class as it was. -/
theorem link_other {m : Mem} {i j k : Nat} (h : m.ambRep k ≠ m.ambRep j) :
    (m.link i j).ambRep k = m.ambRep k := by
  simp [link_ambRep, h]

/-- A link keeps the representative of an identifier `k` that is its own
representative and outside `j`'s class. (It does not keep `k`'s class a
singleton: `link k j` puts `j`'s class into it.) -/
theorem link_fresh {m : Mem} {i j k : Nat} (hk : m.ambRep k = k) (hj : m.ambRep j ≠ k) :
    (m.link i j).ambRep k = k := by
  rw [link_other (by rw [hk]; exact fun h => hj h.symm), hk]

/-- `commit` changes no representative. -/
theorem commit_ambRep (m : Mem) (p : Ptr) (second : Bool) : (m.commit p second).ambRep = m.ambRep := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

/-- `link` leaves the blocks as they were (it changes only `ambRep`). -/
theorem link_blocks (m : Mem) (i j : Nat) : (m.link i j).blocks = m.blocks := rfl

theorem link_ambChoice (m : Mem) (i j : Nat) : (m.link i j).ambChoice = m.ambChoice := rfl

/-- After `link i j` the two follow one choice: `i`'s. -/
theorem link_choiceOf (m : Mem) (i j : Nat) :
    (m.link i j).choiceOf j = m.choiceOf i ∧ (m.link i j).choiceOf i = m.choiceOf i := by
  simp only [Mem.choiceOf, link_ambChoice, link_follows, link_keeps, and_self]

end VerifiedCC.C.MemRep

namespace VerifiedCC.C.Mem

/-- A zero-length check's pick (`Mem.ZeroPick`) is the memory itself or
a commit of it, so it keeps the blocks. -/
theorem ZeroPick.memEq {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') :
    m' = m ∨ ∃ q c, m' = m.commit q c := by
  cases h with
  | blk => exact .inl rfl
  | both => exact .inl rfl
  | lo => exact .inr ⟨_, _, rfl⟩
  | hi => exact .inr ⟨_, _, rfl⟩

theorem ZeroPick.blocks {m m' : Mem} {ok p b} (h : ZeroPick m ok p b m') : m'.blocks = m.blocks := by
  rcases h.memEq with rfl | ⟨q, c, rfl⟩
  · rfl
  · unfold commit; split
    · split <;> rfl
    · rfl

end VerifiedCC.C.Mem
