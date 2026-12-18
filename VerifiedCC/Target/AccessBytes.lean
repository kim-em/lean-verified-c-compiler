/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Event

/-!
# The bytes of a step's accesses are determined (decision 50, PR C2a)

`Abi.liftAccesses` reconstructs the bytes of a step's data accesses from
the memories before and after it (docs/design/ABI-MATCH.md, section 2).
They are determined (`some`) for every step that ends in a successor
state and writes no byte twice, when every byte the step accesses is
mapped before and after it (`liftAccesses_isSome`). It is for the
emission proof of PR C2c, where a compiled instruction writes no byte
twice and its accesses are to mapped bytes.
-/

namespace VerifiedCC.Target.Abi

open VerifiedCC.Target (DataAccess)
open Kraken (AddressBound)

/-- The byte `x` lies in the span of the access `a`. -/
def InSpan (a : DataAccess) (x : Nat) : Prop := a.span.lower.val ≤ x ∧ x < a.span.upper.val

theorem writesAt_append (as bs : List DataAccess) (x : Nat) :
    writesAt (as ++ bs) x = writesAt as x + writesAt bs x := by
  simp [writesAt, List.filter_append]

/-- A write in `all` covering `x` counts. -/
theorem writesAt_pos {all : List DataAccess} {s : Std.Rco AddressBound} {x : Nat}
    (h : DataAccess.write s ∈ all) (hx : s.lower.val ≤ x ∧ x < s.upper.val) : 0 < writesAt all x := by
  unfold writesAt
  apply List.length_pos_of_mem (a := DataAccess.write s)
  rw [List.mem_filter]
  exact ⟨h, by simpa using hx⟩

theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self ..))
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (mapM_isSome f l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    simp [List.mapM_cons, hb, hbs]

/-- One access's bytes are determined, under the hypotheses of
`liftAccesses_isSome`, for accesses `before` that write each byte at
most as often as the step's accesses do (`writesAt before x ≤ writesAt
all x`, which a prefix of them gives). -/
theorem liftAccess_isSome {m m'' : DataMem} {all before : List DataAccess} {a : DataAccess}
    (hmem : a ∈ all) (hpre : ∀ x, writesAt before x ≤ writesAt all x)
    (htwice : ∀ x, writesAt all x ≤ 1)
    (hmap : ∀ x, InSpan a x → (X64.byte m x).isSome ∧ (X64.byte m'' x).isSome) :
    (liftAccess m (some m'') all before a).bytes.isSome := by
  have key : ∀ (w : Bool), (w = true → ∀ x, InSpan a x → 0 < writesAt all x) →
      ∀ i ∈ List.range (a.span.upper.val - a.span.lower.val),
        (accByte m (some m'') all before w (a.span.lower.val + i)).isSome := by
    intro w hw i hi
    have hx : InSpan a (a.span.lower.val + i) := by
      rw [List.mem_range] at hi; exact ⟨by omega, by omega⟩
    have hm := hmap _ hx
    unfold accByte
    split
    · exact hm.1
    · rename_i h1
      have hone : writesAt all (a.span.lower.val + i) = 1 := by
        have := htwice (a.span.lower.val + i)
        cases w with
        | true => have := hw rfl _ hx; omega
        | false =>
          simp at h1
          have := hpre (a.span.lower.val + i); omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hone h)]; exact hm.2
  cases a with
  | read s =>
    exact mapM_isSome _ _ (key false (fun h => nomatch h))
  | write s =>
    exact mapM_isSome _ _ (key true fun _ x hx => writesAt_pos hmem hx)

theorem liftFrom_isSome {m m'' : DataMem} {all : List DataAccess}
    (htwice : ∀ x, writesAt all x ≤ 1)
    (hmap : ∀ a ∈ all, ∀ x, InSpan a x → (X64.byte m x).isSome ∧ (X64.byte m'' x).isSome) :
    ∀ (rest before : List DataAccess), before ++ rest = all →
      ∀ b ∈ liftFrom m (some m'') all before rest, b.bytes.isSome
  | [], _, _, b, hb => by simp [liftFrom] at hb
  | a :: rest, before, he, b, hb => by
    have ha : a ∈ all := he ▸ List.mem_append_right _ (List.mem_cons_self ..)
    simp only [liftFrom, List.mem_cons] at hb
    rcases hb with rfl | hb
    · refine liftAccess_isSome ha (fun x => ?_) htwice (hmap a ha)
      rw [← he, writesAt_append]; omega
    · exact liftFrom_isSome htwice hmap rest (before ++ [a]) (by rw [← he]; simp) b hb

/-- **The bytes of a step's accesses are determined** when the step ends
in a successor state with memory `m''`, writes no byte twice, and every
byte it accesses is mapped before and after it. -/
theorem liftAccesses_isSome {m m'' : DataMem} {accs : List DataAccess}
    (htwice : ∀ x, writesAt accs x ≤ 1)
    (hmap : ∀ a ∈ accs, ∀ x, InSpan a x → (X64.byte m x).isSome ∧ (X64.byte m'' x).isSome) :
    ∀ b ∈ liftAccesses m (some m'') accs, b.bytes.isSome :=
  liftFrom_isSome htwice hmap accs [] rfl

end VerifiedCC.Target.Abi
