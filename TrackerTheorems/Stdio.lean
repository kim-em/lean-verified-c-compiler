/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc.Stdio
import VerifiedCC.Proof.CStep.Snap

/-!
# Facts about the stdio contracts' strings

`StrAt` and `BytesAt` (`VerifiedCCSpec/C/Libc/Stdio.lean`,
docs/design/TRACKER-THEOREMS.md section 4.1, rule 4): `pre`'s string, by
provenance, is the one `allowed` reads by address
(`Libc.strAt_bytesAt`, beside the definitions), and in the shared view
of a well-formed memory the string at an address is unique
(`bytesAt_unique`), since the view's bytes are single-valued there
(`sharedView_byte_unique`). The relation itself is not single-valued: a
hand-built view can relate an address to two bytes (the tests,
`tests/lean/StdioTests.lean`).
-/

namespace TrackerTheorems.Stdio

open VerifiedCC VerifiedCC.C VerifiedCC.C.Libc

/-- In the shared view of a well-formed memory each address has at most
one byte: two live shared objects at one address are the same block, at
the same base (`Proof.CStep.sharedAt_unique`), and `intByte` is a
function. -/
theorem sharedView_byte_unique {m : Mem} (hw : MInv m) {a : Nat} {v w : BitVec 8}
    (hv : m.sharedView.byte a v) (hw' : m.sharedView.byte a w) : v = w := by
  obtain ⟨b, blk, base, hs, hb⟩ := hv
  obtain ⟨b', blk', base', hs', hb'⟩ := hw'
  obtain ⟨rfl, rfl, rfl⟩ := Proof.CStep.sharedAt_unique hw hs hs'
  rw [hb] at hb'
  exact Option.some.inj hb'

/-- The first byte of a non-empty string at `a`. -/
theorem BytesAt.head {V : SharedView} {a : Nat} {x : BitVec 8} {s : List (BitVec 8)} (h : BytesAt V a (x :: s)) :
    x ≠ 0 ∧ V.byte a x := by
  have h0 := h.1 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at h0
  exact h0

/-- The rest of a non-empty string at `a` is a string at `a + 1`. -/
theorem BytesAt.tail {V : SharedView} {a : Nat} {x : BitVec 8} {s : List (BitVec 8)} (h : BytesAt V a (x :: s)) :
    BytesAt V (a + 1) s := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h.1 (i + 1) (by simpa using hi)
    simp only [List.getElem_cons_succ] at this
    rwa [Nat.add_assoc, Nat.add_comm 1 i]
  · have := h.2
    simp only [List.length_cons] at this
    rwa [Nat.add_assoc, Nat.add_comm 1]

/-- The empty string at `a`: a null byte there. -/
theorem BytesAt.nil {V : SharedView} {a : Nat} (h : V.byte a 0) : BytesAt V a [] :=
  ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), by simpa using h⟩

/-- A non-zero byte at `a` before a string at `a + 1`. -/
theorem BytesAt.cons {V : SharedView} {a : Nat} {x : BitVec 8} {s : List (BitVec 8)} (hx : x ≠ 0)
    (hb : V.byte a x) (h : BytesAt V (a + 1) s) : BytesAt V a (x :: s) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · cases i with
    | zero => simpa using ⟨hx, hb⟩
    | succ i =>
      have := h.1 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rwa [Nat.add_comm i 1, ← Nat.add_assoc]
  · have := h.2
    simp only [List.length_cons]
    rwa [Nat.add_comm s.length 1, ← Nat.add_assoc]

/-- In a view whose bytes are single-valued, the string at an address
is unique: the first null byte ends both. -/
theorem bytesAt_unique_of {V : SharedView} (huniq : ∀ a v w, V.byte a v → V.byte a w → v = w) :
    ∀ {a : Nat} {s t : List (BitVec 8)}, BytesAt V a s → BytesAt V a t → s = t
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, hs, ht => absurd (huniq _ _ _ (by simpa using hs.2) (BytesAt.head ht).2).symm (BytesAt.head ht).1
  | _, _ :: _, [], hs, ht => absurd (huniq _ _ _ (BytesAt.head hs).2 (by simpa using ht.2)) (BytesAt.head hs).1
  | _, x :: s, y :: t, hs, ht => by
    have hxy : x = y := huniq _ _ _ (BytesAt.head hs).2 (BytesAt.head ht).2
    subst hxy
    rw [bytesAt_unique_of huniq (BytesAt.tail hs) (BytesAt.tail ht)]

/-- **The string at an address of the shared view of a well-formed
memory is unique** (section 4.1, rule 4: under `MInv m`, `BytesAt` on
`m.sharedView` determines `s`). -/
theorem bytesAt_unique {m : Mem} (hw : MInv m) {a : Nat} {s t : List (BitVec 8)}
    (hs : BytesAt m.sharedView a s) (ht : BytesAt m.sharedView a t) : s = t :=
  bytesAt_unique_of (fun _ _ _ => sharedView_byte_unique hw) hs ht

end TrackerTheorems.Stdio
