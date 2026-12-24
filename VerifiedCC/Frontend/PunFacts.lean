/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# The representation flag matters only for byte accesses

The semantics marks an access `Touch.repr` when its lvalue may access the
representation of another object (`C.lvRepr`, `C.elemRepr`, `C.arrRepr`,
`C.ptrCast`). The only reader of the flag is `Touch.Same`, and it reads it
only for an access of one byte. So two touches that differ only in `repr`,
of any other size, are the same scalar object as exactly the same touches
(`Touch.same_repr_left`, `Touch.same_repr_right`), and an access whose
chunk is not a byte (`C.Chunk.size ≠ 1`) conflicts with exactly the same
accesses whatever its lvalue's classification.

This is the soundness argument of the intake's admission, since #361 P1,
of a type-changing access written inline whose type has a chunk of another
size (`Slice.wideChunk`, `wideChunk_size`): the classification `slice.pun`
guards cannot change what such an access conflicts with. The admission of
an element access through a chain of conversions and pointer arithmetic
from a pointer read from an object, returned by a call or converted from
an integer (`Slice.punBase`) rests on `punBase_repr`: every classifier
flags such an access, as it flags `*p` itself, so the intake admits no
access the semantics classifies otherwise than one it already admitted.
-/

namespace VerifiedCC.C

/-- `Touch.Same` reads the left touch's `repr` only for a byte access. -/
theorem Touch.same_repr_left (x y : Touch) (b : Bool) (hx : x.size ≠ 1) :
    Touch.Same { x with repr := b } y ↔ Touch.Same x y := by
  unfold Touch.Same
  simp only
  constructor <;> rintro ⟨hx₀, hy₀, hb, h⟩ <;> refine ⟨hx₀, hy₀, hb, ?_⟩ <;>
    rcases h with h | h | h | h | h
  all_goals first
    | exact Or.inl h
    | exact absurd h.1 hx
    | exact Or.inr (Or.inr (Or.inl h))
    | exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- `Touch.Same` reads the right touch's `repr` only for a byte access. -/
theorem Touch.same_repr_right (x y : Touch) (b : Bool) (hy : y.size ≠ 1) :
    Touch.Same x { y with repr := b } ↔ Touch.Same x y := by
  unfold Touch.Same
  simp only
  constructor <;> rintro ⟨hx₀, hy₀, hb, h⟩ <;> refine ⟨hx₀, hy₀, hb, ?_⟩ <;>
    rcases h with h | h | h | h | h
  all_goals first
    | exact Or.inl h
    | exact Or.inr (Or.inl h)
    | exact absurd h.1 hy
    | exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- A write clash with an access of any size but one does not depend on
the access's `repr`. -/
theorem writeClash_repr (fp : Footprint) (t : Touch) (b : Bool) (ht : t.size ≠ 1) :
    WriteClash fp { t with repr := b } ↔ WriteClash fp t := by
  unfold WriteClash
  constructor <;> rintro ⟨x, hx, hw, hs, h⟩
  · exact ⟨x, hx, hw, hs, (Touch.same_repr_right x t b ht).1 h⟩
  · exact ⟨x, hx, hw, hs, (Touch.same_repr_right x t b ht).2 h⟩

end VerifiedCC.C

namespace VerifiedCC.Frontend.PunFacts

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice

/-- An access of a type the intake admits by `Slice.wideChunk` is of a
chunk of a size other than one byte, so its touches' `repr` is not read
(`C.Touch.same_repr_left`, `C.Touch.same_repr_right`). -/
theorem wideChunk_size {es : Array EnumInfo} {ty : QualType} {c : C.Chunk} {al : Nat}
    (hw : wideChunk es ty = true) (ha : C.accessOf Target.x86_64_linux es ty = some (c, al)) :
    c.size ≠ 1 := by
  unfold wideChunk at hw
  unfold C.accessOf at ha
  split at ha
  · rename_i c' al' hc _
    cases ha
    rw [hc] at hw
    simpa using hw
  · cases ha

/-- Every chain `Slice.punBase` recognises is flagged by the element
classifiers (`C.elemRepr`, `C.arrRepr`, and their chain-start forms), as
`*p` is for a pointer `p` read from an object: an element access through
it is classified as a representation access whatever its conversions
and offsets, so admitting it adds no access classified otherwise. -/
theorem punBase_repr (q : Expr) (h : punBase q = true) :
    C.elemRepr q = true ∧ C.elemReprBase q = true ∧ C.arrRepr q = true ∧ C.arrReprBase q = true := by
  induction q using punBase.induct with
  | case1 x _ _ _ _ _ _ ih =>
    obtain ⟨_, h2, _, h4⟩ := ih (by simpa [punBase] using h)
    simp [C.elemRepr, C.elemReprBase, C.arrRepr, C.arrReprBase, h2, h4]
  | case2 x _ _ _ _ _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by simpa [punBase] using h)
    simp [C.elemRepr, C.elemReprBase, C.arrRepr, C.arrReprBase, h1, h2, h3, h4]
  | case3 => simp [C.elemRepr, C.elemReprBase, C.arrRepr, C.arrReprBase]
  | case4 q idx _ _ _ _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by simpa [punBase] using h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold C.elemRepr; split <;> simp_all
    · unfold C.elemReprBase; split <;> simp_all
    · unfold C.arrRepr; exact h3
    · unfold C.arrReprBase; split <;> simp_all
  | case5 q _ _ _ _ _ _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by simpa [punBase] using h)
    simp [C.elemRepr, C.elemReprBase, C.arrRepr, C.arrReprBase, C.lvRepr, h1, h2, h3, h4]
  | case6 q n1 n2 n3 n4 n5 =>
    have hd : directBase q = true := by
      rw [punBase] at h
      · exact h
      all_goals assumption
    rcases q with ⟨node, ty, cat, loc⟩
    cases node
    case conv k e fc fa rp =>
      cases k
      case pointerToPointer => exact (n1 _ _ _ _ _ _ _ rfl).elim
      case cast => exact (n2 _ _ _ _ _ _ _ rfl).elim
      all_goals first
        | (simp [C.elemRepr, C.elemReprBase, C.arrRepr, C.arrReprBase]; done)
        | simp [directBase] at hd
    case ptrAdd => exact (n4 _ _ _ _ _ _ _ rfl).elim
    case addrOf a =>
      rcases a with ⟨an, aty, acat, aloc⟩
      cases an
      case deref => exact (n5 _ _ _ _ _ _ _ _ rfl).elim
      all_goals simp [directBase] at hd
    all_goals first
      | (simp [C.elemRepr, C.elemReprBase, C.arrRepr, C.arrReprBase]; done)
      | simp [directBase] at hd

end VerifiedCC.Frontend.PunFacts
