/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolFree

/-!
# An object whose type `C.hasVolatile` is volatile throughout

The objects the interface lists as volatile (`Open.volsOf`) are those
a unit defines, or declares and uses, whose type has a volatile part in
the sense of `C.hasVolatile`: a volatile-qualified type, or an array (of
arrays) of volatile elements. Every byte of such an object whose type
`C.objSize` sizes is a volatile byte (`C.volRanges`):
`volRangesWith_whole`. The structures' members are not
involved: `hasVolatile` of a structure or union type is its own
qualifier, and a volatile structure is volatile throughout.

Compatible declarations agree on `hasVolatile` (`hasVolatile_of_compat`,
from `VolFree.compat_transfer`): the startup block of an object defined
in one unit and declared volatile in another has the definition's
ranges, which are then whole too.

These are facts of types only; the startup block's volatile bytes are
read from them in one place (`Main.volHit_initBlock`).
-/

namespace VerifiedCC.Proof.Lower.VolWhole

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `typeSize` agrees with `objSize` where the latter is defined. -/
theorem typeSize_of_objSize {T : Target} {cs : Array Composite} :
    ∀ {t : QualType} {n : Nat}, objSize T cs t.ty = some n → typeSize T cs t = some n
  | ⟨.array e len, q, w⟩, n, h => by
    cases len with
    | fixed m =>
      obtain ⟨te, qe, we⟩ := e
      simp only [QualType.ty, objSize] at h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := typeSize_of_objSize (t := ⟨te, qe, we⟩) (n := k) hk
      simp [typeSize, ih]
    | _ => simp [QualType.ty, objSize, scalarSize] at h
  | ⟨.float k, q, w⟩, n, h => by
    simp only [QualType.ty, objSize, scalarSize] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  | ⟨.complex k, q, w⟩, n, h => by
    simp only [QualType.ty, objSize, scalarSize] at h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  | ⟨.atomic b sz al, q, w⟩, n, h => by
    simp only [QualType.ty, objSize, scalarSize] at h
    split at h
    · cases h; rfl
    · cases h
  | ⟨.void, _, _⟩, _, h | ⟨.int _, _, _⟩, _, h | ⟨.enum _, _, _⟩, _, h | ⟨.pointer _, _, _⟩, _, h
  | ⟨.function _, _, _⟩, _, h | ⟨.nullptr, _, _⟩, _, h | ⟨.composite _, _, _⟩, _, h => h

/-- **Every byte of an object with a volatile part is volatile**: for a
type with `hasVolatile` and an object size `n`, its volatile ranges are
all of its `n` bytes, with any table `tab` of the structures' ranges. -/
theorem volRangesWith_whole {T : Target} {cs : Array Composite} {tab : Nat → List (Nat × Nat)} :
    ∀ {t : QualType} {n : Nat}, hasVolatile t = true → objSize T cs t.ty = some n →
      volRangesWith T cs tab n t = wholeRange n
  | ⟨.array e len, q, w⟩, n, hv, hs => by
    unfold volRangesWith
    cases hq : q.volatile
    · simp only [Bool.false_eq_true, ite_false]
      have he : hasVolatile e = true := by simpa [hasVolatile, hq] using hv
      cases len with
      | fixed m =>
        obtain ⟨te, qe, we⟩ := e
        simp only [QualType.ty, objSize] at hs
        obtain ⟨sz, hsz, rfl⟩ := Option.map_eq_some_iff.1 hs
        rw [typeSize_of_objSize (t := ⟨te, qe, we⟩) hsz]
        simp only
        by_cases h0 : sz = 0
        · subst h0; simp [wholeRange]
        · have ih := volRangesWith_whole (tab := tab) (t := ⟨te, qe, we⟩) he hsz
          rw [ih]
          simp [wholeRange, h0, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero h0)]
      | _ => simp [QualType.ty, objSize, scalarSize] at hs
    · simp
  | ⟨.composite c, q, w⟩, n, hv, _ => by
    have hq : q.volatile = true := by simpa [hasVolatile] using hv
    simp [volRangesWith, hq]
  | ⟨.void, q, _⟩, _, hv, _ | ⟨.int _, q, _⟩, _, hv, _ | ⟨.enum _, q, _⟩, _, hv, _
  | ⟨.float _, q, _⟩, _, hv, _ | ⟨.complex _, q, _⟩, _, hv, _ | ⟨.pointer _, q, _⟩, _, hv, _
  | ⟨.function _, q, _⟩, _, hv, _ | ⟨.nullptr, q, _⟩, _, hv, _ | ⟨.atomic .., q, _⟩, _, hv, _ => by
    have hq : q.volatile = true := by simpa [hasVolatile] using hv
    simp [volRangesWith, hq]

/-- `volRangesWith_whole` for `volRanges`. -/
theorem volRanges_whole {T : Target} {cs : Array Composite} {t : QualType} {n : Nat}
    (hv : hasVolatile t = true) (hs : objSize T cs t.ty = some n) : volRanges T cs n t = wholeRange n :=
  volRangesWith_whole hv hs

/-- Each byte of `n` is a one-byte hit of `wholeRange n`. -/
theorem volHit_wholeRange {n i : Nat} (hi : i < n) : VolHit (wholeRange n) i 1 :=
  ⟨Nat.one_pos, (0, n), by simp [wholeRange, show n ≠ 0 by omega], by simp, hi, by simp; omega⟩

/-- **Compatible declarations agree on a volatile part**: the
contrapositive of `VolFree.compat_transfer` (`tyCompatIn` compares the
arrays' elements' qualifiers). -/
theorem hasVolatile_of_compat {R : Nat → Nat → Bool} {E : EnumCmp} {a b : QualType}
    (hq : a.quals.volatile = b.quals.volatile) (ht : tyCompatIn R E a.ty b.ty = true)
    (ha : hasVolatile a = true) : hasVolatile b = true := by
  cases hb : hasVolatile b
  · have := (VolFree.compat_transfer hq ht hb).1
    rw [ha] at this; cases this
  · rfl

end VerifiedCC.Proof.Lower.VolWhole
