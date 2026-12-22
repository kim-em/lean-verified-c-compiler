/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolFree
import VerifiedCC.Proof.CStep.ConstCover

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

Every bit of an object of such a type is volatile in the sense of the
typed blocks (`C.VolatileAt`) where every bit has a leaf
(`Compile.coversB`): `volatileAt_of_coversB`, from `leaf_volatile`.
These are facts of types only; the startup block's volatile bytes are
its declared type's (`Block.VolatileAt`, `Main.volHit_initBlock`), which
uses `hasVolatile_of_compat` and `volatileAt_of_coversB`.
-/

namespace VerifiedCC.Proof.Lower.VolWhole

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `typeSize` agrees with `objSize` where the latter is defined. -/
theorem typeSize_of_objSize {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} :
    ∀ {t : QualType} {n : Nat}, objSize T cs es t.ty = some n → typeSize T cs es t = some n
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
theorem volRangesWith_whole {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {tab : Nat → List (Nat × Nat)} :
    ∀ {t : QualType} {n : Nat}, hasVolatile t = true → objSize T cs es t.ty = some n →
      volRangesWith T cs es tab n t = wholeRange n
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
theorem volRanges_whole {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : QualType} {n : Nat}
    (hv : hasVolatile t = true) (hs : objSize T cs es t.ty = some n) : volRanges T cs es n t = wholeRange n :=
  volRangesWith_whole hv hs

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

/-- A subobject's own `volatile` is among its inherited qualifiers. -/
theorem sub_quals_volatile {O : ObjType} {n : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType} {q : Quals}
    (h : Sub O n p o t q) : t.quals.volatile = true → q.volatile = true := by
  induction h with
  | self => exact id
  | member => intro h; simp [Quals.union, h]
  | elem => intro h; simp [Quals.union, h]
  | famElem => intro h; simp [Quals.union, h]
  | famElemIn => intro h; simp [Quals.union, h]

/-- In an object of a type with a volatile part (`hasVolatile`), every
subobject is volatile by its inherited qualifiers, or is an array of a
type with a volatile part. -/
theorem sub_volatile {O : ObjType} {n : Nat} (hv : hasVolatile O.type = true) {p : List SubobjectStep}
    {o : Nat} {t : QualType} {q : Quals} (h : Sub O n p o t q) :
    q.volatile = true ∨ ((∃ e l, t.ty = .array e l) ∧ hasVolatile t = true) := by
  induction h with
  | self =>
    rcases ht : O.type with ⟨ty, qs, w⟩
    rw [ht] at hv
    cases ty with
    | array e l => exact .inr ⟨⟨e, l, rfl⟩, hv⟩
    | _ => simp only [hasVolatile, Bool.or_false] at hv; exact .inl hv
  | member _ _ _ _ ih =>
    rcases ih with h | ⟨⟨e, l, he⟩, -⟩
    · exact .inl (by simp [Quals.union, h])
    · cases he
  | @elem p o e k qa w q i sz hs _ _ ih | @famElem p o e qa w q i sz hs _ _ _ ih
  | @famElemIn p o e qa w q i sz p' c j o' qc w' q' d _ _ _ hs _ _ _ _ ih =>
    rcases ih with h | ⟨-, hca⟩
    · exact .inl (by simp [Quals.union, h])
    · simp only [hasVolatile, Bool.or_eq_true] at hca
      rcases hca with hqa | hce
      · exact .inl (by simp [Quals.union, sub_quals_volatile hs hqa])
      · rcases he : e with ⟨ety, eq, ew⟩
        rw [he] at hce
        cases ety with
        | array e' l' => exact .inr ⟨⟨e', l', rfl⟩, hce⟩
        | _ =>
          simp only [hasVolatile, Bool.or_false] at hce
          subst he
          exact .inl (by simp only [Quals.union, Bool.or_eq_true]; exact .inl hce)

/-- Every leaf of an object of a type with a volatile part, and of some
bytes (no reserved byte of a type of no bytes, `Leaf.tail`), is volatile. -/
theorem leaf_volatile {O : ObjType} {n j k : Nat} (hv : hasVolatile O.type = true)
    (h0 : O.size O.type.ty ≠ some 0) {p : List SubobjectStep} {o : Nat} {t : QualType} {q : Quals}
    (h : Leaf O n j k p o t q) : q.volatile = true := by
  cases h with
  | scalar hs hnc hna =>
    rcases sub_volatile hv hs with h | ⟨⟨e, l, he⟩, -⟩
    · exact h
    · exact absurd he (hna e l)
  | bitField hs =>
    rcases sub_volatile hv hs with h | ⟨⟨e, l, he⟩, -⟩
    · simp [Quals.union, h]
    · cases he
  | pad hs | unionRepr hs =>
    rcases sub_volatile hv hs with h | ⟨⟨e, l, he⟩, -⟩
    · exact h
    · cases he
  | tail hz => exact absurd hz h0

/-- **Every bit of a covered object with a volatile part is volatile**
(`C.VolatileAt`): it has a leaf (`Proof.CStep.hasLeaf_of_coversB`), and
every leaf is volatile (`leaf_volatile`; the object has some bytes, so no
reserved byte of a type of no bytes). -/
theorem volatileAt_of_coversB {O : ObjType} {n j k : Nat} (hv : hasVolatile O.type = true)
    (hc : Compile.coversB O.target O.comps O.enums Compile.constCoverFuel O.type = true)
    (hsz : objSize O.target O.comps O.enums O.type.ty = some n) (hj : j < n) (hk : k < 8) : VolatileAt O n j k := by
  refine ⟨Proof.CStep.hasLeaf_of_coversB rfl rfl rfl Compile.constCoverFuel hc Sub.self hsz j k (Nat.zero_le _)
    (by omega) hk, fun p o t q hl => leaf_volatile hv ?_ hl⟩
  have := Proof.CStep.typedSize_of_objSize (es := O.enums) _ hsz
  simp only [ObjType.size]
  rw [this]
  intro h; have := Option.some.inj h; omega

end VerifiedCC.Proof.Lower.VolWhole
