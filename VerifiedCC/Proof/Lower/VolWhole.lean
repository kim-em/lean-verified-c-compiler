/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolFree
import VerifiedCC.Proof.CStep.ConstCover
import VerifiedCC.Frontend.IntKindFacts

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
A declaration with a volatile part compatible with a type the lowering
admits (`Compile.volScopeB`) is volatile throughout where it has a size,
whatever its unit's tables (`volatileAt_of_volScope`), an enumerated
element type included. These are facts of types only; the startup
block's volatile bytes are its declared type's (`Block.VolatileAt`,
`Main.volHit_initBlock`), which `Main.volsCoveredAt_of_volScope` gives
from `hasVolatile_of_compat` and `volatileAt_of_volScope`.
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
    (h : Sub .empty O n p o t q) : t.quals.volatile = true → q.volatile = true := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact id
  | member => intro h; simp [Quals.union, h]
  | elem => intro h; simp [Quals.union, h]
  | famElem => intro h; simp [Quals.union, h]
  | famElemIn => intro h; simp [Quals.union, h]

/-- In an object of a type with a volatile part (`hasVolatile`), every
subobject is volatile by its inherited qualifiers, or is an array of a
type with a volatile part. -/
theorem sub_volatile {O : ObjType} {n : Nat} (hv : hasVolatile O.type = true) {p : List SubobjectStep}
    {o : Nat} {t : QualType} {q : Quals} (h : Sub .empty O n p o t q) :
    q.volatile = true ∨ ((∃ e l, t.ty = .array e l) ∧ hasVolatile t = true) := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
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
  | @elem p o e k qa w q i sz hs _ _ _ ih | @famElem p o e qa w q i sz hs _ _ _ ih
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
    (h : Leaf .empty O n j k p o t q) : q.volatile = true := by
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
    (hsz : objSize O.target O.comps O.enums O.type.ty = some n) (hj : j < n) (hk : k < 8) : VolatileAt .empty O n j k := by
  refine ⟨Proof.CStep.hasLeaf_of_coversB rfl rfl rfl Compile.constCoverFuel hc Sub.self hsz j k (Nat.zero_le _)
    (by omega) hk, fun p o t q hl => leaf_volatile hv ?_ hl⟩
  have := Proof.CStep.typedSize_of_objSize (es := O.enums) _ hsz
  simp only [ObjType.size]
  rw [this]
  intro h; have := Option.some.inj h; omega

/-! ### The admitted volatile objects (`Compile.volScopeB`), and declarations compatible with them

A declaration of another unit compatible with a type that
`Compile.volScopeB` accepts (C17 6.2.7p2), and that has a size in its
unit's tables (`C.typedSize`; an array of unknown or variable length,
compatible by 6.7.6.2p6, has none), has the same shape: arrays of the
same fixed lengths, to the same depth, of compatible scalars. A
compatible scalar is the same non-enumerated integer type (`.int`) or a
compatible pointer type, or an
enumerated type whose compatible integer type is the integer (C17
6.7.2.2p4, `Linked.enumInt`), which `objSize` does not size and
`Compile.coversB` refuses. So the declarations' coverage is proved here
directly, every bit of each scalar being its leaf. That the leaves are
volatile needs a volatile part of the declaration's type (`hasVolatile`:
`volScopeB` accepts a plain `int` too), which `hasVolatile_of_compat`
gives when the admitted declaration has one.

**Interim** (the enumerated case only): once native enums land (E1b gives
`objSize` and the size queries an `.enum` arm, E3a admits enumerated
objects in the slice), this is to be replaced by an enum-aware
`Compile.coversB` transported along compatibility; E3a owns that
replacement. -/

/-- The size of a declaration compatible with an admitted type
(`Compile.volScopeB`) is the admitted type's, whatever the tables, when
it has one (an array of unknown length has none): the same lengths, and
compatible scalars of one size, an enumerated type that of its
compatible integer type (`hE`). -/
theorem typedSize_of_compat_volScope {T : Target} {cs cs' : Array Composite} {es es' : Array EnumInfo}
    {R : Nat → Nat → Bool} {E : EnumCmp}
    (hE : ∀ e k, E.right e = some k → typedSize T cs es (.enum e) = some (T.intLayout k).size) :
    (f : Nat) → {a b : QualType} → Compile.volScopeB f a = true → tyCompatIn R E a.ty b.ty = true →
      (typedSize T cs es b.ty).isSome = true → typedSize T cs es b.ty = objSize T cs' es' a.ty
  | 0, _, _, h, _, _ => by simp [Compile.volScopeB] at h
  | f + 1, ⟨ta, qa, wa⟩, ⟨tb, qb, wb⟩, h, hc, hs => by
    simp only [QualType.ty] at hc hs ⊢
    cases ta with
    | array ea la =>
      cases la with
      | fixed m =>
        simp only [Compile.volScopeB] at h
        cases tb with
        | array eb lb =>
          obtain ⟨tea, qea, wea⟩ := ea
          obtain ⟨teb, qeb, web⟩ := eb
          simp only [tyCompatIn, qtCompatIn, Bool.and_eq_true] at hc
          obtain ⟨⟨-, hce⟩, hl⟩ := hc
          cases lb with
          | fixed m' =>
            simp only [arrayLenCompat, beq_iff_eq] at hl
            subst hl
            simp only [typedSize, objSize, Option.isSome_map] at hs ⊢
            have ih := typedSize_of_compat_volScope (cs' := cs') (es' := es') hE f (a := ⟨tea, qea, wea⟩) (b := ⟨teb, qeb, web⟩)
              h hce hs
            simp only [QualType.ty] at ih
            rw [ih]
          | _ => simp [typedSize, layoutSize, scalarSize] at hs
        | _ => simp [tyCompatIn] at hc
      | _ => simp [Compile.volScopeB] at h
    | int k =>
      cases tb with
      | int k' =>
        simp only [tyCompatIn] at hc
        obtain rfl := IntKind.eq_of_beq' hc
        rfl
      | enum e =>
        simp only [tyCompatIn] at hc
        cases hk' : E.right e with
        | none => rw [hk'] at hc; cases hc
        | some k' =>
          rw [hk'] at hc
          obtain rfl := IntKind.eq_of_beq' (by simpa using hc)
          rw [hE e _ hk']; rfl
      | _ => simp [tyCompatIn] at hc
    | pointer pa =>
      cases tb with
      | pointer pb => rfl
      | _ => simp [tyCompatIn] at hc
    | _ => simp [Compile.volScopeB] at h

/-- Every bit of a subobject whose type is compatible with an admitted
type (`Compile.volScopeB`), and has a size, has a leaf: an array's bit
is in an element, a scalar's (an integer, a pointer, an enumerated type)
is its own leaf. -/
theorem hasLeaf_of_compat_volScope {O : ObjType} {n : Nat} {R : Nat → Nat → Bool} {E : EnumCmp} :
    (f : Nat) → {a b : QualType} → Compile.volScopeB f a = true → tyCompatIn R E a.ty b.ty = true →
      {p : List SubobjectStep} → {o : Nat} → {q : Quals} → Sub .empty O n p o b q → {s : Nat} →
      O.size b.ty = some s → ∀ j k, o ≤ j → j < o + s → k < 8 → HasLeaf .empty O n j k
  | 0, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [Compile.volScopeB] at h
  | f + 1, ⟨ta, qa, wa⟩, ⟨tb, qb, wb⟩, h, hc, p, o, q, hs, s, hsz, j, k, hoj, hjs, hk => by
    have hscalar : (∀ c, tb ≠ .composite c) → (∀ e l, tb ≠ .array e l) → HasLeaf .empty O n j k := fun hnc hna =>
      ⟨_, _, _, _, Leaf.scalar hs hnc hna hsz hoj hjs hk⟩
    simp only [QualType.ty] at hc hsz
    cases ta with
    | array ea la =>
      cases la with
      | fixed m =>
        simp only [Compile.volScopeB] at h
        cases tb with
        | array eb lb =>
          obtain ⟨tea, qea, wea⟩ := ea
          obtain ⟨teb, qeb, web⟩ := eb
          simp only [tyCompatIn, qtCompatIn, Bool.and_eq_true] at hc
          obtain ⟨⟨-, hce⟩, hl⟩ := hc
          cases lb with
          | fixed m' =>
            simp only [ObjType.size, typedSize, Option.map_eq_some_iff] at hsz
            obtain ⟨sz, hsz', rfl⟩ := hsz
            have hsz'' : O.size teb = some sz := hsz'
            have hpos : 0 < sz := by
              rcases Nat.eq_zero_or_pos sz with h0 | h0
              · subst h0; simp at hjs; omega
              · exact h0
            have hi : (j - o) / sz < m' := by
              rw [Nat.div_lt_iff_lt_mul hpos]; have := Nat.mul_comm sz m'; omega
            have hlo : (j - o) / sz * sz ≤ j - o := Nat.div_mul_le_self _ _
            have hhi : j - o < (j - o) / sz * sz + sz := by
              have := Nat.lt_div_mul_add (a := j - o) hpos; omega
            exact hasLeaf_of_compat_volScope f (a := ⟨tea, qea, wea⟩) (b := ⟨teb, qeb, web⟩) h hce
              (Sub.elem hs hi hsz'' nofun) hsz'' j k (by omega) (by omega) hk
          | _ => simp [ObjType.size, typedSize, layoutSize, scalarSize] at hsz
        | _ => simp [tyCompatIn] at hc
      | _ => simp [Compile.volScopeB] at h
    | int _ =>
      cases tb with
      | int _ | enum _ => exact hscalar (fun _ h => by cases h) (fun _ _ h => by cases h)
      | _ => simp [tyCompatIn] at hc
    | pointer _ =>
      cases tb with
      | pointer _ => exact hscalar (fun _ h => by cases h) (fun _ _ h => by cases h)
      | _ => simp [tyCompatIn] at hc
    | _ => simp [Compile.volScopeB] at h

/-- **Every bit of a declaration compatible with an admitted volatile
type is volatile** (`C.VolatileAt`): for a type `a` that
`Compile.volScopeB` accepts and an object type `O.type` compatible with
it (`tyCompatIn`), with a volatile part (`hasVolatile`, which
`hasVolatile_of_compat` gives from the admitted declaration's when the
qualifiers agree) and of `n` bytes in `O`'s tables, every bit of its
bytes has a leaf (`hasLeaf_of_compat_volScope`), and every leaf is
volatile (`leaf_volatile`). The enumerated case is interim: see the
section's note. -/
theorem volatileAt_of_volScope {O : ObjType} {R : Nat → Nat → Bool} {E : EnumCmp} {a : QualType} {n j k : Nat}
    (ha : Compile.volScopeB Compile.constCoverFuel a = true) (hc : tyCompatIn R E a.ty O.type.ty = true)
    (hv : hasVolatile O.type = true) (hsz : O.size O.type.ty = some n) (hj : j < n) (hk : k < 8) :
    VolatileAt .empty O n j k :=
  ⟨hasLeaf_of_compat_volScope Compile.constCoverFuel ha hc Sub.self hsz j k (Nat.zero_le _) (by omega) hk,
    fun _ _ _ _ hl => leaf_volatile hv (by rw [hsz]; intro h; cases h; omega) hl⟩

end VerifiedCC.Proof.Lower.VolWhole
