/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import VerifiedCCSpec.Frontend.Slice

/-!
# Automatic volatile objects (c-2a-iii-2d-2b)

The shape of a parameter or automatic object with a volatile part that
the third flip admits (`AutoVolTy`): a volatile integer of the slice,
not `_Bool`, an enumerated type or `__int128`, or a fixed
positive-length array of them with `volatile` on the element, never
`const`. Three rulings of the settled design give it: R1 (the shape of
`Slice.volObjTy`, which `checkObjTyV` asks of an object with a volatile
part), R2 (no `const`, at any level) and N2 (the flip refuses an array
that is volatile while its element is not: `checkObjTyV` alone accepts
the raw representation of a `volatile`-qualified array of plain `int`,
which is not `const` either, so it is N2 that makes every scalar
volatile). Its facts for the designation
invariant: no bit of such an object is `const` (`AutoVolTy.not_constAt`),
so a block of that declared type is writable at every byte where its
storage is (`Block.writableBytes_of_autoVol`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **The automatic objects with a volatile part** the third flip admits:
a volatile, non-`const` integer of the slice other than `_Bool`
(`Slice.intKindOk`, which excludes `__int128`, `unsigned __int128` and
the bit-field widths; an enumerated type is not `.int`), or a fixed
positive-length array of such objects, not `const`. The shape is
`Slice.volObjTy`'s (R1), with each level's qualifiers the slice's with
`volatile` admitted (`Slice.sliceQualsAt true`: no alignment, no
`may_alias`). R2 excludes `const` at every level. N2 asks for
`volatile` on every scalar, where `volObjTy` accepts a
`volatile`-qualified array of plain `int`. -/
def AutoVolTy : QualType → Prop
  | .mk (.array e (.fixed n)) q _ =>
    q.const = false ∧ Frontend.Slice.sliceQualsAt true q = true ∧ 0 < n ∧ AutoVolTy e
  | .mk (.int k) q _ =>
    q.volatile = true ∧ q.const = false ∧ Frontend.Slice.sliceQualsAt true q = true ∧
      Frontend.Slice.intKindOk k = true ∧ k ≠ .bool
  | _ => False

theorem AutoVolTy.const {t : QualType} (h : AutoVolTy t) : t.quals.const = false := by
  rcases t with ⟨ty, q, w⟩
  cases ty with
  | int k => exact h.2.1
  | array e len => cases len with
    | fixed n => exact h.1
    | _ => exact h.elim
  | _ => exact h.elim

theorem AutoVolTy.arrayQuals_const : ∀ {t : QualType}, AutoVolTy t → (arrayQuals t).const = false
  | ⟨ty, q, w⟩, h => by
    cases ty with
    | int k => exact h.2.1
    | array e len =>
      cases len with
      | fixed n =>
        simp only [arrayQuals, Quals.union, Bool.or_eq_false_iff]
        exact ⟨AutoVolTy.arrayQuals_const h.2.2.2, h.1⟩
      | _ => simp [AutoVolTy] at h
    | _ => simp [AutoVolTy] at h

/-- An automatic volatile object has a volatile part. -/
theorem AutoVolTy.hasVolatile : ∀ {t : QualType}, AutoVolTy t → hasVolatile t = true
  | ⟨ty, q, w⟩, h => by
    cases ty with
    | int k => simp [C.hasVolatile, h.1]
    | array e len =>
      cases len with
      | fixed n => simp [C.hasVolatile, AutoVolTy.hasVolatile h.2.2.2]
      | _ => simp [AutoVolTy] at h
    | _ => simp [AutoVolTy] at h

theorem AutoVolTy.not_composite {c : CompositeId} {q : Quals} {w} : ¬ AutoVolTy (.mk (.composite c) q w) := id

/-- An automatic volatile object holds no structure or union. -/
theorem AutoVolTy.holdsComp : ∀ {t : QualType}, AutoVolTy t → C.holdsComp t.ty = false
  | ⟨ty, q, w⟩, h => by
    cases ty with
    | int k => rfl
    | array e len =>
      cases len with
      | fixed n =>
        rcases e with ⟨te, qe, we⟩
        have := AutoVolTy.holdsComp h.2.2.2
        simpa [QualType.ty, C.holdsComp] using this
      | _ => exact h.elim
    | _ => exact h.elim

/-- No object of a structure or union type is an automatic volatile object. -/
theorem AutoVolTy.not_of_composite {t : QualType} {c : CompositeId} (h : t.ty = .composite c) : ¬ AutoVolTy t := by
  rcases t with ⟨ty, q, w⟩
  simp only [QualType.ty] at h; subst h; exact id

/-- **Every subobject of an automatic volatile object** is one, with no
inherited `const`. -/
theorem AutoVolTy.sub {fx : FlexPolicy} {O : ObjType} {n : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType}
    {q : Quals} (h : AutoVolTy O.type) (hs : Sub fx O n p o t q) : AutoVolTy t ∧ q.const = false := by
  induction hs with
  | self => exact ⟨h, h.const⟩
  | member _ _ _ _ ih => exact (AutoVolTy.not_composite ih.1).elim
  | elem _ _ _ _ ih =>
    obtain ⟨hA, hq⟩ := ih
    exact ⟨hA.2.2.2, by simp only [Quals.union, hA.2.2.2.const, hq, Bool.or_self]⟩
  | famElem _ _ _ _ ih => exact ih.1.elim
  | famElemIn _ _ _ _ _ _ _ _ ih => exact ih.1.elim
  | @trailElem p o e len qa w q i sz _ _ _ _ _ ih =>
    obtain ⟨hA, hq⟩ := ih
    cases len with
    | fixed k => exact ⟨hA.2.2.2, by simp only [Quals.union, hA.2.2.2.const, hq, Bool.or_self]⟩
    | _ => simp [AutoVolTy] at hA

/-- **No leaf of an automatic volatile object is `const`.** -/
theorem AutoVolTy.leaf_const {fx : FlexPolicy} {O : ObjType} {n j k : Nat} {p : List SubobjectStep} {o : Nat}
    {t : QualType} {q : Quals} (h : AutoVolTy O.type) (hl : Leaf fx O n j k p o t q) : q.const = false := by
  cases hl with
  | scalar hs _ _ _ _ _ _ => exact (h.sub hs).2
  | bitField hs _ _ _ _ _ _ => exact (AutoVolTy.not_composite (h.sub hs).1).elim
  | pad hs _ _ _ _ _ _ => exact (AutoVolTy.not_composite (h.sub hs).1).elim
  | unionRepr hs _ _ _ _ _ _ _ _ => exact (AutoVolTy.not_composite (h.sub hs).1).elim
  | tail _ _ _ => exact h.arrayQuals_const

/-- No bit of an automatic volatile object is `const`. -/
theorem AutoVolTy.not_constAt {fx : FlexPolicy} {O : ObjType} {n j k : Nat} (h : AutoVolTy O.type) :
    ¬ ConstAt fx O n j k := by
  rintro ⟨⟨p, o, t, q, hl⟩, hall⟩
  have := hall p o t q hl
  rw [h.leaf_const hl] at this
  cases this

/-- **A writable block of an automatic volatile object's declared type
is writable at every byte** (`Block.WritableBytes`): no bit of it is
`const`. -/
theorem Block.writableBytes_of_autoVol {blk : Block} {O : ObjType} (hw : blk.isWritable = true)
    (hty : blk.ty = .declared O) (h : AutoVolTy O.type) (off n : Nat) : blk.WritableBytes off n := by
  refine ⟨hw, fun j k _ _ _ hc => ?_⟩
  unfold Block.ConstAt at hc
  rw [hty] at hc
  exact h.not_constAt hc.2

/-- **Every subobject `subobject` finds in an automatic volatile object
is one.** -/
theorem AutoVolTy.subobject {T : Target} {cs : Array Composite} {es : Array EnumInfo} :
    ∀ (path : List SubobjectStep) {t sty : QualType} {off : Nat}, AutoVolTy t →
      C.subobject T cs es t path = some (off, sty) → AutoVolTy sty
  | [], t, sty, off, h, hs => by
    simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2 ▸ h
  | st :: rest, ⟨ty, q, w⟩, sty, off, h, hs => by
    cases ty with
    | array e len =>
      cases len with
      | fixed n =>
        cases st with
        | element i =>
          simp only [C.subobject] at hs
          split at hs
          · cases hr : C.subobject T cs es e rest with
            | none => rw [hr] at hs; split at hs <;> simp_all
            | some r =>
              obtain ⟨o', t'⟩ := r
              rw [hr] at hs
              cases hz : objSize T cs es e.ty with
              | none => simp [hz] at hs
              | some z =>
                simp only [hz, Option.some.injEq, Prod.mk.injEq] at hs
                obtain ⟨-, rfl⟩ := hs; exact AutoVolTy.subobject rest h.2.2.2 hr
          · cases hs
        | member c i => simp [C.subobject] at hs
      | _ => exact h.elim
    | int k => cases st <;> simp [C.subobject] at hs
    | _ => exact h.elim

/-- **Every scalar subobject of an automatic volatile object is
volatile** (c-2a-iii-2d-2b): a subobject that is not an array is a
volatile integer. The initialisation of a non-volatile scalar of an
automatic object (`InvAt.initNoVol`) rests on it, through
`subobject_access`; the zeroing and string initialisers rest on
`subobject_hasVolatile` instead, which covers subobjects that are
arrays too. -/
theorem AutoVolTy.subobject_volatile {T : Target} {cs : Array Composite} {es : Array EnumInfo}
    {t sty : QualType} {path : List SubobjectStep} {off : Nat} (h : AutoVolTy t)
    (hs : C.subobject T cs es t path = some (off, sty)) (hn : ∀ e len, sty.ty ≠ .array e len) :
    sty.quals.volatile = true := by
  have hA := AutoVolTy.subobject path h hs
  rcases sty with ⟨ty, q, w⟩
  cases ty with
  | int k => exact hA.1
  | array e len => exact absurd rfl (hn e len)
  | _ => exact hA.elim

/-- Every subobject of an automatic volatile object, an array included,
has a volatile part. A zeroing (`InvAt.zeroNoVol`) and a string
initialiser (`InvAt.stringNoVol`) of a subobject with none are thus not
in one. -/
theorem AutoVolTy.subobject_hasVolatile {T : Target} {cs : Array Composite} {es : Array EnumInfo}
    {t sty : QualType} {path : List SubobjectStep} {off : Nat} (h : AutoVolTy t)
    (hs : C.subobject T cs es t path = some (off, sty)) : C.hasVolatile sty = true :=
  (AutoVolTy.subobject path h hs).hasVolatile

/-- An accessed subobject of an automatic volatile object (a scalar,
`accessOf`, in any enum table) is volatile (`subobject_volatile`). An
initialisation of a non-volatile scalar (`InvAt.initNoVol`) is thus not
in one. -/
theorem AutoVolTy.subobject_access {T : Target} {cs : Array Composite} {es es' : Array EnumInfo}
    {t sty : QualType} {path : List SubobjectStep} {off : Nat} (h : AutoVolTy t)
    (hs : C.subobject T cs es t path = some (off, sty)) (hc : (accessOf T es' sty).isSome = true) :
    sty.quals.volatile = true :=
  h.subobject_volatile hs fun e len he => by
    simp only [accessOf, he, chunkOf] at hc; cases hc

/-- An automatic volatile object's size is the same by `typedSize`
(`ObjType.size`) and by `objSize` (the allocation's). -/
theorem AutoVolTy.typedSize_eq {T : Target} {cs : Array Composite} {es : Array EnumInfo} :
    ∀ {t : QualType}, AutoVolTy t → typedSize T cs es t.ty = objSize T cs es t.ty
  | ⟨ty, q, w⟩, h => by
    cases ty with
    | int k => rfl
    | array e len =>
      cases len with
      | fixed n =>
        rcases e with ⟨te, qe, we⟩
        have := AutoVolTy.typedSize_eq (T := T) (cs := cs) (es := es) h.2.2.2
        simp only [QualType.ty] at this
        simp only [QualType.ty, typedSize, objSize, this]
      | _ => exact h.elim
    | _ => exact h.elim

/-- **The parameters and automatic objects of a unit's definitions with
a volatile part have the admitted shape** (c-2a-iii-2d-2b): case (a)
is the objects with no volatile subobject that the intake admits today,
case (b) the automatic volatile objects the third flip admits. For every
parameter and local `v` of every definition,
* (a) every subobject `C.subobject` finds in `v.type`, along any path
  (the empty one, `v.type` itself, included), is not volatile-qualified.
  `C.subobject` takes no path into a bit-field member, so a structure whose only volatile member is a
  bit-field passes this check; or (b) `v.type` is an automatic volatile
  object (`AutoVolTy`);
* a parameter of case (b) is a scalar;
* a local of case (b) has an initialiser (R4: an uninitialised volatile
  automatic object is outside the domain, decision 72), its name among
  the objects the body initialises at their declarations
  (`Slice.stmtInits`). -/
def AutoVolOK (T : Target) (P : Program) : Prop :=
  ∀ d ∈ P.functions.toList, ∀ b, d.body = some b →
    (∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList,
      (∀ path off sty, subobject T P.composites P.enums v.type path = some (off, sty) → sty.quals.volatile = false) ∨
        AutoVolTy v.type) ∧
    (∀ p ∈ b.params.toList, AutoVolTy p.var.type → ∃ k q w, p.var.type = .mk (.int k) q w) ∧
    (∀ v ∈ b.locals.toList, AutoVolTy v.type → v.name ∈ Frontend.Slice.stmtInits b.body)

end VerifiedCC.Proof.Lower
