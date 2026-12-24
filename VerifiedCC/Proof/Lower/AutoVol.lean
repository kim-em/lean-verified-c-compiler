/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import VerifiedCCSpec.Frontend.Slice

/-!
# Automatic volatile objects (c-2a-iii-2d-2b)

The shape of a parameter or automatic object with a volatile part that
the third flip admits (`AutoVolTy`, R1 and R2 of the settled design):
a volatile integer of the slice, not `_Bool`, an enumerated type or
`__int128`, or a fixed positive-length array of them with `volatile`
on the element, never `const`. Its facts for the designation
invariant: no bit of such an object is `const` (`AutoVolTy.not_constAt`),
so a block of that declared type is writable at every byte where its
storage is (`Block.writableBytes_of_autoVol`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- **The automatic objects with a volatile part** the third flip admits
(R1, R2): a volatile, non-`const` integer of the slice other than
`_Bool` (`Slice.intKindOk`, which excludes `__int128`; an enumerated type
is not `.int`), or a fixed positive-length array of such objects, not
`const`. Each level has the slice's qualifiers with `volatile` admitted
(`Slice.sliceQualsAt true`), as `Slice.volObjTy` asks. Unlike
`volObjTy`, every scalar is volatile. -/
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

/-- **The parameters and automatic objects of a unit's definitions with
a volatile part have the admitted shape** (c-2a-iii-2d-2b; the narrower
fact the third flip gives, in place of `Progress.AutoNoVol`): for every
parameter and local `v` of every definition,
* (a) no subobject of `v.type` is volatile (`Progress.AutoNoVol` at
  `v`), or (b) `v.type` is an automatic volatile object (`AutoVolTy`);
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
