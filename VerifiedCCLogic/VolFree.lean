/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.ConstFree

/-!
# Cells with no volatile bit

A checkable sufficient condition for a block to have no volatile bit
(`Block.VolatileAt`, C17 6.7.3p7 (N1570's p6)): storage whose declared
type has no `volatile` qualifier at any depth (`objVolFree`: the type,
its array element types, and the member types of every structure or
union an object of it contains, by value or as array elements, to any
depth), or that has no declared type, has none, so no access to it
touches an object defined `volatile` (`Block.VolBits`). The `volatile`
twin of `ConstFree.lean`, with the same composites read.
-/

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic

/-- `t` and its array element types, to any depth, are not `volatile`. -/
def qtNoVol : QualType → Bool
  | .mk (.array e _) q _ => !q.volatile && qtNoVol e
  | .mk _ q _ => !q.volatile

/-- `compNoVol cs f c`: no member of composite `c` of the table `cs` is
`volatile` at any array depth, and, to `f` levels of nesting, nor is any
member of a structure or union a member contains (by value or as array
elements). An unnamed bit-field is padding, not a member (C17
6.7.2.1p12), and holds no leaf (`Leaf`), so it is skipped. Only the
composites reached from `c` are read. A nesting deeper than `f` fails
the check. -/
def compNoVol (cs : Array Composite) : Nat → Option Nat → Bool
  | _, none => true
  | 0, some _ => false
  | f + 1, some c =>
    match cs[c]? with
    | none => true
    | some d => d.members.all fun mb =>
        (mb.name.isNone && mb.bitField.isSome) || (qtNoVol mb.type && compNoVol cs f (qtComp mb.type))

/-- The objects of `O` have no `volatile` subobject or member: its type
has none (`qtNoVol`), and nor does a member of a structure or union an
object of it contains (`compNoVol`, reading only those composites). -/
def objVolFree (O : ObjType) : Bool :=
  qtNoVol O.type && compNoVol O.comps (O.comps.size + 1) (qtComp O.type)

/-- A declared type with no volatile bit by a check: none, or one that is
`objVolFree`. -/
def tyVolFree : DeclTy → Bool
  | .declared O => objVolFree O
  | .untyped | .unknown => true

/-- A type with no `volatile` at any array depth and no structure or
union is volatile-free in any unit (`Linked.declTy`'s type). -/
theorem tyVolFree_declared {T : Target} {u : Nat} {cs : Array Composite} {es : Array EnumInfo}
    {t : QualType} (h1 : qtNoVol t = true) (h2 : qtReachesComp t = false) :
    tyVolFree (.declared { target := T, unit := u, comps := cs, enums := es, type := t }) = true := by
  simp [tyVolFree, objVolFree, h1, qtComp_eq_none h2, compNoVol]

/-- `t` has no `volatile` bit in the composite table `cs` by a check:
`objVolFree` of any object type of `t` with the table `cs`. -/
def volFreeIn (cs : Array Composite) (t : QualType) : Bool :=
  qtNoVol t && compNoVol cs (cs.size + 1) (qtComp t)

/-- A type with no `volatile` at any array depth and no structure or
union is `volatile`-free in any unit. -/
theorem volFreeIn_of_noComp {cs : Array Composite} {t : QualType} (h1 : qtNoVol t = true)
    (h2 : qtReachesComp t = false) : volFreeIn cs t = true := by
  simp [volFreeIn, h1, qtComp_eq_none h2, compNoVol]

theorem tyVolFree_of_volFreeIn {T : Target} {u : Nat} {cs : Array Composite} {es : Array EnumInfo}
    {t : QualType} (h : volFreeIn cs t = true) :
    tyVolFree (.declared { target := T, unit := u, comps := cs, enums := es, type := t }) = true := h

/-- The block has no volatile bit by a check (`tyVolFree` of its
declared type). -/
def blockVolFree (blk : Block) : Bool := tyVolFree blk.ty

theorem qtNoVol_quals : ∀ {t : QualType}, qtNoVol t = true → t.quals.volatile = false
  | .mk (.array _ _) q _, h => by
    simp only [qtNoVol, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h.1
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by
    simp only [qtNoVol, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h

/-- A type with no volatile qualifier at any array depth passes none to
its innermost elements (`arrayQuals`). -/
theorem qtNoVol_arrayQuals : ∀ {t : QualType}, qtNoVol t = true →
    (arrayQuals t).volatile = false
  | .mk (.array e _) q _, h => by
    simp only [qtNoVol, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [arrayQuals, Quals.union, qtNoVol_arrayQuals h.2, h.1, Bool.or_self]
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by simpa [qtNoVol, arrayQuals] using h

section
variable {O : ObjType}

/-- A member of a composite that passes `compNoVol`, other than an
unnamed bit-field, is not `volatile` at any array depth, and the
composites it contains pass it. -/
private theorem member_of_compNoVol {cs : Array Composite} {f c : Nat} {d : Composite} {i : Nat} {mb : Member}
    (h : compNoVol cs f (some c) = true) (hd : cs[c]? = some d) (hm : d.members[i]? = some mb)
    (hn : mb.name.isSome = true ∨ mb.bitField = none) :
    qtNoVol mb.type = true ∧ ∃ f', compNoVol cs f' (qtComp mb.type) = true := by
  cases f with
  | zero => simp [compNoVol] at h
  | succ f =>
    simp only [compNoVol, hd, Array.all_eq_true] at h
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hm
    have h' := h i hi
    have hskip : (d.members[i].name.isNone && d.members[i].bitField.isSome) = false := by
      rcases hn with hn | hn
      · cases hname : d.members[i].name with
        | none => rw [hname] at hn; cases hn
        | some _ => rfl
      · simp [hn]
    simp only [hskip, Bool.false_or, Bool.and_eq_true] at h'
    exact ⟨h'.1, f, h'.2⟩

/-- Along a subobject of a `volFree` type: its type is not `volatile` at
any array depth, its inherited qualifiers not `volatile`, and the
composites it contains pass `compNoVol`. -/
theorem sub_volFree (hO : objVolFree O = true) {n p o t q} (h : Sub .empty O n p o t q) :
    qtNoVol t = true ∧ q.volatile = false ∧ ∃ f, compNoVol O.comps f (qtComp t) = true := by
  simp only [objVolFree, Bool.and_eq_true] at hO
  obtain ⟨ht, hc⟩ := hO
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact ⟨ht, qtNoVol_quals ht, _, hc⟩
  | member _ hd hm _ ih =>
    obtain ⟨-, hq, f, hf⟩ := ih
    obtain ⟨hmb, hr⟩ := member_of_compNoVol hf hd hm (.inr ‹_›)
    refine ⟨hmb, ?_, hr⟩
    simp only [Quals.union, qtNoVol_quals hmb, hq, Bool.or_self]
  | elem _ _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    obtain ⟨he, hq, hr⟩ := ih
    simp only [qtNoVol, Bool.and_eq_true] at he
    refine ⟨he.2, ?_, hr⟩
    simp only [Quals.union, qtNoVol_quals he.2, hq, Bool.or_self]

/-- No bit of an object of a `volFree` type is volatile. -/
theorem not_volatileAt_of_volFree (hO : objVolFree O = true) (n j k : Nat) : ¬ C.VolatileAt .empty O n j k := by
  rintro ⟨⟨p, o, t, q, hl⟩, hall⟩
  have hq := hall p o t q hl
  have hq' : q.volatile = false := by
    cases hl with
    | scalar hs => exact (sub_volFree hO hs).2.1
    | bitField hs hd hm hbf _ _ hhb =>
      obtain ⟨-, hq₀, f, hf⟩ := sub_volFree hO hs
      simp only [memberHasBit, hbf] at hhb
      have hmb := (member_of_compNoVol hf hd hm (.inl hhb.1)).1
      simp only [Quals.union, qtNoVol_quals hmb, hq₀, Bool.or_self]
    | pad hs => exact (sub_volFree hO hs).2.1
    | unionRepr hs => exact (sub_volFree hO hs).2.1
    | tail => rfl
  rw [hq] at hq'; cases hq'
end

/-- No bit of a `volFree` block is volatile. -/
theorem blockVolFree_not_volatileAt {blk : Block} (h : blockVolFree blk = true) (j k : Nat) :
    ¬ blk.VolatileAt j k := by
  unfold Block.VolatileAt
  unfold blockVolFree at h
  cases hty : blk.ty with
  | declared O =>
    rw [hty] at h
    exact fun ⟨_, hc⟩ => not_volatileAt_of_volFree h _ _ _ hc
  | untyped => exact id
  | unknown => exact id

/-- **No access to a `volFree` block touches a volatile bit.** -/
theorem blockVolFree_not_volBits {blk : Block} (h : blockVolFree blk = true) (off n : Nat)
    (mask : Nat → BitVec 8) : ¬ blk.VolBits off n mask :=
  fun ⟨j, k, _, _, _, hv⟩ => blockVolFree_not_volatileAt h j k hv

end VerifiedCC.Logic
