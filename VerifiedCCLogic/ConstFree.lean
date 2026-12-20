/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# Cells with no `const` bit

A checkable sufficient condition for `Block.WritableAt` (C17 6.7.3p6):
writable storage whose declared type has no `const` qualifier at any
depth (`objConstFree`: the type, its array element types, and, when a
structure or union is reached, every member type of the composite
table), or that has no declared type, has no `const` bit
(`Block.ConstAt`), so every byte of it may be written (`CellOK` asks
it). The library imports the specification only, so this repeats the
tests' `VerifiedCC.C.Block.constFree` (VerifiedCC/C/WritableFacts.lean).
-/

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic

/-- `t` and its array element types, to any depth, are not `const`. -/
def qtNoConst : QualType → Bool
  | .mk (.array e _) q _ => !q.const && qtNoConst e
  | .mk _ q _ => !q.const

/-- `t`, or an array element type of it at any depth, is a structure or
union type. -/
def qtReachesComp : QualType → Bool
  | .mk (.composite _) _ _ => true
  | .mk (.array e _) _ _ => qtReachesComp e
  | .mk _ _ _ => false

/-- The objects of `O` have no `const` subobject or member: its type has
none (`noConstDeep`), and, if a structure or union is reached, no member
of any composite of the table does. -/
def objConstFree (O : ObjType) : Bool :=
  qtNoConst O.type &&
    (!qtReachesComp O.type || O.comps.all fun d => d.members.all fun mb => qtNoConst mb.type)

/-- A declared type with no `const` bit by a check: none, or one that is
`objConstFree`. -/
def tyConstFree : DeclTy → Bool
  | .declared O => objConstFree O
  | .untyped | .unknown => true

/-- `t` has no `const` part in a unit of composites `cs` (`objConstFree`
of its declared type, which reads no other field). -/
def constFreeIn (cs : Array Composite) (t : QualType) : Bool :=
  qtNoConst t && (!qtReachesComp t || cs.all fun d => d.members.all fun mb => qtNoConst mb.type)

theorem tyConstFree_of_constFreeIn {T : Target} {u : Nat} {cs : Array Composite} {es : Array EnumInfo}
    {t : QualType} (h : constFreeIn cs t = true) :
    tyConstFree (.declared { target := T, unit := u, comps := cs, enums := es, type := t }) = true := h

/-- A type with no `const` at any array depth and no structure or union
is `const`-free in any unit (`Linked.declTy`'s type). -/
theorem tyConstFree_declared {T : Target} {u : Nat} {cs : Array Composite} {es : Array EnumInfo}
    {t : QualType} (h1 : qtNoConst t = true) (h2 : qtReachesComp t = false) :
    tyConstFree (.declared { target := T, unit := u, comps := cs, enums := es, type := t }) = true := by
  simp [tyConstFree, objConstFree, h1, h2]

/-- The block has no `const` bit by a check (`tyConstFree` of its
declared type). -/
def blockConstFree (blk : Block) : Bool := tyConstFree blk.ty

theorem qtNoConst_quals : ∀ {t : QualType}, qtNoConst t = true → t.quals.const = false
  | .mk (.array _ _) q _, h => by
    simp only [qtNoConst, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h.1
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by
    simp only [qtNoConst, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h

theorem qtNoConst_arrayQuals : ∀ {t : QualType}, qtNoConst t = true →
    (arrayQuals t).const = false
  | .mk (.array e _) q _, h => by
    simp only [qtNoConst, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [arrayQuals, Quals.union, qtNoConst_arrayQuals h.2, h.1, Bool.or_self]
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by simpa [qtNoConst, arrayQuals] using h

section
variable {O : ObjType}

/-- Every member type of the table is `noConstDeep`. -/
private abbrev MembersOK (O : ObjType) : Prop :=
  ∀ (c : Nat) (d : Composite) (i : Nat) (mb : Member), O.comps[c]? = some d → d.members[i]? = some mb →
    qtNoConst mb.type = true

private theorem membersOK_of (h : (O.comps.all fun d => d.members.all fun mb => qtNoConst mb.type) = true) :
    MembersOK O := by
  intro c d i mb hd hm
  rw [Array.all_eq_true] at h
  obtain ⟨hc, rfl⟩ := Array.getElem?_eq_some_iff.1 hd
  have h1 := h c hc
  rw [Array.all_eq_true] at h1
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 hm
  exact h1 i hi

/-- Along a subobject of a `constFree` type: its type is `noConstDeep`,
its inherited qualifiers not `const`, and the members are `noConstDeep`
once a composite is reached. -/
private theorem sub_constFree (hO : objConstFree O = true) {n p o t q} (h : Sub O n p o t q) :
    qtNoConst t = true ∧ q.const = false ∧ (qtReachesComp t = true → MembersOK O) := by
  simp only [objConstFree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hO
  obtain ⟨ht, hc⟩ := hO
  have hmem : qtReachesComp O.type = true → MembersOK O := fun hr => by
    rcases hc with hc | hc
    · rw [hr] at hc; cases hc
    · exact membersOK_of hc
  induction h with
  | self => exact ⟨ht, qtNoConst_quals ht, hmem⟩
  | member _ hd hm _ ih =>
    obtain ⟨-, hq, hr⟩ := ih
    have hM := hr rfl
    have hmb := hM _ _ _ _ hd hm
    refine ⟨hmb, ?_, fun _ => hM⟩
    simp only [Quals.union, qtNoConst_quals hmb, hq, Bool.or_self]
  | elem _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    obtain ⟨he, hq, hr⟩ := ih
    simp only [qtNoConst, Bool.and_eq_true] at he
    refine ⟨he.2, ?_, fun h => hr (by simpa [qtReachesComp] using h)⟩
    simp only [Quals.union, qtNoConst_quals he.2, hq, Bool.or_self]

/-- No bit of an object of a `constFree` type is `const`. -/
theorem not_constAt_of_constFree (hO : objConstFree O = true) (n j k : Nat) : ¬ C.ConstAt O n j k := by
  rintro ⟨⟨p, o, t, q, hl⟩, hall⟩
  have hq := hall p o t q hl
  have hq' : q.const = false := by
    cases hl with
    | scalar hs => exact (sub_constFree hO hs).2.1
    | bitField hs hd hm =>
      obtain ⟨-, hq₀, hr⟩ := sub_constFree hO hs
      have hmb := hr rfl _ _ _ _ hd hm
      simp only [Quals.union, qtNoConst_quals hmb, hq₀, Bool.or_self]
    | pad hs => exact (sub_constFree hO hs).2.1
    | unionRepr hs => exact (sub_constFree hO hs).2.1
    | tail =>
      simp only [objConstFree, Bool.and_eq_true] at hO
      exact qtNoConst_arrayQuals hO.1
  rw [hq] at hq'; cases hq'
end

/-- No bit of a `constFree` block is `const`. -/
theorem blockConstFree_not_constAt {blk : Block} (h : blockConstFree blk = true) (j k : Nat) : ¬ blk.ConstAt j k := by
  unfold Block.ConstAt
  unfold blockConstFree at h
  cases hty : blk.ty with
  | declared O =>
    rw [hty] at h
    exact fun ⟨_, hc⟩ => VerifiedCC.Logic.not_constAt_of_constFree h _ _ _ hc
  | untyped => exact id
  | unknown => exact id

/-- **Writable storage with no `const` part may be written**, any bits
of any bytes. -/
theorem writableAt_of_blockConstFree {blk : Block} (hw : blk.isWritable = true) (h : blockConstFree blk = true)
    (off n : Nat) (mask : Nat → BitVec 8) : blk.WritableAt off n mask :=
  ⟨hw, fun j k _ _ _ => blockConstFree_not_constAt h j k⟩

theorem writableBytes_of_blockConstFree {blk : Block} (hw : blk.isWritable = true) (h : blockConstFree blk = true)
    (off n : Nat) : blk.WritableBytes off n :=
  writableAt_of_blockConstFree hw h off n _

/-- Writability sees only a block's kind, declared type and size: a
write to its bytes, or a reveal, keeps it. -/
theorem writableAt_congr {blk₁ blk : Block} (hk : blk₁.kind = blk.kind) (ht : blk₁.ty = blk.ty)
    (hs : blk₁.size = blk.size) {off n : Nat} {mask : Nat → BitVec 8} :
    blk₁.WritableAt off n mask ↔ blk.WritableAt off n mask := by
  simp only [Block.WritableAt, Block.isWritable, Block.ConstAt, hk, ht, hs]

theorem writableBytes_congr {blk₁ blk : Block} (hk : blk₁.kind = blk.kind) (ht : blk₁.ty = blk.ty)
    (hs : blk₁.size = blk.size) {off n : Nat} : blk₁.WritableBytes off n ↔ blk.WritableBytes off n :=
  writableAt_congr hk ht hs


end VerifiedCC.Logic
