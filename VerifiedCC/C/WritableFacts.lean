/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# Writable bytes of a block with no `const` part

A checkable sufficient condition for `Block.WritableAt` (C17 6.7.3p6),
for the tests' hand-built blocks: a block of writable storage whose
declared type has no `const` qualifier at any depth (`ObjType.constFree`:
the type, its array element types, and, when a structure or union is
reached, every member type of the composite table), or that has no
declared type, has no `const` bit (`Block.ConstAt`), so every byte of it
may be written.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- `t` and its array element types, to any depth, are not `const`. -/
def QualType.noConstDeep : QualType → Bool
  | .mk (.array e _) q _ => !q.const && QualType.noConstDeep e
  | .mk _ q _ => !q.const

/-- `t`, or an array element type of it at any depth, is a structure or
union type. -/
def QualType.reachesComp : QualType → Bool
  | .mk (.composite _) _ _ => true
  | .mk (.array e _) _ _ => QualType.reachesComp e
  | .mk _ _ _ => false

/-- The objects of `O` have no `const` subobject or member: its type has
none (`noConstDeep`), and, if a structure or union is reached, no member
of any composite of the table does. -/
def ObjType.constFree (O : ObjType) : Bool :=
  QualType.noConstDeep O.type &&
    (!QualType.reachesComp O.type || O.comps.all fun d => d.members.all fun mb => QualType.noConstDeep mb.type)

/-- The block has no `const` bit by a check: no declared type, or one
that is `constFree`. -/
def Block.constFree (blk : Block) : Bool :=
  match blk.ty with
  | .declared O => O.constFree
  | .untyped | .unknown => true

theorem QualType.quals_of_noConstDeep : ∀ {t : QualType}, QualType.noConstDeep t = true → t.quals.const = false
  | .mk (.array _ _) q _, h => by
    simp only [QualType.noConstDeep, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h.1
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by
    simp only [QualType.noConstDeep, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h

theorem QualType.arrayQuals_of_noConstDeep : ∀ {t : QualType}, QualType.noConstDeep t = true →
    (arrayQuals t).const = false
  | .mk (.array e _) q _, h => by
    simp only [QualType.noConstDeep, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [arrayQuals, Quals.union, QualType.arrayQuals_of_noConstDeep h.2, h.1, Bool.or_self]
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by simpa [QualType.noConstDeep, arrayQuals] using h

section
variable {O : ObjType}

/-- Every member type of the table is `noConstDeep`. -/
private abbrev MembersOK (O : ObjType) : Prop :=
  ∀ (c : Nat) (d : Composite) (i : Nat) (mb : Member), O.comps[c]? = some d → d.members[i]? = some mb →
    QualType.noConstDeep mb.type = true

private theorem membersOK_of (h : (O.comps.all fun d => d.members.all fun mb => QualType.noConstDeep mb.type) = true) :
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
private theorem sub_constFree (hO : O.constFree = true) {n p o t q} (h : Sub O n p o t q) :
    QualType.noConstDeep t = true ∧ q.const = false ∧ (QualType.reachesComp t = true → MembersOK O) := by
  simp only [ObjType.constFree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hO
  obtain ⟨ht, hc⟩ := hO
  have hmem : QualType.reachesComp O.type = true → MembersOK O := fun hr => by
    rcases hc with hc | hc
    · rw [hr] at hc; cases hc
    · exact membersOK_of hc
  induction h with
  | self => exact ⟨ht, QualType.quals_of_noConstDeep ht, hmem⟩
  | member _ hd hm _ ih =>
    obtain ⟨-, hq, hr⟩ := ih
    have hM := hr rfl
    have hmb := hM _ _ _ _ hd hm
    refine ⟨hmb, ?_, fun _ => hM⟩
    simp only [Quals.union, QualType.quals_of_noConstDeep hmb, hq, Bool.or_self]
  | elem _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    obtain ⟨he, hq, hr⟩ := ih
    simp only [QualType.noConstDeep, Bool.and_eq_true] at he
    refine ⟨he.2, ?_, fun h => hr (by simpa [QualType.reachesComp] using h)⟩
    simp only [Quals.union, QualType.quals_of_noConstDeep he.2, hq, Bool.or_self]

/-- No bit of an object of a `constFree` type is `const`. -/
theorem not_constAt_of_constFree (hO : O.constFree = true) (n j k : Nat) : ¬ C.ConstAt O n j k := by
  rintro ⟨⟨p, o, t, q, hl⟩, hall⟩
  have hq := hall p o t q hl
  have hq' : q.const = false := by
    cases hl with
    | scalar hs => exact (sub_constFree hO hs).2.1
    | bitField hs hd hm =>
      obtain ⟨-, hq₀, hr⟩ := sub_constFree hO hs
      have hmb := hr rfl _ _ _ _ hd hm
      simp only [Quals.union, QualType.quals_of_noConstDeep hmb, hq₀, Bool.or_self]
    | pad hs => exact (sub_constFree hO hs).2.1
    | unionRepr hs => exact (sub_constFree hO hs).2.1
    | tail =>
      simp only [ObjType.constFree, Bool.and_eq_true] at hO
      exact QualType.arrayQuals_of_noConstDeep hO.1
  rw [hq] at hq'; cases hq'
end

/-- No bit of a `constFree` block is `const`. -/
theorem Block.not_constAt_of_constFree {blk : Block} (h : blk.constFree = true) (j k : Nat) : ¬ blk.ConstAt j k := by
  unfold Block.ConstAt
  unfold Block.constFree at h
  cases hty : blk.ty with
  | declared O =>
    rw [hty] at h
    exact fun ⟨_, hc⟩ => VerifiedCC.C.not_constAt_of_constFree h _ _ _ hc
  | untyped => exact id
  | unknown => exact id

/-- **Writable storage with no `const` part may be written**, any bits
of any bytes. -/
theorem Block.writableAt_of_constFree {blk : Block} (hw : blk.isWritable = true) (h : blk.constFree = true)
    (off n : Nat) (mask : Nat → BitVec 8) : blk.WritableAt off n mask :=
  ⟨hw, fun j k _ _ _ => Block.not_constAt_of_constFree h j k⟩

theorem Block.writableBytes_of_constFree {blk : Block} (hw : blk.isWritable = true) (h : blk.constFree = true)
    (off n : Nat) : blk.WritableBytes off n :=
  Block.writableAt_of_constFree hw h off n _

/-- A pointer into writable storage with no `const` part is a valid
destination for an access of no bytes (`Mem.ZeroDst`'s block check). -/
theorem Block.zeroDst_of_constFree {blk : Block} (hw : blk.isWritable = true) (h : blk.constFree = true)
    (p : Ptr) (b : BlockId) :
    blk.isWritable = true ∧ ∀ off, p = .blk b off → ¬ (off < blk.size ∧ ∀ k < 8, blk.ConstAt off k) :=
  ⟨hw, fun off _ hc => Block.not_constAt_of_constFree h off 0 (hc.2 0 (by decide))⟩

/-! ### `const` scalars -/

theorem arrayQuals_of_not_array : ∀ {t : QualType}, (∀ e l, t.ty ≠ .array e l) → arrayQuals t = t.quals
  | .mk (.array e l) _ _, h => absurd rfl (h e l)
  | .mk (.void) _ _, _ | .mk (.int _) _ _, _ | .mk (.enum _) _ _, _ | .mk (.float _) _ _, _
  | .mk (.complex _) _ _, _ | .mk (.pointer _) _ _, _ | .mk (.function _) _ _, _ | .mk (.composite _) _ _, _
  | .mk (.atomic _ _ _) _ _, _ | .mk .nullptr _ _, _ => rfl

section
variable {O : ObjType}

/-- The subobjects of a scalar object: itself alone. -/
theorem sub_of_scalar (hc : ∀ c, O.type.ty ≠ .composite c) (ha : ∀ e l, O.type.ty ≠ .array e l) {n p o t q}
    (h : Sub O n p o t q) : p = [] ∧ o = 0 ∧ t = O.type ∧ q = O.type.quals := by
  induction h with
  | self => exact ⟨rfl, rfl, rfl, rfl⟩
  | member _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (hc _)
  | elem _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)
  | famElem _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)
  | famElemIn _ _ _ _ _ _ _ _ ih => obtain ⟨-, -, h, -⟩ := ih; exact absurd (congrArg QualType.ty h).symm (ha _ _)

/-- **Every bit of a `const` scalar object is `const`**: each byte of
the type's own `s` bytes has a leaf, and every leaf of the object
carries its qualifiers (the reserved byte of a type of no bytes, the
`const` of the type). -/
theorem constAt_scalar (hc : ∀ c, O.type.ty ≠ .composite c) (ha : ∀ e l, O.type.ty ≠ .array e l) {s : Nat}
    (hs : O.size O.type.ty = some s) (hq : O.type.quals.const = true) {n j k : Nat} (hj : j < s) (hk : k < 8) :
    C.ConstAt O n j k := by
  refine ⟨⟨[], 0, O.type, O.type.quals, Leaf.scalar Sub.self hc ha hs (Nat.zero_le _) (by omega) hk⟩, ?_⟩
  intro p o t q h
  cases h with
  | scalar h => rw [(sub_of_scalar hc ha h).2.2.2]; exact hq
  | bitField h => exact absurd (congrArg QualType.ty (sub_of_scalar hc ha h).2.2.1).symm (hc _)
  | pad h => exact absurd (congrArg QualType.ty (sub_of_scalar hc ha h).2.2.1).symm (hc _)
  | unionRepr h => exact absurd (congrArg QualType.ty (sub_of_scalar hc ha h).2.2.1).symm (hc _)
  | tail => show (arrayQuals O.type).const = true; rw [arrayQuals_of_not_array ha]; exact hq
end

section
variable {O : ObjType} {e : QualType} {m : Nat} {qa : Quals} {w : Option String}

/-- The subobjects of an array of `m` scalars: itself, and its elements. -/
theorem sub_of_array1 (hO : O.type = .mk (.array e (.fixed m)) qa w) (hc : ∀ c, e.ty ≠ .composite c)
    (ha : ∀ e' l, e.ty ≠ .array e' l) {n p o t q} (h : Sub O n p o t q) :
    (t = O.type ∧ q = O.type.quals) ∨ (t = e ∧ q = e.quals.union qa) := by
  induction h with
  | self => exact .inl ⟨rfl, rfl⟩
  | member _ _ _ _ ih =>
    rcases ih with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm (hc _)
  | elem _ _ _ ih =>
    rcases ih with ⟨ht, hq⟩ | ⟨ht, -⟩
    · rw [hO] at ht hq; cases ht; exact .inr ⟨rfl, by rw [hq]; rfl⟩
    · exact absurd (congrArg QualType.ty ht).symm (ha _ _)
  | famElem _ _ _ _ ih =>
    rcases ih with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm (ha _ _)
  | famElemIn _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm (ha _ _)

/-- **Every bit of an array of `const` scalars is `const`**, each byte of
its `m` elements of `sz` bytes. -/
theorem constAt_array1 (hO : O.type = .mk (.array e (.fixed m)) qa w) (hc : ∀ c, e.ty ≠ .composite c)
    (ha : ∀ e' l, e.ty ≠ .array e' l) {sz : Nat} (hs : O.size e.ty = some sz) (hq : e.quals.const = true)
    {n j k : Nat} (hj : j < m * sz) (hk : k < 8) : C.ConstAt O n j k := by
  have hsz : 0 < sz := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  have h0 : Sub O n [] 0 (.mk (.array e (.fixed m)) qa w) qa := by
    have := @Sub.self O n; rw [hO] at this; exact this
  have hi : j / sz < m := (Nat.div_lt_iff_lt_mul hsz).2 hj
  refine ⟨⟨_, _, _, _, Leaf.scalar (Sub.elem h0 hi hs) hc ha hs (by simpa using Nat.div_mul_le_self j sz)
    (by simpa using Nat.lt_div_mul_add (a := j) hsz) hk⟩, ?_⟩
  have hu : (e.quals.union qa).const = true := by simp [Quals.union, hq]
  intro p o t q h
  cases h with
  | scalar h _ hna =>
    rcases sub_of_array1 hO hc ha h with ⟨ht, -⟩ | ⟨-, rfl⟩
    · rw [ht, hO] at hna; exact absurd rfl (hna _ _)
    · exact hu
  | bitField h =>
    rcases sub_of_array1 hO hc ha h with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm (hc _)
  | pad h =>
    rcases sub_of_array1 hO hc ha h with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm (hc _)
  | unionRepr h =>
    rcases sub_of_array1 hO hc ha h with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm (hc _)
  | tail =>
    show (arrayQuals O.type).const = true
    rw [hO]; simp only [arrayQuals]; rw [arrayQuals_of_not_array ha]; exact hu
end

/-- Every bit of the bytes of a block of a `const` scalar declared type
is `const`. -/
theorem Block.constAt_scalar {blk : Block} {O : ObjType} (hty : blk.ty = .declared O)
    (hc : ∀ c, O.type.ty ≠ .composite c) (ha : ∀ e l, O.type.ty ≠ .array e l) {s : Nat}
    (hs : O.size O.type.ty = some s) (hq : O.type.quals.const = true) {j k : Nat} (hj : j < s) (hjb : j < blk.size)
    (hk : k < 8) : blk.ConstAt j k := by
  unfold Block.ConstAt; rw [hty]; exact ⟨hjb, VerifiedCC.C.constAt_scalar hc ha hs hq hj hk⟩

theorem byte255_bit {k : Nat} (hk : k < 8) : (255 : BitVec 8).getLsbD k = true := by
  have : ∀ k < 8, (255 : BitVec 8).getLsbD k = true := by decide
  exact this k hk

/-- A store of any positive number of bytes into a block whose bit `k`
of byte `j` among them is `const` is refused (`Block.WritableBytes`). -/
theorem Block.not_writableBytes_of_constAt {blk : Block} {off n j k : Nat} (h1 : off ≤ j) (h2 : j < off + n)
    (hk : k < 8) (hc : blk.ConstAt j k) : ¬ blk.WritableBytes off n := fun ⟨_, h⟩ =>
  h j k h1 h2 (byte255_bit hk) hc

end VerifiedCC.C

/-- Closes `blk.WritableBytes off n` for a concrete block of writable
storage with no `const` part (`Block.writableBytes_of_constFree`). -/
macro "writable_bytes" : tactic =>
  `(tactic| exact VerifiedCC.C.Block.writableBytes_of_constFree (by decide) (by decide +kernel) _ _)

/-- Closes `Mem.ZeroDst`'s block check for a concrete block of writable
storage with no `const` part (`Block.zeroDst_of_constFree`). -/
macro "zero_dst" : tactic =>
  `(tactic| exact VerifiedCC.C.Block.zeroDst_of_constFree (by decide) (by decide +kernel) _ _)

/-- Closes `blk.BFWritable bf o` for a concrete block of writable storage
with no `const` part (`Block.writableAt_of_constFree`). -/
macro "bf_writable" : tactic =>
  `(tactic| exact VerifiedCC.C.Block.writableAt_of_constFree (by decide) (by decide +kernel) _ _ _)
