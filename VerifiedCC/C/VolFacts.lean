/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.ConstCover
import VerifiedCC.C.WritableFacts
import VerifiedCCSpec.C.Expr

/-!
# Volatile bits of the tests' blocks, by a check

Checkable sufficient conditions for `C.VolatileAt` and its negation (C17
6.7.3p7, N1570's p6: a bit is volatile when every leaf holding it is,
`C.Leaf`), for the tests' hand-built blocks, and through them for
`Block.VolBits` and its negation.

The subobjects of an object (`C.Sub`) are found level by level
(`level`): the object, then the members and elements of each subobject
of the level before. The walk over-approximates the elements of an
array of unknown size (all those that start in the object), so every
`Sub` subobject is in the level of its path's length (`mem_level`). When
some level is empty, every leaf comes from a subobject of an earlier
level, so a property of every leaf holding a bit is checked by asking
it of each subobject of those levels that could make one (`leafOK`,
`allLeafB`), and of a type of no bytes (`tailOK`). A bit has a leaf by
`Compile.coversB` (`Proof.CStep.hasLeaf_of_coversB`).
-/

namespace VerifiedCC.C.VolFacts

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- A subobject as the walk finds it: its offset, type and inherited
qualifiers (`Sub`'s, without the path). -/
abbrev Item := Nat × QualType × Quals

/-- The members (not bit-fields) and elements of a subobject: every
element of an array of fixed length, and every element of an array of
unknown size that starts in the `n` bytes (more than `Sub.famElem` and
`Sub.famElemIn` give). -/
def children (O : ObjType) (n : Nat) : Item → List Item
  | (o, .mk (.composite c) _ _, q) =>
    match O.comps[c]? with
    | some d => d.members.toList.filterMap fun mb =>
        if mb.bitField.isNone then some (o + mb.offset, mb.type, mb.type.quals.union q) else none
    | none => []
  | (o, .mk (.array e (.fixed k)) _ _, q) =>
    match O.size e.ty with
    | some sz => (List.range k).map fun i => (o + i * sz, e, e.quals.union q)
    | none => []
  | (o, .mk (.array e .incomplete) _ _, q) =>
    match O.size e.ty with
    | some sz => (List.range (n + 1)).map fun i => (o + i * sz, e, e.quals.union q)
    | none => []
  | _ => []

/-- The subobjects at depth `d`: the object at depth 0, the children of
those at depth `d` at `d + 1`. -/
def level (O : ObjType) (n : Nat) : Nat → List Item
  | 0 => [(0, O.type, O.type.quals)]
  | d + 1 => (level O n d).flatMap (children O n)

/-- **Completeness of the walk.** Every subobject is in the level of its
path's length. -/
theorem mem_level {O : ObjType} {n : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType} {q : Quals}
    (h : Sub O n p o t q) : (o, t, q) ∈ level O n p.length := by
  induction h with
  | self => simp [level]
  | @member p o c qc w q d i mb _ hd hm hbf ih =>
    simp only [List.length_append, List.length_singleton, level, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    simp only [children, hd, List.mem_filterMap]
    refine ⟨mb, Array.mem_toList_iff.2 (Array.mem_of_getElem? hm), ?_⟩
    simp [hbf]
  | @elem p o e k qa w q i sz _ hi hsz ih =>
    simp only [List.length_append, List.length_singleton, level, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    simp only [children, hsz, List.mem_map, List.mem_range]
    exact ⟨i, hi, rfl⟩
  | @famElem p o e qa w q i sz _ hsz hle _ ih =>
    simp only [List.length_append, List.length_singleton, level, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    simp only [children, hsz, List.mem_map, List.mem_range]
    rcases Nat.eq_zero_or_pos sz with h0 | h0
    · subst h0; exact ⟨0, by omega, by simp⟩
    · exact ⟨i, by have := Nat.le_mul_of_pos_right (i + 1) h0; omega, rfl⟩
  | @famElemIn p o e qa w q i sz p' c j o' qc w' q' d _ _ _ _ hsz hle _ _ ih =>
    simp only [List.length_append, List.length_singleton, level, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    simp only [children, hsz, List.mem_map, List.mem_range]
    rcases Nat.eq_zero_or_pos sz with h0 | h0
    · subst h0; exact ⟨0, by omega, by simp⟩
    · exact ⟨i, by have := Nat.le_mul_of_pos_right (i + 1) h0; omega, rfl⟩

theorem level_nil {O : ObjType} {n D : Nat} (h : level O n D = []) : ∀ m, level O n (D + m) = []
  | 0 => h
  | m + 1 => by simp [level, level_nil h m]

/-- Below an empty level, every subobject is in an earlier one. -/
theorem sub_lt {O : ObjType} {n D : Nat} (hD : level O n D = []) {p : List SubobjectStep} {o : Nat}
    {t : QualType} {q : Quals} (h : Sub O n p o t q) : p.length < D ∧ (o, t, q) ∈ level O n p.length := by
  have hm := mem_level h
  refine ⟨Nat.lt_of_not_le fun hc => ?_, hm⟩
  obtain ⟨m, hm'⟩ := Nat.exists_eq_add_of_le hc
  rw [hm', level_nil hD] at hm
  simp at hm

/-- `memberHasBit`, as a check. -/
def memberHasBitB (O : ObjType) (mb : Member) (j k : Nat) : Bool :=
  match mb.bitField with
  | some bf => mb.name.isSome && decide (bf.unitOffset * 8 + bf.bitPos ≤ j * 8 + k) &&
      decide (j * 8 + k < bf.unitOffset * 8 + bf.bitPos + bf.width)
  | none =>
    match O.size mb.type.ty with
    | some s => decide (mb.offset ≤ j) && decide (j < mb.offset + s)
    | none => false

theorem memberHasBit_iff {O : ObjType} {mb : Member} {j k : Nat} :
    memberHasBit O mb j k ↔ memberHasBitB O mb j k = true := by
  unfold memberHasBit memberHasBitB
  rcases hb : mb.bitField with _ | bf
  · rcases hs : O.size mb.type.ty with _ | s <;> simp
  · simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Every leaf the subobject `it` would make at bit `k` of byte `j` has
qualifiers satisfying `P`: a scalar's (`Leaf.scalar`), a bit-field's of
a structure or union (`Leaf.bitField`), a structure's padding
(`Leaf.pad`) or a union's representation (`Leaf.unionRepr`). -/
def leafOK (P : Quals → Bool) (O : ObjType) (j k : Nat) : Item → Bool
  | (o, .mk (.composite c) _ _, q) =>
    match O.comps[c]? with
    | some d =>
      (d.members.toList.all fun mb => match mb.bitField with
        | some _ => !(decide (o ≤ j) && decide (k < 8) && memberHasBitB O mb (j - o) k) || P (mb.type.quals.union q)
        | none => true) &&
      (!(decide (o ≤ j) && decide (j < o + d.size) && decide (k < 8)) ||
        (if d.isUnion then
          !(d.members.toList.any fun mb => (mb.name.isSome || mb.bitField.isNone) && !memberHasBitB O mb (j - o) k) || P q
        else (d.members.toList.any fun mb => memberHasBitB O mb (j - o) k) || P q))
    | none => true
  | (_, .mk (.array _ _) _ _, _) => true
  | (o, .mk ty _ _, q) =>
    match O.size ty with
    | some s => !(decide (o ≤ j) && decide (j < o + s) && decide (k < 8)) || P q
    | none => true

/-- The leaf of a type of no bytes (`Leaf.tail`) satisfies `P`, if there
is one. -/
def tailOK (P : Quals → Bool) (O : ObjType) (n j k : Nat) : Bool :=
  match O.size O.type.ty with
  | some 0 => !(decide (j < n) && decide (k < 8)) || P { const := (arrayQuals O.type).const }
  | _ => true

/-- Every leaf holding bit `k` of byte `j` of an object of type `O.type`
and `n` bytes has qualifiers satisfying `P`, as checked over the levels
of the walk below `D`, the first empty one. -/
def allLeafB (P : Quals → Bool) (O : ObjType) (n j k D : Nat) : Bool :=
  (level O n D).isEmpty && (List.range D).all (fun d => (level O n d).all (leafOK P O j k)) && tailOK P O n j k

/-- **Soundness of `allLeafB`.** -/
theorem leaf_of_allLeafB {P : Quals → Bool} {O : ObjType} {n j k D : Nat} (h : allLeafB P O n j k D = true)
    {p : List SubobjectStep} {o : Nat} {t : QualType} {q : Quals} (hl : Leaf O n j k p o t q) : P q = true := by
  simp only [allLeafB, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hD, hall⟩, htail⟩ := h
  have chk : ∀ {p o t q}, Sub O n p o t q → leafOK P O j k (o, t, q) = true := fun hs =>
    let ⟨hlt, hm⟩ := sub_lt hD hs
    hall _ hlt _ hm
  cases hl with
  | scalar hs hnc hna hsz hoj hjs hk =>
    have hc := chk hs
    rcases t with ⟨ty, qt, w⟩
    cases ty with
    | composite c => exact absurd rfl (hnc c)
    | array e l => exact absurd rfl (hna e l)
    | _ =>
      simp only [QualType.ty] at hsz
      simp only [leafOK, hsz, hoj, hjs, hk, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at hc
      exact hc
  | @bitField p o c qc w q d i mb bf j k hs hd hm hbf hk hoj hmh =>
    have hc := chk hs
    simp only [leafOK, hd, Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.1 mb (Array.mem_toList_iff.2 (Array.mem_of_getElem? hm))
    have hmh' := memberHasBit_iff.1 hmh
    revert this
    split
    · simp [hoj, hk, hmh']
    · rename_i hbf'; rw [hbf] at hbf'; cases hbf'
  | @pad p o c qc w q d j k hs hd hu hoj hjs hk hno =>
    have hc := chk hs
    simp only [leafOK, hd, Bool.and_eq_true, hu, hoj, hjs, hk, decide_true, Bool.and_true, Bool.not_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc.2 with ⟨mb, hmb, hh⟩ | hq
    · exact absurd (memberHasBit_iff.2 hh) (hno _ (Array.mem_toList_iff.1 hmb))
    · exact hq
  | @unionRepr p o c qc w q d mb j k hs hd hu hoj hjs hk hmb hn hno =>
    have hb : memberHasBitB O mb (j - o) k = false := by
      cases hx : memberHasBitB O mb (j - o) k with
      | false => rfl
      | true => exact absurd (memberHasBit_iff.2 hx) hno
    have hany : (d.members.toList.any fun mb => (mb.name.isSome || mb.bitField.isNone) &&
        !memberHasBitB O mb (j - o) k) = true :=
      List.any_eq_true.2 ⟨mb, Array.mem_toList_iff.2 hmb, by rcases hn with hn | hn <;> simp [hn, hb]⟩
    have hc := chk hs
    simp only [leafOK, hd, Bool.and_eq_true, hu, hoj, hjs, hk, hany, decide_true, Bool.and_true, Bool.not_true,
      Bool.false_or, ↓reduceIte] at hc
    exact hc.2
  | tail hs hj hk =>
    simp only [tailOK, hs, hj, hk, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at htail
    exact htail

/-- A bit some leaf holds is volatile when every leaf holding it is, as
checked. -/
theorem volatileAt_of_allLeafB {O : ObjType} {n j k D : Nat} (hl : HasLeaf O n j k)
    (h : allLeafB (·.volatile) O n j k D = true) : VolatileAt O n j k :=
  ⟨hl, fun _ _ _ _ hl' => leaf_of_allLeafB h hl'⟩

/-- A bit no leaf of which is volatile, as checked, is not volatile. -/
theorem not_volatileAt_of_allLeafB {O : ObjType} {n j k D : Nat}
    (h : allLeafB (!·.volatile) O n j k D = true) : ¬ VolatileAt O n j k := by
  rintro ⟨⟨p, o, t, q, hl⟩, hall⟩
  have h1 := leaf_of_allLeafB h hl
  rw [hall p o t q hl] at h1
  cases h1

/-- A bit held by a leaf that is not volatile is not volatile. -/
theorem not_volatileAt_of_leaf {O : ObjType} {n j k : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType}
    {q : Quals} (hl : Leaf O n j k p o t q) (hq : q.volatile = false) : ¬ VolatileAt O n j k := by
  rintro ⟨-, hall⟩
  rw [hall p o t q hl] at hq
  cases hq


/-! ### A scalar leaf, found

For a bit some leaves of which are volatile and some not (a byte of a
union of a volatile and a non-volatile member), a leaf that is not: the
walk below finds only subobjects (the object, members of structures and
unions, elements of arrays of fixed length), with their paths, so every
one it finds is a `Sub` subobject (`sub_of_plevel`). -/

/-- A subobject with its path. -/
abbrev PItem := List SubobjectStep × Nat × QualType × Quals

/-- The members (not bit-fields) and the elements of an array of fixed
length of a subobject, with their paths. -/
def pchildren (O : ObjType) : PItem → List PItem
  | (p, o, .mk (.composite c) _ _, q) =>
    match O.comps[c]? with
    | some d => (List.range d.members.size).filterMap fun i =>
        match d.members[i]? with
        | some mb => if mb.bitField.isNone then some (p ++ [.member c i], o + mb.offset, mb.type, mb.type.quals.union q)
          else none
        | none => none
    | none => []
  | (p, o, .mk (.array e (.fixed k)) _ _, q) =>
    match O.size e.ty with
    | some sz => (List.range k).map fun i => (p ++ [.element i], o + i * sz, e, e.quals.union q)
    | none => []
  | _ => []

def plevel (O : ObjType) : Nat → List PItem
  | 0 => [([], 0, O.type, O.type.quals)]
  | d + 1 => (plevel O d).flatMap (pchildren O)

/-- **Soundness of the walk.** -/
theorem sub_of_plevel {O : ObjType} {n : Nat} :
    ∀ {d : Nat} {it : PItem}, it ∈ plevel O d → Sub O n it.1 it.2.1 it.2.2.1 it.2.2.2
  | 0, it, h => by simp only [plevel, List.mem_singleton] at h; subst h; exact Sub.self
  | d + 1, it, h => by
    simp only [plevel, List.mem_flatMap] at h
    obtain ⟨⟨p, o, ⟨ty, qt, w⟩, q⟩, hpar, hit⟩ := h
    have hs : Sub O n p o (.mk ty qt w) q := sub_of_plevel hpar
    cases ty with
    | composite c =>
      simp only [pchildren] at hit
      split at hit
      · rename_i dc hd
        simp only [List.mem_filterMap, List.mem_range] at hit
        obtain ⟨i, -, hi⟩ := hit
        split at hi
        · rename_i mb hm
          split at hi
          · rename_i hbf
            cases hi
            exact Sub.member hs hd hm (Option.isNone_iff_eq_none.1 hbf)
          · cases hi
        · cases hi
      · cases hit
    | array e l =>
      cases l with
      | fixed k =>
        simp only [pchildren] at hit
        split at hit
        · rename_i sz hsz
          simp only [List.mem_map, List.mem_range] at hit
          obtain ⟨i, hi, rfl⟩ := hit
          exact Sub.elem hs hi hsz
        · cases hit
      | _ => simp [pchildren] at hit
    | _ => simp [pchildren] at hit

/-- A type with no members or elements: a scalar leaf's. -/
def isScalarTy : CType → Bool
  | .composite _ => false
  | .array _ _ => false
  | _ => true

/-- The subobject is a scalar whose bytes hold bit `k` of byte `j`, with
qualifiers satisfying `P`. -/
def scalarLeafAt (P : Quals → Bool) (O : ObjType) (j k : Nat) : PItem → Bool
  | (_, o, t, q) =>
    isScalarTy t.ty && (match O.size t.ty with
      | some s => decide (o ≤ j) && decide (j < o + s) && decide (k < 8)
      | none => false) && P q

/-- Some scalar leaf holding bit `k` of byte `j`, among the subobjects of
the walk's levels to `D`, has qualifiers satisfying `P`. -/
def exLeafB (P : Quals → Bool) (O : ObjType) (j k D : Nat) : Bool :=
  (List.range (D + 1)).any fun d => (plevel O d).any (scalarLeafAt P O j k)

theorem leaf_of_exLeafB {P : Quals → Bool} {O : ObjType} {n j k D : Nat} (h : exLeafB P O j k D = true) :
    ∃ p o t q, Leaf O n j k p o t q ∧ P q = true := by
  simp only [exLeafB, List.any_eq_true, List.mem_range] at h
  obtain ⟨d, -, ⟨p, o, t, q⟩, hm, hl⟩ := h
  have hs : Sub O n p o t q := sub_of_plevel hm
  simp only [scalarLeafAt, Bool.and_eq_true] at hl
  obtain ⟨⟨hsc, hsz⟩, hP⟩ := hl
  split at hsz
  · rename_i s hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    obtain ⟨⟨hoj, hjs⟩, hk⟩ := hsz
    refine ⟨p, o, t, q, Leaf.scalar hs (fun c hc => ?_) (fun e l hc => ?_) hs' hoj hjs hk, hP⟩
    · rw [hc] at hsc; cases hsc
    · rw [hc] at hsc; cases hsc
  · cases hsz

/-! ### Blocks -/

/-- The depth of the tests' types the block checks walk to. -/
def volDepth : Nat := 8

/-- Bit `k` of byte `j` of the block is volatile by its declared type,
as checked: it has a leaf (`Compile.coversB`, to depth `volDepth`) and every
leaf holding it is volatile. -/
def _root_.VerifiedCC.C.Block.volAtB (blk : Block) (j k : Nat)  : Bool :=
  match blk.ty with
  | .declared O =>
    decide (j < blk.size) && decide (k < 8) && Compile.coversB O.target O.comps volDepth O.type &&
      (match objSize O.target O.comps O.type.ty with | some s => decide (j < s) | none => false) &&
      allLeafB (·.volatile) O blk.size j k volDepth
  | .untyped | .unknown => false

theorem _root_.VerifiedCC.C.Block.volatileAt_of_volAtB {blk : Block} {j k : Nat} (h : blk.volAtB j k = true) :
    blk.VolatileAt j k := by
  unfold Block.volAtB at h
  unfold Block.VolatileAt
  split at h
  · rename_i O hO
    rw [hO]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hj, hk⟩, hcov⟩, hs⟩, hall⟩ := h
    split at hs
    · rename_i s hsz
      simp only [decide_eq_true_eq] at hs
      exact ⟨hj, volatileAt_of_allLeafB
        (Proof.CStep.hasLeaf_of_coversB rfl rfl volDepth hcov Sub.self hsz j k (Nat.zero_le _) (by omega) hk) hall⟩
    · cases hs
  · cases h
  · cases h

/-- Some leaf holding bit `k` of byte `j` of the block is not volatile
(every one, or a scalar one found), as checked (or the byte is out of
the block, or the block has no declared type). -/
def _root_.VerifiedCC.C.Block.noVolAtB (blk : Block) (j k : Nat)  : Bool :=
  match blk.ty with
  | .declared O => !decide (j < blk.size) || allLeafB (!·.volatile) O blk.size j k volDepth ||
      exLeafB (!·.volatile) O j k volDepth
  | .untyped | .unknown => true

theorem _root_.VerifiedCC.C.Block.not_volatileAt_of_noVolAtB {blk : Block} {j k : Nat}
    (h : blk.noVolAtB j k = true) : ¬ blk.VolatileAt j k := by
  unfold Block.noVolAtB at h
  unfold Block.VolatileAt
  split at h
  · rename_i O hO
    rw [hO]
    rintro ⟨hj, hv⟩
    simp only [hj, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact not_volatileAt_of_allLeafB h hv
    · obtain ⟨p, o, t, q, hl, hq⟩ := leaf_of_exLeafB (n := blk.size) h
      exact not_volatileAt_of_leaf hl (by simpa using hq) hv
  · rename_i hO; rw [hO]; exact id
  · rename_i hO; rw [hO]; exact id

/-- A block's volatile bits are its declared type's and size's. -/
theorem _root_.VerifiedCC.C.Block.volatileAt_of_ty {blk blk' : Block} {j k : Nat} (hty : blk.ty = blk'.ty)
    (hs : blk.size = blk'.size) (h : blk'.VolatileAt j k) : blk.VolatileAt j k := by
  unfold Block.VolatileAt at *; rw [hty, hs]; exact h

/-- No bit `mask j` of a byte `j` in `[off, off + n)` of the block is
volatile, as checked byte by byte and bit by bit. -/
def _root_.VerifiedCC.C.Block.noVolBitsB (blk : Block) (off n : Nat) (mask : Nat → BitVec 8) : Bool :=
  (List.range n).all fun i => (List.range 8).all fun k => !(mask (off + i)).getLsbD k || blk.noVolAtB (off + i) k

/-- **No volatile bit is touched**, as checked (`Block.VolBits`). -/
theorem _root_.VerifiedCC.C.Block.not_volBits_of_noVolBitsB {blk : Block} {off n : Nat} {mask : Nat → BitVec 8}
    (h : blk.noVolBitsB off n mask = true) : ¬ blk.VolBits off n mask := by
  rintro ⟨j, k, h1, h2, hm, hv⟩
  simp only [Block.noVolBitsB, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  have hk : k < 8 := BitVec.lt_of_getLsbD hm
  rcases h (j - off) (by omega) k hk with h' | h'
  · rw [show off + (j - off) = j by omega, hm] at h'; cases h'
  · rw [show off + (j - off) = j by omega] at h'
    exact Block.not_volatileAt_of_noVolAtB h' hv

/-- A byte access touches all eight bits of byte `j`. -/
theorem getLsbD_255 {k : Nat} (hk : k < 8) : (255 : BitVec 8).getLsbD k = true := by
  revert k; decide

/-- **A volatile bit is touched**: bit `k` of byte `j`, in the access
and its mask, volatile as checked. -/
theorem _root_.VerifiedCC.C.Block.volBits_of_volAtB {blk : Block} {off n : Nat} {mask : Nat → BitVec 8}
    (j k : Nat) (h1 : off ≤ j) (h2 : j < off + n) (hm : (mask j).getLsbD k = true)
    (h : blk.volAtB j k = true) : blk.VolBits off n mask :=
  ⟨j, k, h1, h2, hm, Block.volatileAt_of_volAtB h⟩

/-- **A byte access touches a volatile bit**: some bit of byte `j`, in
the access, volatile as checked (bit 0). -/
theorem _root_.VerifiedCC.C.Block.volBits_255 {blk : Block} {off n : Nat} (j : Nat) (h1 : off ≤ j)
    (h2 : j < off + n) (h : blk.volAtB j 0 = true) : blk.VolBits off n (fun _ => 255) :=
  Block.volBits_of_volAtB j 0 h1 h2 (getLsbD_255 (by decide)) h

/-! ### Types with no volatile part

As `WritableFacts`' `constFree`, for `volatile`: an object whose type has
no volatile qualifier at any depth (the type, its array element types,
and the member types of every structure or union it contains) has no
volatile bit, at any byte. -/

/-- `t` and its array element types, to any depth, are not volatile. -/
def noVolDeep : QualType → Bool
  | .mk (.array e _) q _ => !q.volatile && noVolDeep e
  | .mk _ q _ => !q.volatile

/-- No member of composite `c` of `cs` is volatile at any array depth,
nor, to `f` levels of nesting, any member of a structure or union a
member contains. -/
def noVolIn (cs : Array Composite) : Nat → Option Nat → Bool
  | _, none => true
  | 0, some _ => false
  | f + 1, some c =>
    match cs[c]? with
    | none => true
    | some d => d.members.toList.all fun mb => noVolDeep mb.type && noVolIn cs f (QualType.compOf mb.type)

/-- The objects of `O` have no volatile subobject or member. -/
def volFreeO (O : ObjType) : Bool :=
  noVolDeep O.type && noVolIn O.comps (O.comps.size + 1) (QualType.compOf O.type)

/-- The block has no volatile bit by a check: no declared type, or one
that is `volFreeO`. -/
def _root_.VerifiedCC.C.Block.volFree (blk : Block) : Bool :=
  match blk.ty with
  | .declared O => volFreeO O
  | .untyped | .unknown => true

theorem quals_of_noVolDeep : ∀ {t : QualType}, noVolDeep t = true → t.quals.volatile = false
  | .mk (.array _ _) q _, h => by
    simp only [noVolDeep, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h.1
  | .mk (.void) _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk (.atomic _ _ _) _ _, h | .mk .nullptr _ _, h => by
    simp only [noVolDeep, Bool.not_eq_eq_eq_not, Bool.not_true] at h; exact h

private theorem member_of_noVolIn {cs : Array Composite} {f c : Nat} {d : Composite} {i : Nat} {mb : Member}
    (h : noVolIn cs f (some c) = true) (hd : cs[c]? = some d) (hm : d.members[i]? = some mb) :
    noVolDeep mb.type = true ∧ ∃ f', noVolIn cs f' (QualType.compOf mb.type) = true := by
  cases f with
  | zero => simp [noVolIn] at h
  | succ f =>
    simp only [noVolIn, hd, List.all_eq_true, Bool.and_eq_true] at h
    have := h mb (Array.mem_toList_iff.2 (Array.mem_of_getElem? hm))
    exact ⟨this.1, f, this.2⟩

private theorem sub_volFree {O : ObjType} (hO : volFreeO O = true) {n p o t q} (h : Sub O n p o t q) :
    noVolDeep t = true ∧ q.volatile = false ∧ ∃ f, noVolIn O.comps f (QualType.compOf t) = true := by
  simp only [volFreeO, Bool.and_eq_true] at hO
  obtain ⟨ht, hc⟩ := hO
  induction h with
  | self => exact ⟨ht, quals_of_noVolDeep ht, _, hc⟩
  | member _ hd hm _ ih =>
    obtain ⟨-, hq, f, hf⟩ := ih
    obtain ⟨hmb, hr⟩ := member_of_noVolIn hf hd hm
    refine ⟨hmb, ?_, hr⟩
    simp only [Quals.union, quals_of_noVolDeep hmb, hq, Bool.or_self]
  | elem _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih =>
    obtain ⟨he, hq, hr⟩ := ih
    simp only [noVolDeep, Bool.and_eq_true] at he
    refine ⟨he.2, ?_, hr⟩
    simp only [Quals.union, quals_of_noVolDeep he.2, hq, Bool.or_self]

/-- No bit of an object of a `volFreeO` type is volatile. -/
theorem not_volatileAt_of_volFree {O : ObjType} (hO : volFreeO O = true) (n j k : Nat) : ¬ VolatileAt O n j k := by
  rintro ⟨⟨p, o, t, q, hl⟩, hall⟩
  have hq := hall p o t q hl
  have hq' : q.volatile = false := by
    cases hl with
    | scalar hs => exact (sub_volFree hO hs).2.1
    | bitField hs hd hm =>
      obtain ⟨-, hq₀, f, hf⟩ := sub_volFree hO hs
      have hmb := (member_of_noVolIn hf hd hm).1
      simp only [Quals.union, quals_of_noVolDeep hmb, hq₀, Bool.or_self]
    | pad hs => exact (sub_volFree hO hs).2.1
    | unionRepr hs => exact (sub_volFree hO hs).2.1
    | tail => rfl
  rw [hq] at hq'; cases hq'

/-- No bit of a `volFree` block is volatile. -/
theorem _root_.VerifiedCC.C.Block.not_volatileAt_of_volFree {blk : Block} (h : blk.volFree = true) (j k : Nat) :
    ¬ blk.VolatileAt j k := by
  unfold Block.VolatileAt
  unfold Block.volFree at h
  cases hty : blk.ty with
  | declared O =>
    rw [hty] at h
    exact fun ⟨_, hc⟩ => VerifiedCC.C.VolFacts.not_volatileAt_of_volFree h _ _ _ hc
  | untyped => exact id
  | unknown => exact id

/-- **A block with no volatile part has no volatile bit to touch**, at
any offset, whatever the mask. -/
theorem _root_.VerifiedCC.C.Block.not_volBits_of_volFree {blk : Block} (h : blk.volFree = true) (off n : Nat)
    (mask : Nat → BitVec 8) : ¬ blk.VolBits off n mask :=
  fun ⟨j, k, _, _, _, hv⟩ => Block.not_volatileAt_of_volFree h j k hv

/-- **No range of a named object's volatile subobjects meets a volatile
bit of the access** (`VolTouch`'s designated case), as checked range by
range. -/
theorem not_range_volBits {rs : List (Nat × Nat)} {blk : Block} {lo off n : Nat} {mask : Nat → BitVec 8}
    (h : rs.all (fun r => blk.noVolBitsB (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) mask) = true) :
    ¬ ∃ r ∈ rs, blk.VolBits (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) mask := by
  rintro ⟨r, hr, hv⟩
  simp only [List.all_eq_true] at h
  exact Block.not_volBits_of_noVolBitsB (h r hr) hv

/-! ### Aggregate candidates (`Block.VolAggAt`)

`Block.VolAggAt` asks of the subobjects at an access (`Sub`): of every
one, through the walk without paths (`allSubB`, by `sub_lt`), and of
some one, through the walk with paths (`exSubB`, by `sub_of_plevel`).
Compatibility (`Linked.CompatTy`) within one unit is shown with the
relation of each entry to itself (`idRel`, `compatTy_of_check`) and
refuted, for structures and unions, by their entries (`mayCompat`). -/

/-- Every subobject satisfies `P`, by the walk: level `D` is empty and
every item of the levels before it satisfies `P`. -/
def allSubB (P : Item → Bool) (O : ObjType) (n D : Nat) : Bool :=
  (level O n D).isEmpty && (List.range D).all fun d => (level O n d).all P

theorem sub_of_allSubB {P : Item → Bool} {O : ObjType} {n D : Nat} (h : allSubB P O n D = true)
    {p : List SubobjectStep} {o : Nat} {t : QualType} {q : Quals} (hs : Sub O n p o t q) : P (o, t, q) = true := by
  simp only [allSubB, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.mem_range] at h
  obtain ⟨hD, hall⟩ := h
  obtain ⟨hlt, hm⟩ := sub_lt hD hs
  exact hall _ hlt _ hm

/-- Some subobject the walk with paths finds, at depth below `D`,
satisfies `P`. -/
def exSubB (P : Item → Bool) (O : ObjType) (D : Nat) : Bool :=
  (List.range D).any fun d => (plevel O d).any fun it => P it.2

theorem sub_of_exSubB {P : Item → Bool} {O : ObjType} {D : Nat} (n : Nat) (h : exSubB P O D = true) :
    ∃ p o t q, Sub O n p o t q ∧ P (o, t, q) = true := by
  simp only [exSubB, List.any_eq_true, List.mem_range] at h
  obtain ⟨d, -, it, hit, hp⟩ := h
  exact ⟨_, _, _, _, sub_of_plevel hit, hp⟩

/-- Types that may be compatible: structures or unions only when they
are the same entry (within one unit, `Linked.CompatBy`). -/
def mayCompat : CType → CType → Bool
  | .composite a, .composite b => a == b
  | .composite _, _ => false
  | _, .composite _ => false
  | _, _ => true

theorem mayCompat_of_compatTy {L : Linked} {u : Nat} {t₁ t₂ : CType} (h : L.CompatTy u u t₁ t₂) :
    mayCompat t₁ t₂ = true := by
  obtain ⟨R, -, hid, h⟩ := h
  cases t₁ <;> cases t₂ <;> simp only [mayCompat, tyCompatIn, Bool.false_eq_true] at h ⊢ <;>
    first | rfl | exact h.elim | exact beq_iff_eq.2 (hid rfl _ _ h)

/-- Each entry of a table of `n` related to itself only. -/
def idRel (n : Nat) : Nat → Nat → Bool := fun a b => a == b && decide (a < n)

theorem all_zip_self {α : Type} (l : List α) (f : α × α → Bool) : (l.zip l).all f = l.all (fun x => f (x, x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.zip_cons_cons, ih]

/-- Every member of every entry of unit `u`'s table matches itself
under `idRel`. -/
def selfCompatB (L : Linked) (u : Nat) : Bool :=
  (L.comps u).toList.all fun c =>
    c.members.toList.all fun m => memberMatch (idRel (L.comps u).size) (L.enumRel u u) m m

/-- **Compatibility within a unit, by a check**: under the relation of
each entry to itself. -/
theorem compatTy_of_check {L : Linked} {u : Nat} {t₁ t₂ : CType} (hc : selfCompatB L u = true)
    (ht : tyCompatIn (idRel (L.comps u).size) (L.enumRel u u) t₁ t₂ = true) : L.CompatTy u u t₁ t₂ := by
  refine ⟨idRel (L.comps u).size, fun a b hab => ?_, fun _ a b hab => ?_, ht⟩
  · simp only [idRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
    obtain ⟨rfl, ha⟩ := hab
    have hm : (L.comps u)[a].members.toList.all
        (fun m => memberMatch (idRel (L.comps u).size) (L.enumRel u u) m m) = true := by
      simp only [selfCompatB, List.all_eq_true] at hc
      exact List.all_eq_true.2 (hc _ (Array.mem_toList_iff.2 (Array.getElem_mem ha)))
    refine ⟨(L.comps u)[a], (L.comps u)[a], Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem ha, rfl, rfl,
      fun _ => ⟨rfl, rfl, ?_⟩⟩
    split
    · exact ⟨_, List.Perm.refl _, rfl, by rw [all_zip_self]; exact hm⟩
    · exact ⟨rfl, by rw [all_zip_self]; exact hm⟩
  · simp only [idRel, Bool.and_eq_true, beq_iff_eq] at hab; exact hab.1

/-- A subobject at `off` whose type the check finds compatible with `t`
(`compatTy_of_check`), of volatility `v`. -/
def exactB (L : Linked) (u : Nat) (off : Nat) (t : QualType) (v : Bool) (it : Item) : Bool :=
  it.1 == off && tyCompatIn (idRel (L.comps u).size) (L.enumRel u u) it.2.1.ty t.ty && it.2.2.volatile == v

theorem exact_of_exSubB {L : Linked} {u : Nat} {O : ObjType} {n off D : Nat} {t : QualType} {v : Bool}
    (hu : O.unit = u) (hc : selfCompatB L u = true) (h : exSubB (exactB L u off t v) O D = true) :
    ∃ p q t', Sub O n p off t' q ∧ L.CompatTy O.unit u t'.ty t.ty ∧ q.volatile = v := by
  obtain ⟨p, o, t', q, hs, he⟩ := sub_of_exSubB n h
  simp only [exactB, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨rfl, hct⟩, hv⟩ := he
  subst hu
  exact ⟨p, q, t', hs, compatTy_of_check hc hct, hv⟩

/-- Not at `off`, or of a type not compatible with `t`, or volatile. -/
def notExactOrVolB (off : Nat) (t : QualType) (it : Item) : Bool :=
  it.1 != off || !mayCompat it.2.1.ty t.ty || it.2.2.volatile

/-- Not at `off`, or of a type not compatible with `t`. -/
def notExactB (off : Nat) (t : QualType) (it : Item) : Bool :=
  it.1 != off || !mayCompat it.2.1.ty t.ty

/-- A subobject holding the `n` bytes at `off`, of volatility `v`. -/
def containsB (O : ObjType) (off n : Nat) (v : Bool) (it : Item) : Bool :=
  match O.size it.2.1.ty with
  | some s => decide (it.1 ≤ off) && decide (off + n ≤ it.1 + s) && it.2.2.volatile == v
  | none => false

/-- Not holding the `n` bytes at `off`, or volatile. -/
def notContainsOrVolB (O : ObjType) (off n : Nat) (it : Item) : Bool :=
  match O.size it.2.1.ty with
  | some s => !(decide (it.1 ≤ off) && decide (off + n ≤ it.1 + s)) || it.2.2.volatile
  | none => true

private theorem no_exact {L : Linked} {u : Nat} {O : ObjType} {n off D : Nat} {t : QualType} (hu : O.unit = u)
    (h : allSubB (notExactB off t) O n D = true) : ¬ ∃ p q t', Sub O n p off t' q ∧ L.CompatTy O.unit u t'.ty t.ty := by
  rintro ⟨p, q, t', hs, hc⟩
  subst hu
  have h1 := sub_of_allSubB h hs
  have h2 := mayCompat_of_compatTy hc
  simp [notExactB, h2] at h1

/-- **The exact-type candidates are all volatile**, so the access is
undefined (`Block.VolAggAt`'s first case). -/
theorem _root_.VerifiedCC.C.Block.volAggAt_exact {L : Linked} {u : Nat} {blk : Block} {O : ObjType} {off n : Nat}
    {t : QualType} (D : Nat) (hty : blk.ty = .declared O) (hu : O.unit = u) (hc : selfCompatB L u = true)
    (hex : exSubB (exactB L u off t true) O D = true) (hall : allSubB (notExactOrVolB off t) O blk.size D = true) :
    blk.VolAggAt L u off n t := by
  unfold Block.VolAggAt; rw [hty]
  obtain ⟨p, q, t', hs, hct, -⟩ := exact_of_exSubB (n := blk.size) hu hc hex
  refine .inl ⟨⟨p, q, t', hs, hct⟩, fun p q t' hs hct => ?_⟩
  subst hu
  have h1 := sub_of_allSubB hall hs
  have h2 := mayCompat_of_compatTy hct
  simpa [notExactOrVolB, h2] using h1

/-- **No exact-type candidate, and every subobject containing the access
is volatile** (`Block.VolAggAt`'s second case). -/
theorem _root_.VerifiedCC.C.Block.volAggAt_contain {L : Linked} {u : Nat} {blk : Block} {O : ObjType} {off n : Nat}
    {t : QualType} (D : Nat) (hty : blk.ty = .declared O) (hu : O.unit = u)
    (hno : allSubB (notExactB off t) O blk.size D = true) (hex : exSubB (containsB O off n true) O D = true)
    (hall : allSubB (notContainsOrVolB O off n) O blk.size D = true) :
    blk.VolAggAt L u off n t := by
  unfold Block.VolAggAt; rw [hty]
  refine .inr ⟨no_exact hu hno, ?_, fun p o q t' s hs hsz h1 h2 => ?_⟩
  · obtain ⟨p, o, t', q, hs, he⟩ := sub_of_exSubB blk.size hex
    simp only [containsB] at he
    split at he
    · rename_i s hsz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      exact ⟨p, o, q, t', s, hs, hsz, he.1.1, he.1.2⟩
    · cases he
  · have h := sub_of_allSubB hall hs
    simp only [notContainsOrVolB, hsz] at h
    simpa [h1, h2] using h

/-- **An exact-type candidate is not volatile**, so the access is not
undefined by `Block.VolAggAt`. -/
theorem _root_.VerifiedCC.C.Block.not_volAggAt_exact {L : Linked} {u : Nat} {blk : Block} {O : ObjType} {off n : Nat}
    {t : QualType} (D : Nat) (hty : blk.ty = .declared O) (hu : O.unit = u) (hc : selfCompatB L u = true)
    (hex : exSubB (exactB L u off t false) O D = true) : ¬ blk.VolAggAt L u off n t := by
  unfold Block.VolAggAt; rw [hty]
  obtain ⟨p, q, t', hs, hct, hv⟩ := exact_of_exSubB (n := blk.size) hu hc hex
  rintro (⟨-, hall⟩ | ⟨hno, -⟩)
  · simp [hall p q t' hs hct] at hv
  · exact hno ⟨p, q, t', hs, hct⟩

/-- **No exact-type candidate, and a subobject containing the access is
not volatile**: not undefined by `Block.VolAggAt`. -/
theorem _root_.VerifiedCC.C.Block.not_volAggAt_contain {L : Linked} {u : Nat} {blk : Block} {O : ObjType}
    {off n : Nat} {t : QualType} (D : Nat) (hty : blk.ty = .declared O) (hu : O.unit = u)
    (hno : allSubB (notExactB off t) O blk.size D = true) (hex : exSubB (containsB O off n false) O D = true) :
    ¬ blk.VolAggAt L u off n t := by
  unfold Block.VolAggAt; rw [hty]
  obtain ⟨p, o, t', q, hs, he⟩ := sub_of_exSubB blk.size hex
  simp only [containsB] at he
  split at he
  · rename_i s hsz
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    rintro (⟨hex', -⟩ | ⟨-, -, hall⟩)
    · exact no_exact hu hno hex'
    · simp [hall p o q t' s hs hsz he.1.1 he.1.2] at he
  · cases he

/-- **A block without a declared type has no candidate referent.** -/
theorem _root_.VerifiedCC.C.Block.not_volAggAt_of_ty {L : Linked} {u : Nat} {blk : Block} {off n : Nat}
    {t : QualType} (hty : blk.ty = .untyped ∨ blk.ty = .unknown) : ¬ blk.VolAggAt L u off n t := by
  unfold Block.VolAggAt
  rcases hty with h | h <;> rw [h] <;> exact id

/-- `VolTouchAgg` of an lvalue naming no object is `Block.VolAggAt`. -/
theorem touchAgg_of {X : Ctx} {e : Option Ast.Expr} {blk : Block} {off n : Nat} {t : QualType}
    (hn : e.bind (namedObj X) = none) (h : blk.VolAggAt X.L X.act.unit off n t) : VolTouchAgg X e blk off n t := by
  unfold VolTouchAgg; rw [hn]; exact h

theorem not_touchAgg_of {X : Ctx} {e : Option Ast.Expr} {blk : Block} {off n : Nat} {t : QualType}
    (hn : e.bind (namedObj X) = none) (h : ¬ blk.VolAggAt X.L X.act.unit off n t) : ¬ VolTouchAgg X e blk off n t := by
  unfold VolTouchAgg; rw [hn]; exact h

end VerifiedCC.C.VolFacts
