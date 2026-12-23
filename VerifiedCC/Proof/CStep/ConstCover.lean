/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.ConstCover
import VerifiedCC.Proof.CStep.Sub
import VerifiedCCSpec.C.Mem

/-!
# `constCovered` is sound: every bit of an accepted object is `const`

An object whose type `Compile.constCovered` accepts has a leaf at every
bit of its bytes (`hasLeaf_of_coversB`), and every leaf of an object of a
`const` type (`C.constObj`) is `const` (`leaf_const`), so every bit of
its bytes is `const` (`constAt_of_constCovered`): the C semantics lets no
store change it, and the lowering may place it read-only.
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Compile

/-- A subobject's own `const` is among its inherited qualifiers. -/
theorem sub_quals_const {O : ObjType} {n : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType} {q : Quals}
    (h : Sub .empty O n p o t q) : t.quals.const = true → q.const = true := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self => exact id
  | member => intro h; simp [Quals.union, h]
  | elem => intro h; simp [Quals.union, h]
  | famElem => intro h; simp [Quals.union, h]
  | famElemIn => intro h; simp [Quals.union, h]

/-- In an object of a `const` type, every subobject is `const` by its
inherited qualifiers, or is an array of a `const` type. -/
theorem sub_const {O : ObjType} {n : Nat} (hc : constObj O.type = true) {p : List SubobjectStep} {o : Nat}
    {t : QualType} {q : Quals} (h : Sub .empty O n p o t q) :
    q.const = true ∨ ((∃ e l, t.ty = .array e l) ∧ constObj t = true) := by
  induction h with
  | trailElem _ hf => simp [FlexPolicy.empty] at hf
  | self =>
    rcases ht : O.type with ⟨ty, qs, w⟩
    rw [ht] at hc
    cases ty with
    | array e l => exact .inr ⟨⟨e, l, rfl⟩, hc⟩
    | _ => simp only [constObj] at hc; exact .inl hc
  | member _ _ _ _ ih =>
    rcases ih with h | ⟨⟨e, l, he⟩, -⟩
    · exact .inl (by simp [Quals.union, h])
    · cases he
  | @elem p o e k qa w q i sz hs _ _ _ ih | @famElem p o e qa w q i sz hs _ _ _ ih
  | @famElemIn p o e qa w q i sz p' c j o' qc w' q' d _ _ _ hs _ _ _ _ ih =>
    rcases ih with h | ⟨-, hca⟩
    · exact .inl (by simp [Quals.union, h])
    · simp only [constObj, Bool.or_eq_true] at hca
      rcases hca with hqa | hce
      · exact .inl (by simp [Quals.union, sub_quals_const hs hqa])
      · rcases he : e with ⟨ety, eq, ew⟩
        rw [he] at hce
        cases ety with
        | array e' l' => exact .inr ⟨⟨e', l', rfl⟩, hce⟩
        | _ =>
          simp only [constObj] at hce
          subst he
          exact .inl (by simp only [Quals.union, Bool.or_eq_true]; exact .inl hce)

theorem arrayQuals_const : (t : QualType) → constObj t = true → (arrayQuals t).const = true
  | .mk (.array e _) q _, h => by
      simp only [constObj, Bool.or_eq_true] at h
      simp only [arrayQuals, Quals.union, Bool.or_eq_true]
      rcases h with h | h
      · exact .inr h
      · exact .inl (arrayQuals_const e h)
  | .mk .void _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h
  | .mk (.composite _) _ _, h | .mk .nullptr _ _, h | .mk (.atomic ..) _ _, h => h

/-- Every leaf of an object of a `const` type is `const`. -/
theorem leaf_const {O : ObjType} {n j k : Nat} (hc : constObj O.type = true) {p : List SubobjectStep} {o : Nat}
    {t : QualType} {q : Quals} (h : Leaf .empty O n j k p o t q) : q.const = true := by
  cases h with
  | scalar hs hnc hna =>
    rcases sub_const hc hs with h | ⟨⟨e, l, he⟩, -⟩
    · exact h
    · exact absurd he (hna e l)
  | bitField hs =>
    rcases sub_const hc hs with h | ⟨⟨e, l, he⟩, -⟩
    · simp [Quals.union, h]
    · cases he
  | pad hs | unionRepr hs =>
    rcases sub_const hc hs with h | ⟨⟨e, l, he⟩, -⟩
    · exact h
    · cases he
  | tail => exact arrayQuals_const _ hc

/-- An accepted type has a size. -/
theorem objSize_of_coversB {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} :
    (f : Nat) → (t : QualType) → coversB T cs es f t = true → ∃ s, objSize T cs es t.ty = some s
  | 0, _, h => by simp [coversB] at h
  | f + 1, ⟨ty, q, w⟩, h => by
    cases ty with
    | composite c =>
      simp only [coversB] at h
      split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨_, by simpa [QualType.ty] using h.1.1⟩
      · cases h
    | array e l =>
      cases l with
      | fixed k =>
        simp only [coversB, Bool.and_eq_true, Option.isSome_iff_exists] at h
        obtain ⟨⟨s, hs⟩, -⟩ := h
        rcases e with ⟨ety, eq, ew⟩
        simp only [QualType.ty] at hs
        exact ⟨k * s, by simp [objSize, hs, QualType.ty]⟩
      | _ => simp [coversB] at h
    | _ => simpa [coversB, Option.isSome_iff_exists, QualType.ty] using h

/-- **Coverage.** In an object of type `O.type` with the tables `T`,
`cs`, every bit of the bytes of a subobject whose type `coversB`
accepts has a leaf. -/
theorem hasLeaf_of_coversB {O : ObjType} {n : Nat} {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} (hT : O.target = T) (hcs : O.comps = cs) (hes : O.enums = es) :
    (f : Nat) → {t : QualType} → coversB T cs es f t = true → {p : List SubobjectStep} → {o : Nat} → {q : Quals} →
      Sub .empty O n p o t q → {s : Nat} → objSize T cs es t.ty = some s → ∀ j k, o ≤ j → j < o + s → k < 8 → HasLeaf .empty O n j k
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => by simp [coversB] at h
  | f + 1, ⟨ty, qt, w⟩, h, p, o, q, hs, s, hsz, j, k, hoj, hjs, hk => by
    have hsize : ∀ {t : CType} {s : Nat}, objSize T cs es t = some s → O.size t = some s := fun h' => by
      simpa [ObjType.size, hT, hcs, hes] using typedSize_of_objSize _ h'
    simp only [QualType.ty] at hsz
    cases ty with
    | composite c =>
      simp only [coversB] at h
      split at h
      · rename_i d hd
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Array.any_eq_true,
          Array.all_eq_true] at h
        obtain ⟨⟨hcsz, hun⟩, hall⟩ := h
        rw [hcsz] at hsz; cases hsz
        have hd' : O.comps[c]? = some d := by rw [hcs]; exact hd
        -- A member holding the bit gives a leaf: a bit-field its own, any
        -- other member one of its type's.
        have hmem : ∀ mb ∈ d.members, memberHasBit O mb (j - o) k → HasLeaf .empty O n j k := by
          intro mb hmb hh
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmb
          have hget : d.members[i]? = some d.members[i] := Array.getElem?_eq_getElem hi
          cases hbf : d.members[i].bitField with
          | some bf =>
            exact ⟨_, _, _, _, Leaf.bitField hs hd' hget hbf hk hoj hh⟩
          | none =>
            have hcov : coversB T cs es f d.members[i].type = true := by
              have := hall i hi
              simpa [hbf] using this
            obtain ⟨s', hs'⟩ := objSize_of_coversB f _ hcov
            simp only [memberHasBit, hbf] at hh
            obtain ⟨s'', hs'', hlo, hhi⟩ := hh
            rw [hsize hs'] at hs''; cases hs''
            exact hasLeaf_of_coversB hT hcs hes f hcov (Sub.member hs hd' hget hbf) hs' j k (by omega) (by omega) hk
        by_cases hex : ∃ mb ∈ d.members, memberHasBit O mb (j - o) k
        · obtain ⟨mb, hmb, hh⟩ := hex
          exact hmem mb hmb hh
        · cases hu : d.isUnion with
          | false =>
            exact ⟨_, _, _, _, Leaf.pad hs hd' hu hoj hjs hk fun mb hmb hh => hex ⟨mb, hmb, hh⟩⟩
          | true =>
            rw [hu] at hun
            obtain ⟨i, hi, hq⟩ : ∃ i, ∃ hi : i < d.members.size,
                d.members[i].name.isSome = true ∨ d.members[i].bitField.isNone = true := by
              simpa using hun
            have hq' : (d.members[i].name.isSome ∨ d.members[i].bitField = none) := by
              rcases hq with hq | hq
              · exact .inl hq
              · exact .inr (Option.isNone_iff_eq_none.mp hq)
            exact ⟨_, _, _, _, Leaf.unionRepr hs hd' hu hoj hjs hk (Array.getElem_mem hi) hq'
              fun hh => hex ⟨_, Array.getElem_mem hi, hh⟩⟩
      · cases h
    | array e l =>
      cases l with
      | fixed len =>
        simp only [coversB, Bool.and_eq_true, Option.isSome_iff_exists] at h
        obtain ⟨⟨sz, hsz'⟩, hcov⟩ := h
        rcases e with ⟨ety, eq, ew⟩
        simp only [QualType.ty] at hsz'
        simp only [objSize, hsz', Option.map_some, Option.some.injEq] at hsz
        subst hsz
        have hpos : 0 < sz := by
          rcases Nat.eq_zero_or_pos sz with h0 | h0
          · subst h0; simp at hjs; omega
          · exact h0
        have hi : (j - o) / sz < len := by
          rw [Nat.div_lt_iff_lt_mul hpos]; rw [Nat.mul_comm] at hjs ⊢; omega
        have hlo : (j - o) / sz * sz ≤ j - o := Nat.div_mul_le_self _ _
        have hhi : j - o < (j - o) / sz * sz + sz := by
          have := Nat.lt_div_mul_add (a := j - o) hpos; omega
        exact hasLeaf_of_coversB hT hcs hes f hcov (Sub.elem hs hi (hsize hsz') nofun) hsz' j k
          (by omega) (by omega) hk
      | _ => simp [coversB] at h
    | _ =>
      exact ⟨_, _, _, _, Leaf.scalar hs (fun _ h => by cases h) (fun _ _ h => by cases h) (hsize hsz) hoj hjs hk⟩

/-- **Soundness of `constCovered`.** Every bit of the bytes of an object
whose type it accepts is `const` (`C.ConstAt`). -/
theorem constAt_of_constCovered {O : ObjType} {n : Nat} (h : constCovered O.target O.comps O.enums O.type = true)
    (hsz : objSize O.target O.comps O.enums O.type.ty = some n) {j k : Nat} (hj : j < n) (hk : k < 8) :
    ConstAt .empty O n j k := by
  simp only [constCovered, Bool.and_eq_true] at h
  refine ⟨hasLeaf_of_coversB rfl rfl rfl constCoverFuel h.2 Sub.self hsz j k (Nat.zero_le _) (by omega) hk, ?_⟩
  intro p o t q hl
  exact leaf_const h.1 hl

/-- Every bit of the block is `const` by its declared type, as
`constCovered` finds: a block of an object the lowering may place
read-only. -/
def _root_.VerifiedCC.C.Block.allConstB (blk : Block) : Bool :=
  match blk.ty with
  | .declared O => constCovered O.target O.comps O.enums O.type && objSize O.target O.comps O.enums O.type.ty == some blk.size
  | .untyped | .unknown => false

theorem Block.constAt_of_allConstB {blk : Block} (h : blk.allConstB = true) {j k : Nat} (hj : j < blk.size)
    (hk : k < 8) : blk.ConstAt j k := by
  unfold Block.allConstB at h
  unfold Block.ConstAt
  split at h
  · rename_i O hO
    rw [hO]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨hj, constAt_of_constCovered h.1 h.2 hj hk⟩
  · cases h
  · cases h

/-- A block with a writable byte is not one whose every bit is `const`. -/
theorem Block.allConstB_false {blk : Block} {off n : Nat} (h : blk.WritableBytes off n) (hn : 0 < n)
    (hoff : off < blk.size) : blk.allConstB = false := by
  cases hc : blk.allConstB with
  | false => rfl
  | true =>
    exact absurd (Block.constAt_of_allConstB hc hoff (k := 0) (by omega))
      (h.2 off 0 (Nat.le_refl _) (by omega) (by simp))

end VerifiedCC.Proof.CStep
