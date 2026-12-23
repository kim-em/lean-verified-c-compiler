/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Layout

/-!
# Under the empty policy, `Sub` and `Leaf` are the relations they were

`C.Sub` and `C.Leaf` take a policy of flexible-like array paths
(`C.FlexPolicy`, docs/design/SUBOBJECT-PTR.md, section 3.8), and
`Sub.trailElem` gives the elements of a listed array up to its flexible
endpoint. `Sub0` and `Leaf0` are verbatim copies of the two relations as
they were before the policy was added; under `FlexPolicy.empty`, which
every legacy query passes, the new relations coincide with them
(`sub_empty_iff`, `leaf_empty_iff`), so the fallback witness sets are
exactly the old ones.
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `C.Sub` as it was before the policy argument (verbatim). -/
inductive Sub0 (O : ObjType) (n : Nat) : List SubobjectStep → Nat → QualType → Quals → Prop
  | self : Sub0 O n [] 0 O.type O.type.quals
  | member {p o c qc w q d i mb} : Sub0 O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.members[i]? = some mb → mb.bitField = none →
      Sub0 O n (p ++ [.member c i]) (o + mb.offset) mb.type (mb.type.quals.union q)
  | elem {p o e k qa w q i sz} : Sub0 O n p o (.mk (.array e (.fixed k)) qa w) q → i < k →
      O.size e.ty = some sz → Sub0 O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)
  | famElem {p o e qa w q i sz} : Sub0 O n p o (.mk (.array e .incomplete) qa w) q →
      O.size e.ty = some sz → o + (i + 1) * sz ≤ n → p.length ≤ 1 →
      Sub0 O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)
  | famElemIn {p o e qa w q i sz p' c j o' qc w' q' d} :
      Sub0 O n p' o' (.mk (.composite c) qc w') q' → O.comps[c]? = some d → p = p' ++ [.member c j] →
      Sub0 O n p o (.mk (.array e .incomplete) qa w) q →
      O.size e.ty = some sz → o + (i + 1) * sz ≤ n → o + (i + 1) * sz ≤ o' + d.size →
      Sub0 O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)

/-- `C.Leaf` as it was before the policy argument (verbatim, over `Sub0`). -/
inductive Leaf0 (O : ObjType) (n : Nat) : Nat → Nat → List SubobjectStep → Nat → QualType → Quals → Prop
  | scalar {p o t q s j k} : Sub0 O n p o t q → (∀ c, t.ty ≠ .composite c) → (∀ e l, t.ty ≠ .array e l) →
      O.size t.ty = some s → o ≤ j → j < o + s → k < 8 → Leaf0 O n j k p o t q
  | bitField {p o c qc w q d i mb bf j k} : Sub0 O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.members[i]? = some mb → mb.bitField = some bf → k < 8 → o ≤ j → memberHasBit O mb (j - o) k →
      Leaf0 O n j k (p ++ [.member c i]) (o + bf.unitOffset) mb.type (mb.type.quals.union q)
  | pad {p o c qc w q d j k} : Sub0 O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.isUnion = false → o ≤ j → j < o + d.size → k < 8 → (∀ mb ∈ d.members, ¬ memberHasBit O mb (j - o) k) →
      Leaf0 O n j k p o (reprTy q) q
  | unionRepr {p o c qc w q d mb j k} : Sub0 O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.isUnion = true → o ≤ j → j < o + d.size → k < 8 → mb ∈ d.members → (mb.name.isSome ∨ mb.bitField = none) →
      ¬ memberHasBit O mb (j - o) k →
      Leaf0 O n j k p o (reprTy q) q
  | tail {j k} : O.size O.type.ty = some 0 → j < n → k < 8 →
      Leaf0 O n j k [] 0 (reprTy { const := (arrayQuals O.type).const }) { const := (arrayQuals O.type).const }

/-- The empty policy lists no path. -/
@[simp] theorem FlexPolicy.empty_flex (p : List SubobjectStep) : FlexPolicy.empty.flex p = false := rfl

/-- Under the empty policy, `Sub` is `Sub0`. -/
theorem sub_empty_iff {O : ObjType} {n : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType}
    {q : Quals} : Sub .empty O n p o t q ↔ Sub0 O n p o t q := by
  constructor
  · intro h
    induction h with
    | self => exact .self
    | member _ h1 h2 h3 ih => exact .member ih h1 h2 h3
    | elem _ h1 h2 _ ih => exact .elem ih h1 h2
    | famElem _ h1 h2 h3 ih => exact .famElem ih h1 h2 h3
    | famElemIn _ h1 h2 _ h4 h5 h6 ih ih' => exact .famElemIn ih h1 h2 ih' h4 h5 h6
    | trailElem _ hf => simp at hf
  · intro h
    induction h with
    | self => exact .self
    | member _ h1 h2 h3 ih => exact .member ih h1 h2 h3
    | elem _ h1 h2 ih => exact .elem ih h1 h2 nofun
    | famElem _ h1 h2 h3 ih => exact .famElem ih h1 h2 h3
    | famElemIn _ h1 h2 _ h4 h5 h6 ih ih' => exact .famElemIn ih h1 h2 ih' h4 h5 h6

/-- Under the empty policy, `Leaf` is `Leaf0`. -/
theorem leaf_empty_iff {O : ObjType} {n j k : Nat} {p : List SubobjectStep} {o : Nat} {t : QualType}
    {q : Quals} : Leaf .empty O n j k p o t q ↔ Leaf0 O n j k p o t q := by
  constructor
  · rintro (⟨h, h1, h2, h3, h4, h5, h6⟩ | ⟨h, h1, h2, h3, h4, h5, h6⟩ | ⟨h, h1, h2, h3, h4, h5, h6⟩ |
      ⟨h, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3⟩)
    · exact .scalar (sub_empty_iff.1 h) h1 h2 h3 h4 h5 h6
    · exact .bitField (sub_empty_iff.1 h) h1 h2 h3 h4 h5 h6
    · exact .pad (sub_empty_iff.1 h) h1 h2 h3 h4 h5 h6
    · exact .unionRepr (sub_empty_iff.1 h) h1 h2 h3 h4 h5 h6 h7 h8
    · exact .tail h1 h2 h3
  · rintro (⟨h, h1, h2, h3, h4, h5, h6⟩ | ⟨h, h1, h2, h3, h4, h5, h6⟩ | ⟨h, h1, h2, h3, h4, h5, h6⟩ |
      ⟨h, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3⟩)
    · exact .scalar (sub_empty_iff.2 h) h1 h2 h3 h4 h5 h6
    · exact .bitField (sub_empty_iff.2 h) h1 h2 h3 h4 h5 h6
    · exact .pad (sub_empty_iff.2 h) h1 h2 h3 h4 h5 h6
    · exact .unionRepr (sub_empty_iff.2 h) h1 h2 h3 h4 h5 h6 h7 h8
    · exact .tail h1 h2 h3

end VerifiedCC.Proof.CStep
