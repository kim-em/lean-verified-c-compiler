/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Subobject

/-!
# The subobjects the initialisation rules find are typed-block subobjects

`C.subobject` and `C.bfSubobject` (the subobjects at an initialisation
path, `VerifiedCCSpec/C/Subobject.lean`) find only what `C.Sub` relates
(the subobjects of a typed block, `VerifiedCCSpec/C/Layout.lean`): the
subobject `subobject` finds at a path is the `Sub` subobject at that path,
at the same offset and of the same type, and the bit-field `bfSubobject`
finds is a member of a `Sub` structure or union subobject
(docs/design/C17-PROFILE.md, section 4.3).
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- An object type `objSize` gives a size has that size in `typedSize`,
whatever the enum table. -/
theorem typedSize_of_objSize {T : Target} {cs : Array Composite} {es : Array EnumInfo} :
    (t : CType) → {s : Nat} → objSize T cs es t = some s → typedSize T cs es t = some s
  | .array (.mk t _ _) (.fixed n), s, h => by
      simp only [objSize, typedSize, Option.map_eq_some_iff] at h ⊢
      obtain ⟨s', h', rfl⟩ := h
      exact ⟨s', typedSize_of_objSize t h', rfl⟩
  | .array _ .incomplete, _, h | .array _ (.variable _), _, h | .array _ .unspecified, _, h => by
      simp [objSize, scalarSize] at h
  | .composite c, _, h => by simpa [objSize, typedSize, layoutSize] using h
  | .complex k, _, h => by
      simp only [objSize, scalarSize, typedSize, Option.map_eq_some_iff] at h ⊢
      obtain ⟨_, _, rfl⟩ := h; rfl
  | .float k, _, h => by
      simp only [objSize, scalarSize, typedSize, layoutSize, Option.map_eq_some_iff] at h ⊢
      obtain ⟨_, _, rfl⟩ := h; rfl
  | .atomic b sz al, _, h => by
      simp only [objSize, scalarSize] at h
      split at h
      · cases h
        simp only [typedSize, Option.map_eq_some_iff]
        all_goals cases b <;> simp_all [atomicScalarOk, typedSize, layoutSize, scalarSize]
      · cases h
  | .void, _, h => by simp [objSize, scalarSize] at h
  | .int _, _, h => by simpa [objSize, scalarSize, typedSize, layoutSize] using h
  | .enum _, _, h => by simpa [objSize, scalarSize, typedSize, layoutSize] using h
  | .pointer _, _, h => by simpa [objSize, scalarSize, typedSize, layoutSize] using h
  | .function _, _, h => by simp [objSize, scalarSize] at h
  | .nullptr, _, h => by simpa [objSize, scalarSize, typedSize, layoutSize] using h

/-- Below a `Sub` subobject, the subobject `subobject` finds at the rest
of a path is a `Sub` subobject at the whole path. -/
theorem sub_of_subobject {O : ObjType} {n : Nat} :
    (rest : List SubobjectStep) → {p : List SubobjectStep} → {o₀ : Nat} → {ty : QualType} →
    {q₀ : Quals} → {o : Nat} → {t : QualType} → Sub .empty O n p o₀ ty q₀ →
    subobject O.target O.comps O.enums ty rest = some (o, t) → ∃ q, Sub .empty O n (p ++ rest) (o₀ + o) t q
  | [], p, o₀, ty, q₀, o, t, hs, h => by
      simp only [subobject, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨q₀, by simpa using hs⟩
  | .element i :: rest, p, o₀, .mk (.array e (.fixed k)) qa w, q₀, o, t, hs, h => by
      simp only [subobject] at h
      split at h
      · rename_i hi
        split at h
        · rename_i sz o' t' hsz hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have he := Sub.elem hs hi (typedSize_of_objSize _ hsz) nofun
          obtain ⟨q, hq⟩ := sub_of_subobject rest he hr
          refine ⟨q, ?_⟩
          simpa [List.append_assoc, Nat.add_assoc] using hq
        · simp at h
      · simp at h
  | .member c' i :: rest, p, o₀, .mk (.composite c) qc w, q₀, o, t, hs, h => by
      simp only [subobject] at h
      split at h
      · rename_i hc
        subst hc
        split at h
        · rename_i mb hmb
          split at h
          · rename_i hbf
            simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
            obtain ⟨o', t', hr, rfl, rfl⟩ := h
            unfold memberOf at hmb
            split at hmb
            · rename_i d hd
              have hm := Sub.member hs hd hmb (by simpa using hbf)
              obtain ⟨q, hq⟩ := sub_of_subobject rest hm hr
              refine ⟨q, ?_⟩
              simpa [List.append_assoc, Nat.add_assoc] using hq
            · simp at hmb
          · simp at h
        · simp at h
      · simp at h
  | .element _ :: _, _, _, .mk (.array _ .incomplete) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.array _ (.variable _)) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.array _ .unspecified) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk .void _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.int _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.enum _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.float _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.complex _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.pointer _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.function _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.composite _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk .nullptr _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.atomic _ _ _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk .void _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.int _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.enum _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.float _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.complex _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.pointer _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.array _ _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.function _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk .nullptr _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.atomic _ _ _) _ _, _, _, _, _, h => by simp [subobject] at h

/-- The subobject `subobject` finds at a path of an object of the block's
declared type is the `Sub` subobject at that path, at the same offset and
of the same type. -/
theorem sub_of_subobject_root {O : ObjType} {n : Nat} {path : List SubobjectStep} {o : Nat}
    {t : QualType} (h : subobject O.target O.comps O.enums O.type path = some (o, t)) :
    ∃ q, Sub .empty O n path o t q := by
  simpa using sub_of_subobject path Sub.self h

/-- Below a `Sub` subobject, the bit-field `bfSubobject` finds at the rest
of a path is a bit-field member of a `Sub` structure or union subobject,
with the layout `bfSubobject` gives. -/
theorem sub_of_bfSubobject {O : ObjType} {n : Nat} :
    (rest : List SubobjectStep) → {p : List SubobjectStep} → {o₀ : Nat} → {ty : QualType} →
    {q₀ : Quals} → {o : Nat} → {bf : BitFieldLayout} → Sub .empty O n p o₀ ty q₀ →
    bfSubobject O.target O.comps O.enums ty rest = some (o, bf) →
    ∃ p' c i qc w q d mb, p ++ rest = p' ++ [.member c i] ∧
      Sub .empty O n p' (o₀ + o) (.mk (.composite c) qc w) q ∧ O.comps[c]? = some d ∧
      d.members[i]? = some mb ∧ mb.bitField = some bf
  | [], _, _, ty, _, _, _, _, h => by
      rcases ty with ⟨t, _, _⟩; cases t <;> simp [bfSubobject] at h
  | [.member c' i], p, o₀, .mk (.composite c) qc w, q₀, o, bf, hs, h => by
      simp only [bfSubobject] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, -⟩ := hc
        split at h
        · rename_i bf' _ _ _ _ _ _ _ hmb
          split at h
          · simp at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold memberOf at hmb
            split at hmb
            · rename_i d hd
              exact ⟨p, c', i, qc, w, q₀, d, _, rfl, by simpa using hs, hd, hmb, rfl⟩
            · simp at hmb
        · simp at h
      · simp at h
  | .element i :: rest, p, o₀, .mk (.array e (.fixed k)) qa w, q₀, o, bf, hs, h => by
      simp only [bfSubobject] at h
      split at h
      · rename_i hi
        split at h
        · rename_i sz o' bf' hsz hr
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have he := Sub.elem hs hi.1 (typedSize_of_objSize _ hsz) nofun
          obtain ⟨p', c, i', qc, w', q, d, mb, hp, hsub, hd, hmb, hbf⟩ := sub_of_bfSubobject rest he hr
          refine ⟨p', c, i', qc, w', q, d, mb, by simpa [List.append_assoc] using hp, ?_, hd, hmb, hbf⟩
          simpa [Nat.add_assoc] using hsub
        · simp at h
      · simp at h
  | .member c' i :: s :: rest, p, o₀, .mk (.composite c) qc w, q₀, o, bf, hs, h => by
      simp only [bfSubobject] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, -⟩ := hc
        split at h
        · rename_i mb hmb
          split at h
          · rename_i hnb
            simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
            obtain ⟨o', bf', hr, rfl, rfl⟩ := h
            unfold memberOf at hmb
            split at hmb
            · rename_i d hd
              have hm := Sub.member hs hd hmb hnb
              obtain ⟨p', c, i', qc', w', q, d', mb', hp, hsub, hd', hmb', hbf⟩ :=
                sub_of_bfSubobject (s :: rest) hm hr
              refine ⟨p', c, i', qc', w', q, d', mb', by simpa [List.append_assoc] using hp, ?_, hd', hmb', hbf⟩
              simpa [Nat.add_assoc] using hsub
            · simp at hmb
          · simp at h
        · simp at h
      · simp at h
  | .element _ :: _, _, _, .mk (.array _ .incomplete) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.array _ (.variable _)) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.array _ .unspecified) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk .void _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.int _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.enum _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.float _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.complex _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.pointer _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.function _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.composite _) _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk .nullptr _ _, _, _, _, _, h
  | .element _ :: _, _, _, .mk (.atomic _ _ _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk .void _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.int _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.enum _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.float _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.complex _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.pointer _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.array _ _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.function _) _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk .nullptr _ _, _, _, _, _, h
  | .member _ _ :: _, _, _, .mk (.atomic _ _ _) _ _, _, _, _, _, h => by simp [bfSubobject] at h

/-- The bit-field `bfSubobject` finds at a path of an object of the
block's declared type is a bit-field member of the `Sub` structure or
union subobject at the path's prefix, at the offset and with the layout
`bfSubobject` gives. -/
theorem sub_of_bfSubobject_root {O : ObjType} {n : Nat} {path : List SubobjectStep} {o : Nat}
    {bf : BitFieldLayout} (h : bfSubobject O.target O.comps O.enums O.type path = some (o, bf)) :
    ∃ p' c i qc w q d mb, path = p' ++ [.member c i] ∧
      Sub .empty O n p' o (.mk (.composite c) qc w) q ∧ O.comps[c]? = some d ∧
      d.members[i]? = some mb ∧ mb.bitField = some bf := by
  simpa using sub_of_bfSubobject path Sub.self h

end VerifiedCC.Proof.CStep
