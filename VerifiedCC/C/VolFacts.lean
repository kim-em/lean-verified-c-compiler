/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import VerifiedCCSpec.C.Volatile

/-!
# Types with no volatile bit

`TyNoVol cs t`: no object of type `t` (with the composite table `cs`)
has a volatile bit (`C.VolatileAt`: volatile at every leaf covering it).
`VolFree.noVolTy_nil` derives it from the qualifiers: a type with
`hasVolatile t = false` (its own and its array elements') whose
structures and unions are in a set closed under `heldComps` with no
volatile member. The lowering's proof takes it from the intake's
refusal of volatile qualifiers (`Proof/Lower/VolFree.lean`); the tests
take it of their hand-built blocks (`VolFree.tyNoVol_noComp`,
`TyNoVol.block`). The proof tools repeat it
(VerifiedCCLogic/VolFree.lean), as they import the specification only.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- No object of type `t`, with the composite table `cs`, has a volatile
bit (`VolatileAt`, at any size), whatever its target, unit and enumerated types. -/
def TyNoVol (cs : Array Composite) (t : QualType) : Prop :=
  ∀ T u es n j k, ¬ VolatileAt .empty { target := T, unit := u, comps := cs, enums := es, type := t } n j k

namespace VolFree

/-- `hasVolatile` of an array type is `false` exactly when its own and its
element type's are (an element's structures are not looked into). -/
theorem hasVolatile_array {e : QualType} {n : ArrayLen} {q : Quals} {w : Option String}
    (h : hasVolatile ⟨.array e n, q, w⟩ = false) : q.volatile = false ∧ hasVolatile e = false := by
  simpa [hasVolatile] using h

/-- `hasVolatile t = false` makes `t` itself not `volatile`. -/
theorem hasVolatile_quals {t : QualType} (h : hasVolatile t = false) : t.quals.volatile = false := by
  obtain ⟨t, q, w⟩ := t
  show q.volatile = false
  cases hq : q.volatile
  · rfl
  · unfold hasVolatile at h
    rw [hq, Bool.true_or] at h
    cases h

section
variable {cs : Array Composite} {t : QualType} (G : Nat → Prop)
    (hG : ∀ c d, G c → cs[c]? = some d →
      (∀ c' ∈ heldComps d, G c') ∧ ∀ m ∈ d.members.toList, hasVolatile m.type = false)
    (hv : hasVolatile t = false) (ht : ∀ c ∈ topComps t, G c)
include hG hv ht

/-- Along a subobject of such a type (`noVolTy_nil`): its type has
`hasVolatile = false`, its inherited qualifiers are not `volatile`, and
its top-level structures and unions are in `G`. -/
theorem sub_noVol {O : ObjType} (hO : O.comps = cs) (hOt : O.type = t) {n p o t' q} (h : Sub .empty O n p o t' q) :
    hasVolatile t' = false ∧ q.volatile = false ∧ ∀ c ∈ topComps t', G c := by
  subst hO hOt
  induction h with
  | self => exact ⟨hv, hasVolatile_quals hv, ht⟩
  | @member p o c qc w q d i mb _ hd hm _ ih =>
    obtain ⟨-, hq, hc⟩ := ih
    have hG' := hG c d (hc c (by simp [topComps])) hd
    have hmem : mb ∈ d.members.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hm)
    have hmv := hG'.2 mb hmem
    exact ⟨hmv, by simp [Quals.union, hasVolatile_quals hmv, hq],
      fun c' hc' => hG'.1 c' (List.mem_flatMap.2 ⟨mb, hmem, hc'⟩)⟩
  | elem _ _ _ _ ih | famElem _ _ _ _ ih | famElemIn _ _ _ _ _ _ _ _ ih | trailElem _ _ _ _ _ ih =>
    obtain ⟨hh, hq, hc⟩ := ih
    obtain ⟨-, he⟩ := hasVolatile_array hh
    exact ⟨he, by simp [Quals.union, hasVolatile_quals he, hq], fun c hc' => hc c (by simpa [topComps] using hc')⟩

/-- **No volatile bit** (`C.VolatileAt`, at any size) in an object of a
type `t` with `hasVolatile t = false` whose structures and unions are in
a set `G` closed under `heldComps` whose entries' members `m` have
`hasVolatile m.type = false`: no leaf of it is `volatile` (`sub_noVol`).
The one route from the intake's refusal of volatile qualifiers to the
activations' blocks of no volatile part (`objsNoVol_of_lower`) and the startup memory's
non-volatile objects (`DesigMem.volDeclOK_init`). -/
theorem noVolTy_nil : TyNoVol cs t := by
  rintro T u es n j k ⟨⟨p, o, t', q, hl⟩, hall⟩
  have hq := hall p o t' q hl
  have hq' : q.volatile = false := by
    cases hl with
    | scalar hs => exact (sub_noVol G hG hv ht rfl rfl hs).2.1
    | @bitField p o c qc w q d i mb bf j k hs hd hm =>
      obtain ⟨-, hq₀, hc⟩ := sub_noVol G hG hv ht rfl rfl hs
      have hmv := (hG c d (hc c (by simp [topComps])) hd).2 mb
        (Array.mem_toList_iff.2 (Array.mem_of_getElem? hm))
      simp [Quals.union, hasVolatile_quals hmv, hq₀]
    | pad hs => exact (sub_noVol G hG hv ht rfl rfl hs).2.1
    | unionRepr hs => exact (sub_noVol G hG hv ht rfl rfl hs).2.1
    | tail => rfl
  rw [hq] at hq'; cases hq'
end

end VolFree

/-- A block whose declared type has no volatile bit has none. -/
theorem TyNoVol.block {cs : Array Composite} {t : QualType} (h : TyNoVol cs t) {blk : Block} {T : Target} {u : Nat}
    {es : Array EnumInfo} (hty : blk.ty = .declared { target := T, unit := u, comps := cs, enums := es, type := t })
    (j k : Nat) : ¬ blk.VolatileAt j k := by
  unfold Block.VolatileAt
  rw [hty]
  exact fun hv => h T u es _ _ _ hv.2

/-- A type with no volatile qualifier, at any array depth, and no
structure or union has no volatile bit. -/
theorem VolFree.tyNoVol_noComp {cs : Array Composite} {t : QualType} (hv : hasVolatile t = false)
    (ht : topComps t = []) : TyNoVol cs t :=
  VolFree.noVolTy_nil (fun _ => False) (fun _ _ h => h.elim) hv (by simp [ht])

/-! ### A structure of scalar members

For the tests' hand-built blocks: the volatile bits of an object of a
structure type whose members are scalars, none a bit-field
(`flat_volatileAt`, `flat_not_volatileAt`). -/

section Flat
variable {O : ObjType} {c : Nat} {qs : Quals} {w : Option String} {d : Composite}

/-- Every subobject of an object of a structure or union type whose
members are scalars (no bit-field, structure, union or array) is the
object or one of its members. -/
theorem flat_sub (hO : O.type = .mk (.composite c) qs w) (hd : O.comps[c]? = some d)
    (hflat : ∀ mb ∈ d.members, mb.bitField = none ∧ (∀ c', mb.type.ty ≠ .composite c') ∧
      ∀ e l, mb.type.ty ≠ .array e l)
    {n p o t q} (h : Sub .empty O n p o t q) :
    (o = 0 ∧ t = O.type ∧ q = O.type.quals) ∨
      ∃ (i : Nat) (mb : Member), d.members[i]? = some mb ∧ o = mb.offset ∧ t = mb.type ∧
        q = mb.type.quals.union O.type.quals := by
  induction h with
  | self => exact .inl ⟨rfl, rfl, rfl⟩
  | @member p o c' qc w' q d' i mb _ hd' hm _ ih =>
    rcases ih with ⟨rfl, ht, rfl⟩ | ⟨i', mb', hm', -, ht, -⟩
    · rw [hO] at ht; cases ht
      rw [hd] at hd'; cases hd'
      exact .inr ⟨i, mb, hm, by omega, rfl, by rw [hO]⟩
    · exact absurd (congrArg QualType.ty ht).symm ((hflat mb' (Array.mem_of_getElem? hm')).2.1 c')
  | elem hs _ _ _ ih | famElem hs _ _ _ ih | famElemIn _ _ _ hs _ _ _ _ ih | trailElem hs _ _ _ _ ih =>
    rcases ih with ⟨-, ht, -⟩ | ⟨i', mb', hm', -, ht, -⟩
    · rw [hO] at ht; cases ht
    · exact absurd (congrArg QualType.ty ht).symm ((hflat mb' (Array.mem_of_getElem? hm')).2.2 _ _)

/-- **A bit of a volatile member** of such a structure is volatile: its
member is its only leaf (the members do not overlap at it, `hown`). -/
theorem flat_volatileAt (hO : O.type = .mk (.composite c) qs w) (hd : O.comps[c]? = some d)
    (hflat : ∀ mb ∈ d.members, mb.bitField = none ∧ (∀ c', mb.type.ty ≠ .composite c') ∧
      ∀ e l, mb.type.ty ≠ .array e l)
    (hsu : d.isUnion = false) (h0 : O.size O.type.ty ≠ some 0)
    {n i j k s : Nat} {mb : Member} (hm : d.members[i]? = some mb) (hs : O.size mb.type.ty = some s)
    (hj1 : mb.offset ≤ j) (hj2 : j < mb.offset + s) (hk : k < 8)
    (hown : ∀ i' mb' s', d.members[i']? = some mb' → O.size mb'.type.ty = some s' → mb'.offset ≤ j →
      j < mb'.offset + s' → i' = i)
    (hv : (mb.type.quals.union qs).volatile = true) : VolatileAt .empty O n j k := by
  have hmem := Array.mem_of_getElem? hm
  have hself : Sub .empty O n [] 0 (.mk (.composite c) qs w) qs := by
    have := Sub.self (fx := .empty) (O := O) (n := n); rw [hO] at this; exact this
  have hsub := Sub.member hself hd hm (hflat mb hmem).1
  refine ⟨⟨_, _, _, _, Leaf.scalar hsub (hflat mb hmem).2.1 (hflat mb hmem).2.2 hs (by omega) (by omega) hk⟩,
    fun p o t q hl => ?_⟩
  cases hl with
  | scalar hs' hc ha hsz ho1 ho2 =>
    rcases flat_sub hO hd hflat hs' with ⟨-, rfl, -⟩ | ⟨i', mb', hm', rfl, rfl, rfl⟩
    · rw [hO] at hc; exact absurd rfl (hc c)
    · have := hown i' mb' _ hm' hsz ho1 ho2
      subst this; rw [hm] at hm'; cases hm'
      rw [hO]; exact hv
  | bitField hs' hd' hm' hbf =>
    rcases flat_sub hO hd hflat hs' with ⟨-, ht, -⟩ | ⟨i', mb', hm'', -, ht, -⟩
    · rw [hO] at ht; cases ht; rw [hd] at hd'; cases hd'
      rw [(hflat _ (Array.mem_of_getElem? hm')).1] at hbf; cases hbf
    · exact absurd (congrArg QualType.ty ht).symm ((hflat mb' (Array.mem_of_getElem? hm'')).2.1 _)
  | pad hs' hd' _ ho1 _ _ hno =>
    rcases flat_sub hO hd hflat hs' with ⟨rfl, ht, -⟩ | ⟨i', mb', hm'', -, ht, -⟩
    · rw [hO] at ht; cases ht; rw [hd] at hd'; cases hd'
      have := hno mb hmem
      simp only [memberHasBit, (hflat mb hmem).1, Nat.sub_zero] at this
      exact (this ⟨s, hs, hj1, hj2⟩).elim
    · exact absurd (congrArg QualType.ty ht).symm ((hflat mb' (Array.mem_of_getElem? hm'')).2.1 _)
  | unionRepr hs' hd' hu =>
    rcases flat_sub hO hd hflat hs' with ⟨-, ht, -⟩ | ⟨i', mb', hm'', -, ht, -⟩
    · rw [hO] at ht; cases ht; rw [hd] at hd'; cases hd'
      rw [hsu] at hu; cases hu
    · exact absurd (congrArg QualType.ty ht).symm ((hflat mb' (Array.mem_of_getElem? hm'')).2.1 _)
  | tail hz => exact absurd hz h0

/-- **A bit of a non-volatile member** of a structure is not volatile:
the member is a leaf holding it with no volatile qualifier. -/
theorem flat_not_volatileAt (hO : O.type = .mk (.composite c) qs w) (hd : O.comps[c]? = some d)
    {n i j k s : Nat} {mb : Member} (hm : d.members[i]? = some mb) (hbf : mb.bitField = none)
    (hc : ∀ c', mb.type.ty ≠ .composite c') (ha : ∀ e l, mb.type.ty ≠ .array e l)
    (hs : O.size mb.type.ty = some s) (hj1 : mb.offset ≤ j) (hj2 : j < mb.offset + s) (hk : k < 8)
    (hv : (mb.type.quals.union qs).volatile = false) : ¬ VolatileAt .empty O n j k := by
  have hself : Sub .empty O n [] 0 (.mk (.composite c) qs w) qs := by
    have := Sub.self (fx := .empty) (O := O) (n := n); rw [hO] at this; exact this
  have hl := Leaf.scalar (j := j) (Sub.member hself hd hm hbf) hc ha hs (by omega) (by omega) hk
  rintro ⟨-, hall⟩
  have := hall _ _ _ _ hl
  rw [hv] at this; cases this
end Flat

end VerifiedCC.C
