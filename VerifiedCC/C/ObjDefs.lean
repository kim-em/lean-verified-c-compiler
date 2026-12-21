/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# The definitions of an object (`C.Linked.objDefs`)

Facts about `Linked.objDefs` and its treatment of common symbols
(`keepFirstCommon`, `Linked.WF.commons`): which declarations it keeps,
and that the common definition it keeps gives the same block as any
other would (`Linked.commonDefs_agree`). They are kept out of
VerifiedCCSpec/C/Program.lean so that a mutation of those definitions
reaches its named test (VerifiedCC/C/SemTestsCommon.lean, which does
not import this file) rather than breaking a proof here first.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast


theorem mem_keepFirstCommon {x : Nat × GlobalVar} :
    ∀ {l : List (Nat × GlobalVar)}, x ∈ keepFirstCommon l → x ∈ l
  | [], h => nomatch h
  | d :: ds, h => by
    unfold keepFirstCommon at h
    rcases List.mem_cons.1 h with h | h
    · exact h ▸ List.mem_cons_self
    · split at h
      · exact List.mem_cons_of_mem _ (List.mem_filter.1 h).1
      · exact List.mem_cons_of_mem _ (mem_keepFirstCommon h)

theorem mem_keepFirstCommon_of {x : Nat × GlobalVar} (hc : x.2.common = false) :
    ∀ {l : List (Nat × GlobalVar)}, x ∈ l → x ∈ keepFirstCommon l
  | [], h => nomatch h
  | d :: ds, h => by
    unfold keepFirstCommon
    rcases List.mem_cons.1 h with h | h
    · exact h ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      split
      · exact List.mem_filter.2 ⟨h, by simp [hc]⟩
      · exact mem_keepFirstCommon_of hc h

/-- A list with a common entry keeps one. -/
theorem exists_common_keepFirstCommon {x : Nat × GlobalVar} (hc : x.2.common = true) :
    ∀ {l : List (Nat × GlobalVar)}, x ∈ l → ∃ y ∈ keepFirstCommon l, y.2.common = true
  | [], h => nomatch h
  | d :: ds, h => by
    unfold keepFirstCommon
    by_cases hd : d.2.common = true
    · exact ⟨d, List.mem_cons_self, hd⟩
    · rcases List.mem_cons.1 h with h | h
      · subst h; exact absurd hc hd
      · obtain ⟨y, hy, hyc⟩ := exists_common_keepFirstCommon hc h
        refine ⟨y, List.mem_cons_of_mem _ ?_, hyc⟩
        simp only [hd, Bool.false_eq_true, ite_false]; exact hy

/-- A definition `objDefs` keeps is a declaration of the symbol that is
not `.declaration`. -/
theorem Linked.mem_objDefs {L : Linked} {s : Sym} {x : Nat × GlobalVar} (h : x ∈ L.objDefs s) :
    x ∈ L.objDecls s ∧ x.2.status ≠ .declaration := by
  have h := List.mem_filter.1 (mem_keepFirstCommon h)
  refine ⟨h.1, ?_⟩
  obtain ⟨u, g⟩ := x
  have h2 := h.2
  dsimp only at h2 ⊢
  revert h2; cases g.status <;> decide

/-- A definition that is not common is one `objDefs` keeps. -/
theorem Linked.mem_objDefs_of {L : Linked} {s : Sym} {x : Nat × GlobalVar} (hd : x ∈ L.objDecls s)
    (hs : x.2.status ≠ .declaration) (hc : x.2.common = false) : x ∈ L.objDefs s :=
  mem_keepFirstCommon_of hc (List.mem_filter.2 ⟨hd, by
    obtain ⟨u, g⟩ := x
    dsimp only at hs ⊢
    revert hs; cases g.status <;> decide⟩)

/-- A symbol with a common definition has a common definition that
`objDefs` keeps (the first in link order). -/
theorem Linked.objDefs_common {L : Linked} {s : Sym} {x : Nat × GlobalVar} (hd : x ∈ L.objDecls s)
    (hs : x.2.status ≠ .declaration) (hc : x.2.common = true) : ∃ y ∈ L.objDefs s, y.2.common = true :=
  exists_common_keepFirstCommon hc (List.mem_filter.2 ⟨hd, by
    obtain ⟨u, g⟩ := x
    dsimp only at hs ⊢
    revert hs; cases g.status <;> decide⟩)

/-- A declaration of an object is an entry of a unit's `globals`. -/
theorem Linked.mem_objDecls_unit {L : Linked} {s : Sym} {d : Nat × GlobalVar} (h : d ∈ L.objDecls s) :
    ∃ P ∈ L.units, d.2 ∈ P.globals.toList := by
  unfold Linked.objDecls at h
  obtain ⟨⟨u, P⟩, hu, hg⟩ := List.mem_flatMap.1 h
  dsimp only at hg
  obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hg
  refine ⟨P, ?_, (List.mem_filter.1 hg').1⟩
  unfold Linked.unitsOf at hu
  split at hu
  · split at hu
    · rcases List.mem_singleton.1 hu with ⟨⟩
      exact List.mem_of_getElem? (by assumption)
    · cases hu
  · obtain ⟨⟨P', u'⟩, hm, he⟩ := List.mem_map.1 hu
    cases he
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hm)

/-- `Linked.WF.commons` of units with no common symbol. -/
theorem Linked.commons_none {L : Linked} (h : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.common = false) :
    ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, d.2.common = true →
      d.2.status = .tentative ∧ d.2.init = none ∧ ldAssigned.contains d.2.symbol = false ∧
        (∀ P ∈ L.units[d.1]?, ∀ g ∈ P.sharedGlobals.toList, g.symbol = d.2.symbol → g.attrs.weak = false) ∧
        ∃ n, objSize L.target (L.comps d.1) d.2.type.ty = some n ∧
        ∀ d' ∈ L.objDecls s, d'.2.common = true → d'.2.align = d.2.align ∧
          volRanges L.target (L.comps d'.1) n d'.2.type = volRanges L.target (L.comps d.1) n d.2.type := by
  intro s _ d hd hc
  obtain ⟨P, hP, hg⟩ := Linked.mem_objDecls_unit hd
  rw [h P hP _ hg] at hc; cases hc

/-- **Which common definition is kept does not matter**: any two common
definitions `d`, `d'` of an object of a well-formed link are tentative,
with no initialiser, have one alignment and one size `n`, give the same
initial bytes, `n` zeros (`initBytes`), and the same volatile bytes
(`volRanges`): the fields of the block `InitBlock.objUnit` makes of
one that come from these are those it would make of the other (its
kind, `objKind`, comes from the qualifiers, which `sameObjType` makes
agree). -/
theorem Linked.commonDefs_agree {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms)
    {d d' : Nat × GlobalVar} (hd : d ∈ L.objDecls s) (hd' : d' ∈ L.objDecls s)
    (hc : d.2.common = true) (hc' : d'.2.common = true) :
    d.2.status = .tentative ∧ d'.2.status = .tentative ∧ d.2.align = d'.2.align ∧
    ∃ n, objSize L.target (L.comps d.1) d.2.type.ty = some n ∧
      objSize L.target (L.comps d'.1) d'.2.type.ty = some n ∧
      initBytes L d.1 d.2 n = some (List.replicate n (.int 0)) ∧
      initBytes L d'.1 d'.2 n = some (List.replicate n (.int 0)) ∧
      volRanges L.target (L.comps d.1) n d.2.type = volRanges L.target (L.comps d'.1) n d'.2.type := by
  obtain ⟨hst, hi, -, -, n, hn, hal⟩ := hwf.commons s hs d hd hc
  obtain ⟨hst', hi', -, -, n', hn', -⟩ := hwf.commons s hs d' hd' hc'
  obtain ⟨ha, hv⟩ := hal d' hd' hc'
  have he : n = n' := hwf.sameSize s hs d hd d' hd' n n' hn hn'
  subst he
  exact ⟨hst, hst', ha.symm, n, hn, hn', by simp [initBytes, hi], by simp [initBytes, hi'], hv.symm⟩

/-- **`alignDef` of any definition**, common or not, that `objDefs` may
drop: a later common definition has the alignment of the kept one
(`Linked.WF.commons`). -/
theorem Linked.alignDef_of_def {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms)
    {x : Nat × GlobalVar} (hx : x ∈ L.objDecls s) (hst : x.2.status ≠ .declaration)
    {d' : Nat × GlobalVar} (hd' : d' ∈ L.objDecls s) : d'.2.align ∣ x.2.align := by
  cases hc : x.2.common
  · exact hwf.alignDef s hs x (Linked.mem_objDefs_of hx hst hc) d' hd'
  · obtain ⟨y, hy, hyc⟩ := Linked.objDefs_common hx hst hc
    have h1 := hwf.alignDef s hs y hy d' hd'
    obtain ⟨-, -, -, -, n, -, hal⟩ := hwf.commons s hs y (Linked.mem_objDefs hy).1 hyc
    rw [(hal x hx hc).1]
    exact h1

/-- In a well-formed program, every definition of a name with a common
definition is common (`WF.oneDef`: a common definition and another one
are two definitions). -/
theorem Linked.common_of_common {L : Linked} (hwf : L.WF) {s : Sym} (hs : s ∈ L.syms)
    {x : Nat × GlobalVar} (hx : x ∈ L.objDecls s) (hst : x.2.status ≠ .declaration) (hc : x.2.common = true)
    {x' : Nat × GlobalVar} (hx' : x' ∈ L.objDecls s) (hst' : x'.2.status ≠ .declaration) : x'.2.common = true := by
  cases hc' : x'.2.common
  · exfalso
    obtain ⟨y, hy, hyc⟩ := Linked.objDefs_common hx hst hc
    have h1 := Linked.mem_objDefs_of hx' hst' hc'
    have hle : (L.objDefs s).length ≤ 1 := by have := hwf.oneDef s hs; omega
    revert hy h1 hle
    generalize L.objDefs s = l
    intro hy h1 hle
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · cases hy
    · rw [List.mem_singleton] at hy h1
      rw [hy, ← h1, hc'] at hyc; cases hyc
    · simp at hle
  · rfl

theorem pairwise_zipIdx_le {α : Type} : ∀ (l : List α) (k : Nat), (l.zipIdx k).Pairwise (fun a b => a.2 ≤ b.2)
  | [], _ => List.Pairwise.nil
  | a :: l, k => by
    rw [List.zipIdx_cons]
    refine List.Pairwise.cons (fun b hb => ?_) (pairwise_zipIdx_le l (k + 1))
    have := List.le_snd_of_mem_zipIdx hb
    dsimp only
    omega

/-- `objDecls` lists the units in order. -/
theorem Linked.objDecls_sorted (L : Linked) (s : Sym) : (L.objDecls s).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold Linked.objDecls
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => Nat.le_refl _), ?_⟩
  unfold Linked.unitsOf
  split
  · split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  · rw [List.pairwise_map]
    refine (pairwise_zipIdx_le L.units 0).imp ?_
    intro a b h x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact h

/-- The common definition `keepFirstCommon` keeps is of the first unit
with one. -/
theorem keepFirstCommon_first : ∀ {l : List (Nat × GlobalVar)}, l.Pairwise (fun a b => a.1 ≤ b.1) →
    ∀ {x : Nat × GlobalVar}, x ∈ keepFirstCommon l → x.2.common = true →
    ∀ {y : Nat × GlobalVar}, y ∈ l → y.2.common = true → x.1 ≤ y.1
  | [], _, _, _, _, _, hy, _ => nomatch hy
  | d :: ds, hp, x, hx, hxc, y, hy, hyc => by
    rw [List.pairwise_cons] at hp
    unfold keepFirstCommon at hx
    by_cases hd : d.2.common = true
    · simp only [hd, ite_true] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_refl _
        · exact hp.1 y hy
      · have := (List.mem_filter.1 hx).2
        simp [hxc] at this
    · simp only [hd, Bool.false_eq_true, ite_false] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hxc hd
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyc hd
        · exact keepFirstCommon_first hp.2 hx hxc hy hyc

/-- **The kept common definition is of the first unit with one** (link
order). -/
theorem Linked.objDefs_first {L : Linked} {s : Sym} {x : Nat × GlobalVar} (hx : x ∈ L.objDefs s)
    (hc : x.2.common = true) {y : Nat × GlobalVar} (hy : y ∈ L.objDecls s) (hst : y.2.status ≠ .declaration)
    (hyc : y.2.common = true) : x.1 ≤ y.1 :=
  keepFirstCommon_first ((L.objDecls_sorted s).sublist List.filter_sublist) hx hc
    (List.mem_filter.2 ⟨hy, by
      obtain ⟨u, g⟩ := y
      dsimp only at hst ⊢
      revert hst; cases g.status <;> decide⟩) hyc

end VerifiedCC.C
