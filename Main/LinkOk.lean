/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Proof.Emit.DataLink

/-!
# The link succeeds (`link_ok`)

The model's linker (`Link.link`) succeeds on our components `ours`
followed by foreign components fit for the units (`ForeignFor`), placed
apart (`Placed`'s layout half), when our components satisfy `OursOk`:
what the compiled objects of linked C units satisfy (`Main/Links.lean`
proves it of `compileObj`'s objects). This file is the combinatorics of
`Link.link`'s checks, one by one; it knows nothing of the compiler.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Main.LinkOk

open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.Emit

/-! ## The source's names -/

section names
variable {units : List (Opts × CFrontend.Ast.Program)}

theorem mem_definedNames {n : Label} :
    n ∈ definedNames units ↔ ∃ s ∈ (srcOf units).syms, s.unit = none ∧ s.name = n ∧
      ((srcOf units).objDefs s ≠ [] ∨ (srcOf units).funDefs s ≠ []) := by
  unfold definedNames
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hp
    exact ⟨s, hs, hp.1, rfl, hp.2⟩
  · rintro ⟨s, hs, hu, rfl, hd⟩
    refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    exact ⟨hu, hd⟩

theorem mem_foreignSyms {n : Label} :
    n ∈ foreignSyms units ↔ ∃ s ∈ (srcOf units).syms, s.unit = none ∧ s.name = n ∧
      (srcOf units).objDefs s = [] ∧ (srcOf units).funDefs s = [] := by
  unfold foreignSyms
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hp
    exact ⟨s, hs, hp.1.1, rfl, hp.1.2, hp.2⟩
  · rintro ⟨s, hs, hu, rfl, ho, hf⟩
    refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff]
    exact ⟨⟨hu, ho⟩, hf⟩

theorem sym_eq {s s' : C.Sym} (hu : s.unit = none) (hu' : s'.unit = none) (hn : s.name = s'.name) : s = s' := by
  cases s; cases s'; simp_all

theorem not_defined_of_foreign {n : Label} (h : n ∈ foreignSyms units) : n ∉ definedNames units := by
  intro hd
  obtain ⟨s, -, hu, hn, ho, hf⟩ := mem_foreignSyms.mp h
  obtain ⟨s', -, hu', hn', hd'⟩ := mem_definedNames.mp hd
  have := sym_eq hu hu' (hn.trans hn'.symm)
  subst this
  rcases hd' with h | h
  · exact h ho
  · exact h hf

theorem foreign_of_writable {n : Label} (h : n ∈ writableNames units) : n ∈ foreignSyms units := by
  unfold writableNames at h
  unfold foreignSyms
  rw [List.mem_map] at h ⊢
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
  simp only [Bool.and_eq_true] at hp
  exact ⟨s, List.mem_filter.mpr ⟨hs, by simp only [Bool.and_eq_true]; exact hp.1⟩, rfl⟩

end names

/-! ## Symbol resolution -/

theorem mem_defsOf {cs : List Link.Component} {l : Label} {i : Nat} {d : Link.SymDef} :
    (i, d) ∈ Link.defsOf cs l ↔ ∃ c, cs[i]? = some c ∧ d ∈ c.defs ∧ d.name = l := by
  unfold Link.defsOf
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, j⟩, hc, d', ⟨hd, hn⟩, rfl, rfl⟩
    exact ⟨c, by rw [List.mem_zipIdx_iff_getElem?] at hc; simpa using hc, hd, hn⟩
  · rintro ⟨c, hc, hd, hn⟩
    exact ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, d, ⟨hd, hn⟩, rfl, rfl⟩

theorem flatMap_fst {α β : Type} (g : α → List β) :
    ∀ l : List (α × Nat), l.flatMap (fun x => g x.1) = (l.map Prod.fst).flatMap g
  | [] => rfl
  | x :: xs => by simp [flatMap_fst g xs]

theorem defsOf_snd (cs : List Link.Component) (l : Label) :
    (Link.defsOf cs l).map (·.2) = (cs.flatMap (·.defs)).filter (·.name == l) := by
  unfold Link.defsOf
  rw [List.map_flatMap]
  have : ∀ x : Link.Component × Nat, ((x.1.defs.filter (·.name == l)).map (x.2, ·)).map (·.2) =
      x.1.defs.filter (·.name == l) := by
    intro x; rw [List.map_map]; exact List.map_id' _
  simp only [this]
  rw [flatMap_fst (fun c : Link.Component => c.defs.filter (·.name == l)), List.zipIdx_map_fst, List.filter_flatMap]

/-- The strong definitions of `l`, as `Link.link`'s check counts them. -/
theorem strong_length (cs : List Link.Component) (l : Label) :
    ((Link.defsOf cs l).filter (!·.2.weak)).length =
      ((cs.flatMap (·.defs)).filter fun d => d.name == l && !d.weak).length := by
  have h1 : ((Link.defsOf cs l).filter (!·.2.weak)).length =
      (((Link.defsOf cs l).filter (!·.2.weak)).map (·.2)).length := (List.length_map _).symm
  have h2 : ((Link.defsOf cs l).filter (!·.2.weak)).map (·.2) = ((Link.defsOf cs l).map (·.2)).filter (!·.weak) := by
    rw [List.filter_map]; rfl
  rw [h1, h2, defsOf_snd, List.filter_filter]
  congr 2; funext d; exact Bool.and_comm _ _

theorem winner_mem {cs : List Link.Component} {l : Label} {i : Nat} {d : Link.SymDef}
    (h : Link.winner cs l = some (i, d)) : (i, d) ∈ Link.defsOf cs l := by
  simp only [Link.winner] at h
  split at h
  · rename_i x hx; cases h; exact List.mem_of_find?_eq_some hx
  · exact List.mem_of_mem_head? h

theorem winner_isSome {cs : List Link.Component} {l : Label} {x : Nat × Link.SymDef}
    (h : x ∈ Link.defsOf cs l) : (Link.winner cs l).isSome := by
  simp only [Link.winner]
  split
  · rfl
  · cases hd : Link.defsOf cs l with
    | nil => rw [hd] at h; cases h
    | cons y ys => rfl

/-- The one strong definition of `l` is the winner. -/
theorem winner_strong {cs : List Link.Component} {l : Label} {x : Nat × Link.SymDef}
    (hx : x ∈ Link.defsOf cs l) (hw : x.2.weak = false)
    (h1 : ((Link.defsOf cs l).filter (!·.2.weak)).length ≤ 1) : Link.winner cs l = some x := by
  simp only [Link.winner]
  have hxf : x ∈ (Link.defsOf cs l).filter (!·.2.weak) := List.mem_filter.mpr ⟨hx, by simp [hw]⟩
  cases hf : (Link.defsOf cs l).find? (fun d => !d.2.weak) with
  | none =>
    have := List.find?_eq_none.mp hf x hx
    simp [hw] at this
  | some y =>
    have hy : y ∈ (Link.defsOf cs l).filter (!·.2.weak) :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hf, by have := List.find?_some hf; simpa using this⟩
    have : y = x := by
      generalize (Link.defsOf cs l).filter (!·.2.weak) = F at h1 hxf hy
      match F, h1, hxf, hy with
      | [a], _, hx', hy' => simp at hx' hy'; rw [hx', hy']
      | a :: b :: _, h, _, _ => simp at h
    simp [this]

/-! ## Erasure -/

theorem erase_base (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).base = p.base := rfl

theorem erase_kind (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).kind = p.kind := rfl

theorem erase_foreign (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).foreign = c.foreign := rfl

theorem erase_size (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).size = p.size := by
  unfold Link.erase Link.Piece.size
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply]
  split
  · split <;> rfl
  · rfl

theorem erase_hi (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).hi = p.hi := by
  unfold Link.Piece.hi; rw [erase_size]; rfl

/-- A label is erased when its component defines it and loses resolution. -/
def Erased (cs : List Link.Component) (i : Nat) (c : Link.Component) (l : Label) : Bool :=
  c.defs.any (·.name == l) && Link.preempted cs i l

theorem erase_labels (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).labels = p.labels.filter (fun l => !Erased cs i c l) := by
  unfold Link.erase Link.Piece.labels
  simp only [List.filterMap_map]
  rw [List.filter_filterMap]
  congr 1
  funext d
  simp only [Function.comp_apply]
  cases hd : d.directive with
  | label l =>
    unfold Erased
    cases hb : (c.defs.any (·.name == l) && Link.preempted cs i l) <;> simp [hd, hb, Option.filter]
  | _ => simp [hd]

/-- Erasure changes only labels, into opaque bytes of the same size. -/
theorem mem_erase_dirs {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component}
    {d : Link.SDir} (h : d ∈ (Link.erase cs i p c).dirs) :
    d ∈ p.dirs ∨ (d.directive = .byteArray ByteArray.empty ∧ ∃ l d', d' ∈ p.dirs ∧ d'.directive = .label l) := by
  unfold Link.erase at h
  simp only [List.mem_map] at h
  obtain ⟨d', hd', rfl⟩ := h
  split
  · rename_i l hl
    split
    · exact .inr ⟨rfl, l, d', hd', hl⟩
    · exact .inl hd'
  · exact .inl hd'

/-! ## Sorting -/

theorem insertBy_sorted {α : Type} (key : α → Nat) (x : α) :
    ∀ l : List α, l.Pairwise (fun a b => key a ≤ key b) → (Link.insertBy key x l).Pairwise (fun a b => key a ≤ key b)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    unfold Link.insertBy
    split
    · rename_i hxy
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (List.rel_of_pairwise_cons h hz)
    · rename_i hxy
      refine List.Pairwise.cons ?_ (insertBy_sorted key x ys (List.Pairwise.of_cons h))
      intro z hz
      rcases (mem_insertBy key x z ys).mp hz with rfl | hz'
      · omega
      · exact List.rel_of_pairwise_cons h hz'

theorem sortBy_sorted {α : Type} (key : α → Nat) :
    ∀ l : List α, (Link.sortBy key l).Pairwise (fun a b => key a ≤ key b)
  | [] => List.Pairwise.nil
  | x :: xs => by
    simp only [Link.sortBy, List.foldr_cons]
    exact insertBy_sorted key x _ (sortBy_sorted key xs)

/-! ## Our components -/

/-- The `content` check of `Link.Linked.wfErrors` on one piece. -/
def contentOk (p : Link.Piece) : Bool :=
  p.dirs.all fun d => match p.kind, d.directive with
    | .text, _ => true
    | .bss, .label _ => true
    | .bss, .byteArray arr => arr.size == 0
    | .bss, _ => false
    | _, .instr _ => false
    | _, _ => true

/-- **What the link asks of our components**: what the compiled objects
of linked C units satisfy (`Main/Links.lean`). -/
structure OursOk (units : List (Opts × CFrontend.Ast.Program)) (ours : List Link.Component) : Prop where
  notForeign : ∀ c ∈ ours, c.foreign = false
  strong : ∀ c ∈ ours, ∀ d ∈ c.defs, d.weak = false
  defLabel : ∀ c ∈ ours, ∀ d ∈ c.defs, d.name ∈ c.labels
  defDefined : ∀ c ∈ ours, ∀ d ∈ c.defs, d.name ∈ definedNames units
  defsNodup : ((ours.flatMap (·.defs)).map (·.name)).Nodup
  definedHas : ∀ n ∈ definedNames units, ∃ c ∈ ours, ∃ d ∈ c.defs, d.name = n
  labelsNodup : (ours.flatMap Link.Component.labels).Nodup
  labelsIn : ∀ c ∈ ours, ∀ l ∈ c.labels, Reserved units l ∨ l ∈ definedNames units
  mentions : ∀ c ∈ ours, ∀ l ∈ c.mentions, l ∈ c.labels ∨ l ∈ definedNames units ∨ l ∈ foreignSyms units
  content : ∀ c ∈ ours, ∀ p ∈ c.pieces, contentOk p = true
  noMods : ∀ c ∈ ours, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs, Directive.symMods d.directive = []
  labelSize : ∀ c ∈ ours, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs, ∀ l, d.directive = .label l → d.size = 0
  writable : ∀ c ∈ ours, ∀ x ∈ c.writable,
    (∃ c' ∈ ours, ∃ p ∈ c'.pieces, (p.kind = .data ∨ p.kind = .bss) ∧ x.1 ∈ p.labels) ∨ x.1 ∈ writableNames units

/-! ## List facts -/

theorem perm_insertBy' {α : Type} (key : α → Nat) (x : α) : ∀ l : List α, (Link.insertBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold Link.insertBy
    split
    · exact .refl _
    · exact ((perm_insertBy' key x ys).cons y).trans (.swap x y ys)

theorem perm_sortBy' {α : Type} (key : α → Nat) : ∀ l : List α, (Link.sortBy key l).Perm l
  | [] => .refl _
  | x :: xs => by
    show (Link.insertBy key x (Link.sortBy key xs)).Perm (x :: xs)
    exact (perm_insertBy' key x _).trans ((perm_sortBy' key xs).cons x)

theorem rel_of_zip_tail {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ {x y : α}, (x, y) ∈ l.zip l.tail → R x y
  | [], _, _, _, h => by cases h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, hp, x, y, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact List.rel_of_pairwise_cons hp (List.mem_cons_self)
    · exact rel_of_zip_tail (List.Pairwise.of_cons hp) h

/-- Two elements of a list whose images have distinct elements, sharing an
element of their images, are at one index. -/
theorem idx_eq_of_nodup {α β : Type} {f : α → List β} {L : List α} (h : (L.flatMap f).Nodup)
    {i j : Nat} {a b : α} (ha : L[i]? = some a) (hb : L[j]? = some b) {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) :
    i = j := by
  have hp := (List.pairwise_flatMap.mp h).2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd rfl (hp i j hi hj hlt x hxa x hxb)
  · exact heq
  · exact absurd rfl (hp j i hj hi hlt x hxb x hxa)

theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} {L : List α} (h : (L.flatMap f).Nodup) {a : α}
    (ha : a ∈ L) : (f a).Nodup :=
  (List.pairwise_flatMap.mp h).1 a ha

theorem mem_append_idx {α : Type} {xs ys : List α} {i : Nat} {c : α} (h : (xs ++ ys)[i]? = some c) :
    (i < xs.length ∧ xs[i]? = some c) ∨ (xs.length ≤ i ∧ ys[i - xs.length]? = some c) := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h; exact .inl ⟨hi, h⟩
  · rw [List.getElem?_append_right (by omega)] at h; exact .inr ⟨by omega, h⟩

/-! ## The link -/

section link
variable {units : List (Opts × CFrontend.Ast.Program)} {ours foreign : List Link.Component} {envRet : Label}

/-- A component of the link that is not foreign is one of ours. -/
theorem idx_cases (hF : ForeignFor units foreign envRet) {i : Nat} {c : Link.Component}
    (h : (ours ++ foreign)[i]? = some c) :
    (i < ours.length ∧ ours[i]? = some c) ∨ (ours.length ≤ i ∧ foreign[i - ours.length]? = some c ∧ c.foreign = true) := by
  rcases mem_append_idx h with h | ⟨hl, h⟩
  · exact .inl h
  · exact .inr ⟨hl, h, hF.isForeign c (List.mem_of_getElem? h)⟩

theorem mem_defsOf_of {cs : List Link.Component} {c : Link.Component} (hc : c ∈ cs) {d : Link.SymDef}
    (hd : d ∈ c.defs) : ∃ i, cs[i]? = some c ∧ (i, d) ∈ Link.defsOf cs d.name := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨i, hi, mem_defsOf.mpr ⟨c, hi, hd, rfl⟩⟩

/-- At most one strong definition of each name: `multiplyDefined`. -/
theorem strong_le (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) (l : Label) :
    ((Link.defsOf (ours ++ foreign) l).filter (!·.2.weak)).length ≤ 1 := by
  rw [strong_length, List.flatMap_append, List.filter_append, List.length_append]
  by_cases hl : l ∈ definedNames units
  · have h1 : ((foreign.flatMap (·.defs)).filter fun d => d.name == l && !d.weak) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro d hd
      obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp hd
      by_cases hn : d.name = l
      · simp [hF.weakOfDefined c hc d hd (hn ▸ hl)]
      · simp [hn]
    rw [h1, List.length_nil, Nat.add_zero]
    have hnd := hO.defsNodup
    have hsub : (((ours.flatMap (·.defs)).filter fun d => d.name == l && !d.weak).map (·.name)).Nodup :=
      (List.filter_sublist.map _).nodup hnd
    have hall : ∀ d ∈ ((ours.flatMap (·.defs)).filter fun d => d.name == l && !d.weak), d.name = l := by
      intro d hd
      have := (List.mem_filter.mp hd).2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    generalize ((ours.flatMap (·.defs)).filter fun d => d.name == l && !d.weak) = F at hsub hall ⊢
    match F, hsub, hall with
    | [], _, _ => simp
    | [_], _, _ => simp
    | a :: b :: _, hs, ha =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hs
      exact absurd (.inl ((ha a (by simp)).trans (ha b (by simp)).symm)) hs.1
  · have h0 : ((ours.flatMap (·.defs)).filter fun d => d.name == l && !d.weak) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro d hd
      obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp hd
      have := hO.defDefined c hc d hd
      by_cases hn : d.name = l
      · exact absurd (hn ▸ this) hl
      · simp [hn]
    rw [h0, List.length_nil, Nat.zero_add]
    exact hF.oneStrong l

theorem ours_idx {i : Nat} {c : Link.Component} (hc : ours[i]? = some c) : (ours ++ foreign)[i]? = some c := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc

theorem foreign_idx {j : Nat} {c : Link.Component} (hc : foreign[j]? = some c) :
    (ours ++ foreign)[ours.length + j]? = some c := by
  rw [List.getElem?_append_right (by omega)]; simpa using hc

/-- Our definitions win resolution. -/
theorem winner_ours (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {i : Nat} {c : Link.Component}
    (hc : ours[i]? = some c) {d : Link.SymDef} (hd : d ∈ c.defs) :
    Link.winner (ours ++ foreign) d.name = some (i, d) :=
  winner_strong (mem_defsOf.mpr ⟨c, ours_idx hc, hd, rfl⟩) (hO.strong c (List.mem_of_getElem? hc) d hd)
    (strong_le hO hF _)

theorem winner_defined (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {l : Label}
    (hl : l ∈ definedNames units) : ∃ i c d, ours[i]? = some c ∧ d ∈ c.defs ∧ d.name = l ∧
      Link.winner (ours ++ foreign) l = some (i, d) := by
  obtain ⟨c, hc, d, hd, rfl⟩ := hO.definedHas l hl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨i, c, d, hi, hd, rfl, winner_ours hO hF hi hd⟩

/-- The winner of a name the units do not define is a foreign definition. -/
theorem winner_not_defined (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {l : Label}
    (hl : l ∉ definedNames units) {i : Nat} {d : Link.SymDef} (h : Link.winner (ours ++ foreign) l = some (i, d)) :
    ours.length ≤ i ∧ ∃ c, foreign[i - ours.length]? = some c ∧ d ∈ c.defs ∧ d.name = l := by
  obtain ⟨c, hc, hd, hn⟩ := mem_defsOf.mp (winner_mem h)
  rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨hle, hc', -⟩
  · exact absurd (hn ▸ hO.defDefined c (List.mem_of_getElem? hc') d hd) hl
  · exact ⟨hle, c, hc', hd, hn⟩

theorem foreign_label_idx (hF : ForeignFor units foreign envRet) {j j' : Nat} {c c' : Link.Component}
    (hc : foreign[j]? = some c) (hc' : foreign[j']? = some c') {l : Label} (hl : l ∈ c.labels)
    (hl' : l ∈ c'.labels) : j = j' :=
  idx_eq_of_nodup hF.labelsNodup hc hc' hl hl'

/-- Our components lose no label. -/
theorem not_erased_ours (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {i : Nat}
    {c : Link.Component} (hc : ours[i]? = some c) (l : Label) : Erased (ours ++ foreign) i c l = false := by
  unfold Erased
  cases hany : c.defs.any (·.name == l)
  · rfl
  · obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp hany
    have hn' : d.name = l := by simpa using hn
    have hw := winner_ours hO hF hc hd
    rw [hn'] at hw
    simp [Link.preempted, hw]

/-- A foreign label that is no name the units define is not erased. -/
theorem not_erased_foreign (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {j : Nat}
    {c : Link.Component} (hc : foreign[j]? = some c) {l : Label} (hl : l ∈ c.labels)
    (hnd : l ∉ definedNames units) : Erased (ours ++ foreign) (ours.length + j) c l = false := by
  unfold Erased
  cases hany : c.defs.any (·.name == l)
  · rfl
  · obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp hany
    have hn' : d.name = l := by simpa using hn
    have hmem : (ours.length + j, d) ∈ Link.defsOf (ours ++ foreign) l := mem_defsOf.mpr ⟨c, foreign_idx hc, hd, hn'⟩
    obtain ⟨⟨i, d'⟩, hw⟩ := Option.isSome_iff_exists.mp (winner_isSome hmem)
    obtain ⟨hle, c', hc', hd', hn''⟩ := winner_not_defined hO hF hnd hw
    have := foreign_label_idx hF hc' hc (hn'' ▸ hF.defLabels c' (List.mem_of_getElem? hc') d' hd') hl
    have hi : i = ours.length + j := by omega
    simp [Link.preempted, hw, hi]

/-- A foreign label that is a name the units define is erased. -/
theorem erased_foreign (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {j : Nat}
    {c : Link.Component} (hc : foreign[j]? = some c) {l : Label} (hl : l ∈ c.labels)
    (hd : l ∈ definedNames units) : Erased (ours ++ foreign) (ours.length + j) c l = true := by
  obtain ⟨d, hdc, hn, -⟩ := (hF.labelsApart c (List.mem_of_getElem? hc) l hl).2 hd
  obtain ⟨i, c', d', hc', hd', hn', hw⟩ := winner_defined hO hF hd
  have hi : i < ours.length := (List.getElem?_eq_some_iff.mp hc').1
  unfold Erased
  have hany : c.defs.any (·.name == l) = true := List.any_eq_true.mpr ⟨d, hdc, by simp [hn]⟩
  simp only [hany, Bool.true_and, Link.preempted, hw]
  simp only [bne_iff_ne, ne_eq]
  omega

/-! ### The placed pieces -/

/-- The pieces of the link, each erased as resolution asks (`Link.link`). -/
def placedPieces (cs : List Link.Component) : List Link.Piece :=
  cs.zipIdx.flatMap fun x => x.1.pieces.map fun p => Link.erase cs x.2 p x.1

theorem mem_placedPieces {cs : List Link.Component} {q : Link.Piece} :
    q ∈ placedPieces cs ↔ ∃ i c p, cs[i]? = some c ∧ p ∈ c.pieces ∧ q = Link.erase cs i p c := by
  unfold placedPieces
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨c, i⟩, hci, p, hp, rfl⟩
    exact ⟨i, c, p, by simpa using List.mem_zipIdx_iff_getElem?.mp hci, hp, rfl⟩
  · rintro ⟨i, c, p, hc, hp, rfl⟩
    exact ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc), p, hp, rfl⟩

/-- What `Apart` reads of a piece. -/
def pkey (p : Link.Piece) : Nat × Nat × Nat := (p.base, p.hi, p.kind.rank)

def KApart (x y : Nat × Nat × Nat) : Prop :=
  (x.1 ≤ y.1 → x.2.1 ≤ y.1 ∧ x.2.2 ≤ y.2.2) ∧ (y.1 ≤ x.1 → y.2.1 ≤ x.1 ∧ y.2.2 ≤ x.2.2)

theorem pairwise_apart_iff (l : List Link.Piece) : l.Pairwise Apart ↔ (l.map pkey).Pairwise KApart := by
  rw [List.pairwise_map]; rfl

theorem placed_keys (cs : List Link.Component) :
    (placedPieces cs).map pkey = (cs.flatMap (·.pieces)).map pkey := by
  unfold placedPieces
  rw [List.map_flatMap, List.map_flatMap]
  have : ∀ x : Link.Component × Nat, (x.1.pieces.map fun p => Link.erase cs x.2 p x.1).map pkey = x.1.pieces.map pkey := by
    intro x
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, pkey, erase_base, erase_hi, erase_kind]
  simp only [this]
  rw [flatMap_fst (fun c : Link.Component => c.pieces.map pkey), List.zipIdx_map_fst]

theorem placed_apart {cs : List Link.Component} (h : (cs.flatMap (·.pieces)).Pairwise Apart) :
    (placedPieces cs).Pairwise Apart := by
  rw [pairwise_apart_iff, placed_keys, ← pairwise_apart_iff]; exact h

theorem apart_symm {p q : Link.Piece} (h : Apart p q) : Apart q p := ⟨h.2, h.1⟩

/-- A foreign component's pieces hold labels and opaque bytes, also after erasure. -/
theorem erase_dir_cases {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component} {d : Link.SDir}
    (h : d ∈ (Link.erase cs i p c).dirs) : d ∈ p.dirs ∨ d.directive = .byteArray ByteArray.empty := by
  rcases mem_erase_dirs h with h | ⟨h, -⟩
  · exact .inl h
  · exact .inr h

theorem labels_sub_erase {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component} :
    List.Sublist (Link.erase cs i p c).labels p.labels := by
  rw [erase_labels]; exact List.filter_sublist

theorem mem_erase_labels {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component} {l : Label} :
    l ∈ (Link.erase cs i p c).labels ↔ l ∈ p.labels ∧ Erased cs i c l = false := by
  rw [erase_labels, List.mem_filter]; simp

/-- The labels of the placed pieces are distinct. -/
theorem placed_labels_nodup (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) :
    ((placedPieces (ours ++ foreign)).flatMap Link.Piece.labels).Nodup := by
  unfold placedPieces
  rw [List.flatMap_assoc]
  apply List.pairwise_flatMap.mpr
  -- Within one component.
  have hcomp : ∀ (i : Nat) (c : Link.Component), (ours ++ foreign)[i]? = some c → c.labels.Nodup := by
    intro i c hc
    rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', -⟩
    · exact nodup_of_mem_flatMap hO.labelsNodup (List.mem_of_getElem? hc')
    · exact nodup_of_mem_flatMap hF.labelsNodup (List.mem_of_getElem? hc')
  have hsub : ∀ (x : Link.Component × Nat),
      List.Sublist ((x.1.pieces.map fun p => Link.erase (ours ++ foreign) x.2 p x.1).flatMap Link.Piece.labels)
        x.1.labels := by
    intro x
    rw [List.flatMap_map]
    unfold Link.Component.labels
    induction x.1.pieces with
    | nil => exact List.Sublist.slnil
    | cons p ps ih => simp only [List.flatMap_cons]; exact labels_sub_erase.append ih
  have hmem : ∀ (x : Link.Component × Nat) l,
      l ∈ (x.1.pieces.map fun p => Link.erase (ours ++ foreign) x.2 p x.1).flatMap Link.Piece.labels →
        l ∈ x.1.labels ∧ Erased (ours ++ foreign) x.2 x.1 l = false := by
    intro x l hl
    rw [List.flatMap_map] at hl
    obtain ⟨p, hp, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨hl, he⟩ := mem_erase_labels.mp hl
    exact ⟨List.mem_flatMap.mpr ⟨p, hp, hl⟩, he⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · have hc : (ours ++ foreign)[x.2]? = some x.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hx
    exact (hsub x).nodup (hcomp _ _ hc)
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab l hl l' hl' heq
    subst heq
    simp only [List.getElem_zipIdx, Nat.zero_add] at hl hl'
    have ha' : a < (ours ++ foreign).length := by simpa using ha
    have hb' : b < (ours ++ foreign).length := by simpa using hb
    have hza : (ours ++ foreign)[a]? = some (ours ++ foreign)[a] := List.getElem?_eq_getElem ha'
    have hzb : (ours ++ foreign)[b]? = some (ours ++ foreign)[b] := List.getElem?_eq_getElem hb'
    obtain ⟨hla, hea⟩ := hmem ((ours ++ foreign)[a], a) l hl
    obtain ⟨hlb, heb⟩ := hmem ((ours ++ foreign)[b], b) l hl'
    simp only at hla hea hlb heb
    rcases idx_cases hF hza with ⟨hia, hca⟩ | ⟨hia, hca, -⟩ <;>
      rcases idx_cases hF hzb with ⟨hib, hcb⟩ | ⟨hib, hcb, -⟩
    · exact absurd (idx_eq_of_nodup hO.labelsNodup hca hcb hla hlb) (by omega)
    · -- `l` is ours and foreign: a name the units define, erased in the foreign component.
      have hl1 : l ∈ definedNames units := by
        rcases hO.labelsIn _ (List.mem_of_getElem? hca) l hla with h | h
        · exact absurd h (hF.labelsApart _ (List.mem_of_getElem? hcb) l hlb).1
        · exact h
      have := erased_foreign hO hF hcb hlb hl1
      rw [show ours.length + (b - ours.length) = b by omega] at this
      rw [this] at heb; cases heb
    · omega
    · exact absurd (foreign_label_idx hF hca hcb hla hlb) (by omega)

/-! ### Well-formedness of the linked program -/

theorem content_dir (k : Link.SecKind) (d : Link.SDir)
    (h : (∃ l, d.directive = .label l) ∨ d.directive = .byteArray ByteArray.empty) :
    (match k, d.directive with
      | .text, _ => true
      | .bss, .label _ => true
      | .bss, .byteArray arr => arr.size == 0
      | .bss, _ => false
      | _, .instr _ => false
      | _, _ => true) = true := by
  rcases h with ⟨l, h⟩ | h <;> rw [h] <;> cases k <;> rfl

/-- Every directive of a placed piece: one of its component's (labels
or opaque bytes for a foreign one), or opaque bytes from erasure. -/
theorem placed_dir (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) {q : Link.Piece}
    (hq : q ∈ placedPieces (ours ++ foreign)) :
    ∃ i c p, (ours ++ foreign)[i]? = some c ∧ p ∈ c.pieces ∧ q = Link.erase (ours ++ foreign) i p c ∧
      ∀ d ∈ q.dirs, (c ∈ ours ∧ d ∈ p.dirs) ∨ (∃ l, d = ⟨.label l, 0⟩) ∨ d.directive = .byteArray ByteArray.empty := by
  obtain ⟨i, c, p, hc, hp, rfl⟩ := mem_placedPieces.mp hq
  refine ⟨i, c, p, hc, hp, rfl, fun d hd => ?_⟩
  rcases erase_dir_cases hd with hd | hd
  · rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', -⟩
    · exact .inl ⟨List.mem_of_getElem? hc', hd⟩
    · exact .inr (hF.opaqueDirs c (List.mem_of_getElem? hc') p hp d hd)
  · exact .inr (.inr hd)

theorem dups_nil {ls : List Label} (h : ls.Nodup) :
    (ls.zipIdx.filter fun (x : Label × Nat) => (ls.take x.2).contains x.1) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro ⟨l, i⟩ hm
  have hi := List.mem_zipIdx_iff_getElem?.mp hm
  simp only at hi ⊢
  rw [List.contains_iff_mem]
  intro ht
  obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem ht
  rw [List.getElem_take] at hjl
  have hj' : j < i := by simpa using (Nat.lt_min.mp (List.length_take ▸ hj)).1
  obtain ⟨hil, hil'⟩ := List.getElem?_eq_some_iff.mp hi
  have := (List.nodup_iff_pairwise_ne.mp h)
  rw [List.pairwise_iff_getElem] at this
  exact this j i (by omega) hil hj' (hjl.trans hil'.symm)

theorem wf_of (hO : OursOk units ours) (hF : ForeignFor units foreign envRet)
    (hhi : ∀ p ∈ (ours ++ foreign).flatMap (·.pieces), p.hi ≤ 2 ^ 47)
    (hap : ((ours ++ foreign).flatMap (·.pieces)).Pairwise Apart)
    (L : Link.Linked) (hp : L.pieces = Link.sortBy (·.base) (placedPieces (ours ++ foreign)))
    (hext : ∀ x ∈ L.externs, x.2 ≤ 6) : L.wfErrors = [] := by
  have hperm := perm_sortBy' (·.base) (placedPieces (ours ++ foreign))
  rw [← hp] at hperm
  have hsorted : L.pieces.Pairwise (fun a b => a.base ≤ b.base) := hp ▸ sortBy_sorted _ _
  have hSA : L.pieces.Pairwise Apart := (placed_apart hap).perm hperm.symm apart_symm
  have hmem : ∀ q ∈ L.pieces, q ∈ placedPieces (ours ++ foreign) := fun q hq => hperm.subset hq
  unfold Link.Linked.wfErrors
  simp only [List.append_eq_nil_iff]
  refine ⟨⟨⟨⟨⟨⟨?order, ?high⟩, ?dups⟩, ?content⟩, ?opq⟩, ?arity⟩, ?mods⟩
  case order =>
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨x, y⟩ hxy
    have hle := rel_of_zip_tail hsorted hxy
    have hA := rel_of_zip_tail hSA hxy
    simp [hA.1 hle]
  case high =>
    rw [ite_eq_left]
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨i, c, p, hc, hp', rfl⟩ := mem_placedPieces.mp (hmem q hq)
    rw [erase_hi]
    simpa using hhi p (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hp'⟩)
  case dups =>
    rw [dups_nil, List.map_nil]
    exact (hperm.flatMap_right _).nodup_iff.mpr (placed_labels_nodup hO hF)
  case content =>
    apply List.filterMap_eq_nil_iff.mpr
    intro q hq
    obtain ⟨i, c, p, hc, hp', rfl, hd⟩ := placed_dir hO hF (hmem q hq)
    rw [ite_eq_left]
    apply List.all_eq_true.mpr
    intro d hdm
    rcases hd d hdm with ⟨hco, hdp⟩ | ⟨l, rfl⟩ | hb
    · exact List.all_eq_true.mp (hO.content c hco p hp') d hdp
    · exact content_dir _ _ (.inl ⟨l, rfl⟩)
    · exact content_dir _ _ (.inr hb)
  case opq =>
    apply List.filterMap_eq_nil_iff.mpr
    intro q hq
    obtain ⟨i, c, p, hc, hp', rfl, hd⟩ := placed_dir hO hF (hmem q hq)
    rw [ite_eq_left]
    rw [erase_foreign]
    rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', hf⟩
    · simp [hO.notForeign c (List.mem_of_getElem? hc')]
    · simp only [hf, Bool.not_true, Bool.false_or]
      apply List.all_eq_true.mpr
      intro d hdm
      rcases hd d hdm with ⟨hco, -⟩ | ⟨l, rfl⟩ | hb
      · simp [hO.notForeign c hco] at hf
      · rfl
      · rw [hb]; rfl
  case arity =>
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨g, n⟩ hx
    simp [hext _ hx]
  case mods =>
    apply List.flatMap_eq_nil_iff.mpr
    intro q hq
    obtain ⟨i, c, p, hc, hp', rfl, hd⟩ := placed_dir hO hF (hmem q hq)
    apply List.flatMap_eq_nil_iff.mpr
    intro d hdm
    rcases hd d hdm with ⟨hco, hdp⟩ | ⟨l, rfl⟩ | hb
    · rw [hO.noMods c hco p hp' d hdp]; rfl
    · rfl
    · rw [hb]; rfl

/-- **Our modifiable objects are after the read-only data**: at a
`.data` or `.bss` piece of the link. -/
theorem writable_after (hO : OursOk units ours) (hF : ForeignFor units foreign envRet)
    (L : Link.Linked) (hp : L.pieces = Link.sortBy (·.base) (placedPieces (ours ++ foreign)))
    (hwf : L.wfErrors = []) {c : Link.Component} (hc : c ∈ ours) {x : Label × Nat} (hx : x ∈ c.writable)
    {a : Int64} (ha : L.addr x.1 = some a) : (L.hull .rodata).2 ≤ a.toBitVec.toNat := by
  -- The piece holding the label.
  obtain ⟨i, c', p, hc', hp', hk, hl, hne, hsz⟩ : ∃ i c' p, (ours ++ foreign)[i]? = some c' ∧ p ∈ c'.pieces ∧
      (p.kind = .data ∨ p.kind = .bss) ∧ x.1 ∈ p.labels ∧ Erased (ours ++ foreign) i c' x.1 = false ∧
      ∀ d ∈ p.dirs, ∀ l, d.directive = .label l → d.size = 0 := by
    rcases hO.writable c hc x hx with ⟨c', hc'm, p, hp', hk, hl⟩ | hw
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc'm
      exact ⟨i, c', p, ours_idx hi, hp', hk, hl, not_erased_ours hO hF hi _, hO.labelSize c' hc'm p hp'⟩
    · have hfs := foreign_of_writable hw
      obtain ⟨c', hc'm, d, hd, hn⟩ := hF.defines _ hfs
      have hlab := hn ▸ hF.defLabels c' hc'm d hd
      obtain ⟨p, hp', hl⟩ := List.mem_flatMap.mp hlab
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc'm
      refine ⟨ours.length + j, c', p, foreign_idx hj, hp', hF.writable c' hc'm p hp' _ hl hw, hl,
        not_erased_foreign hO hF hj hlab (not_defined_of_foreign hfs), fun d hd l hdl => ?_⟩
      rcases hF.opaqueDirs c' hc'm p hp' d hd with ⟨l', rfl⟩ | hb
      · rfl
      · rw [hb] at hdl; cases hdl
  let q := Link.erase (ours ++ foreign) i p c'
  have hq : q ∈ L.pieces := by
    rw [hp, mem_sortBy, mem_placedPieces]; exact ⟨i, c', p, hc', hp', rfl⟩
  have hql : x.1 ∈ q.labels := mem_erase_labels.mpr ⟨hl, hne⟩
  -- The label's directive, of size zero.
  obtain ⟨d, hdq, hdl⟩ : ∃ d ∈ q.dirs, d.directive = .label x.1 := by
    have := hql
    unfold Link.Piece.labels at this
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp this
    refine ⟨d, hd, ?_⟩
    split at hdl
    · rename_i l h; cases hdl; exact h
    · cases hdl
  have hd0 : d.size = 0 := by
    rcases erase_dir_cases hdq with hd | hb
    · exact hsz d hd _ hdl
    · rw [hb] at hdl; cases hdl
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hdq
  have hd' : d = ⟨.label x.1, 0⟩ := by cases d; simp_all
  rw [hd'] at hsplit
  have hpl := labelPlacement hwf q hq pre x.1 post hsplit
  unfold symNat at hpl
  rw [ha] at hpl
  simp only [Option.map_some, Option.some.injEq] at hpl
  rw [hpl]
  have hqk : q.kind = .data ∨ q.kind = .bss := hk
  -- Every read-only piece ends before `q`.
  unfold Link.Linked.hull
  split
  · exact Nat.zero_le _
  · rename_i r rs hrs
    have hz : (rs.getLast?.getD r) ∈ L.ofKind .rodata := by
      rw [hrs]
      cases h : rs.getLast? with
      | none => exact List.mem_cons_self
      | some z => exact List.mem_cons_of_mem _ (List.mem_of_getLast? h)
    unfold Link.Linked.ofKind at hz
    obtain ⟨hzm, hzk⟩ := List.mem_filter.mp hz
    have hzk : (rs.getLast?.getD r).kind = .rodata := by simpa using hzk
    rcases pairwise_total (wf_sorted hwf) hzm hq with he | hle | hle
    · rw [he] at hzk; rcases hqk with h | h <;> rw [h] at hzk <;> cases hzk
    · have := hle.1; omega
    · have := hle.2
      rw [hzk] at this
      rcases hqk with h | h <;> rw [h] at this <;> simp [Link.SecKind.rank] at this

theorem externs_le (hO : OursOk units ours) (hF : ForeignFor units foreign envRet) (ns : List Label) :
    ∀ x ∈ List.filterMap (fun (x : Bool × Link.SymDef) =>
        if (x.1 && x.2.func) = true then Option.map (fun n => (x.2.name, n)) x.2.arity else none)
      (List.filterMap (fun l => Option.map (fun (x : Nat × Link.SymDef) =>
        ((Option.map Link.Component.foreign (ours ++ foreign)[x.1]?).getD true, x.2))
        (Link.winner (ours ++ foreign) l)) ns), x.2 ≤ 6 := by
  intro x hx
  obtain ⟨⟨f, d⟩, hy, hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨l, -, hy⟩ := List.mem_filterMap.mp hy
  obtain ⟨⟨i, d'⟩, hw, he⟩ := Option.map_eq_some_iff.mp hy
  cases he
  obtain ⟨c, hc, hd, -⟩ := mem_defsOf.mp (winner_mem hw)
  simp only [hc, Option.map_some, Option.getD_some] at hx
  split at hx
  · rename_i hfl
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [Bool.and_eq_true] at hfl
    rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', -⟩
    · rw [hO.notForeign c (List.mem_of_getElem? hc')] at hfl; cases hfl.1
    · exact hF.arity c (List.mem_of_getElem? hc') d' hd n hn
  · cases hx

end link

theorem link_ok {units : List (Opts × CFrontend.Ast.Program)} {ours foreign : List Link.Component} {envRet : Label}
    (hO : OursOk units ours) (hF : ForeignFor units foreign envRet)
    (hhi : ∀ p ∈ (ours ++ foreign).flatMap (·.pieces), p.hi ≤ 2 ^ 47)
    (hap : ((ours ++ foreign).flatMap (·.pieces)).Pairwise Apart) :
    ∃ L, Link.link (ours ++ foreign) envRet = .ok L := by
  unfold Link.link
  simp only []
  refine ⟨_, ite_eq_left_iff.mpr fun h => absurd ?_ h⟩
  simp only [List.isEmpty_iff, List.append_eq_nil_iff]
  refine ⟨⟨⟨⟨⟨⟨?multi, ?undef⟩, ?notLabel⟩, ?noArity⟩, ?wf⟩, ?env⟩, ?ro⟩
  case multi =>
    apply List.filterMap_eq_nil_iff.mpr
    intro l _
    simp [strong_le hO hF l]
  case undef =>
    apply List.flatMap_eq_nil_iff.mpr
    intro ⟨c, i⟩ hci
    have hc : (ours ++ foreign)[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hci
    dsimp only
    split
    · rfl
    · rename_i hfor
      rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, -, hf⟩
      · apply List.map_eq_nil_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro l hl
        have hl := List.mem_eraseDups.mp hl
        obtain ⟨hm, hnl⟩ := List.mem_filter.mp hl
        have hnl : l ∉ c.labels := by simpa using hnl
        simp only [Option.isNone_iff_eq_none, decide_eq_true_eq, Bool.not_eq_true]
        rw [← ne_eq, ← Option.isSome_iff_ne_none]
        rcases hO.mentions c (List.mem_of_getElem? hc') l hm with h | h | h
        · exact absurd h hnl
        · obtain ⟨i, c, d, -, -, -, hw⟩ := winner_defined hO hF h
          rw [hw]; rfl
        · obtain ⟨c', hc'', d, hd, rfl⟩ := hF.defines l h
          obtain ⟨j, -, hm'⟩ := mem_defsOf_of (List.mem_append_right ours hc'') hd
          exact winner_isSome hm'
      · exact absurd hf hfor
  case notLabel =>
    apply List.flatMap_eq_nil_iff.mpr
    intro ⟨c, i⟩ hci
    have hc : (ours ++ foreign)[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hci
    apply List.map_eq_nil_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    simp only [decide_eq_true_eq, Classical.not_not]
    rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', -⟩
    · exact hO.defLabel c (List.mem_of_getElem? hc') d hd
    · exact hF.defLabels c (List.mem_of_getElem? hc') d hd
  case noArity =>
    apply List.filterMap_eq_nil_iff.mpr
    intro l hl
    obtain ⟨c, hcf, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hl)
    obtain ⟨hc, hnf⟩ := List.mem_filter.mp hcf
    have hco : c ∈ ours := by
      rcases List.mem_append.mp hc with h | h
      · exact h
      · simp [hF.isForeign c h] at hnf
    split
    · rename_i i d hw
      by_cases hd : l ∈ definedNames units
      · obtain ⟨i', c', d', hc', -, -, hw'⟩ := winner_defined hO hF hd
        rw [hw'] at hw; cases hw
        rw [ours_idx hc']
        simp [hO.notForeign c' (List.mem_of_getElem? hc')]
      · obtain ⟨hle, c', hc', hd', hn⟩ := winner_not_defined hO hF hd hw
        have hc'm := List.mem_of_getElem? hc'
        rcases hO.mentions c hco l hm with h | h | h
        · rcases hO.labelsIn c hco l h with hr | hr
          · exact absurd hr (hF.labelsApart c' hc'm l (hn ▸ hF.defLabels c' hc'm d hd')).1
          · exact absurd hr hd
        · exact absurd h hd
        · cases hfunc : d.func
          · simp [hfunc]
          · have := hF.hasArity c' hc'm d hd' hfunc (hn ▸ h)
            simp [Option.isSome_iff_ne_none.mp this, hfunc]
    · rfl
  case env =>
    obtain ⟨c, hc, ⟨p, hp, hk, hl⟩, hstrong⟩ := hF.envRetLabel
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
    rw [ite_eq_left]
    apply List.any_eq_true.mpr
    refine ⟨Link.erase (ours ++ foreign) (ours.length + j) p c, ?_, ?_⟩
    · rw [mem_sortBy]
      exact List.mem_flatMap.mpr ⟨(c, ours.length + j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using foreign_idx hj),
        List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    · have hnd : envRet ∉ definedNames units := by
        intro hd
        obtain ⟨d, hd', hn, hw⟩ := (hF.labelsApart c hc envRet (List.mem_flatMap.mpr ⟨p, hp, hl⟩)).2 hd
        rw [hstrong d hd' hn] at hw; cases hw
      have hne := not_erased_foreign hO hF hj (List.mem_flatMap.mpr ⟨p, hp, hl⟩) hnd
      simp only [erase_foreign, erase_kind, hk, hF.isForeign c hc, erase_labels, Bool.true_and, beq_self_eq_true,
        decide_eq_true_eq]
      exact List.mem_filter.mpr ⟨hl, by simp [hne]⟩
  case wf => exact wf_of hO hF hhi hap _ rfl (externs_le hO hF _)
  case ro =>
    split
    · rfl
    · apply List.filterMap_eq_nil_iff.mpr
      intro x hx
      obtain ⟨c, hcf, hxc⟩ := List.mem_flatMap.mp hx
      obtain ⟨hc, hnf⟩ := List.mem_filter.mp hcf
      have hco : c ∈ ours := by
        rcases List.mem_append.mp hc with h | h
        · exact h
        · simp [hF.isForeign c h] at hnf
      split
      · rename_i a ha
        rw [ite_eq_left (Or.inr (writable_after hO hF _ rfl (wf_of hO hF hhi hap _ rfl (externs_le hO hF _)) hco hxc ha))]
      · rfl

end VerifiedCC.Main.LinkOk
