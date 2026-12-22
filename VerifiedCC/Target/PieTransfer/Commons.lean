/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Link
import VerifiedCC.Target.LinkWithFacts

/-!
# The link with commons at a bias (docs/design/COMMONS.md, section 5)

Moving every component's pieces by `β`, and every common base with them,
moves the linked program of `Link.linkWith` by `β` (`linkWith_rebase`):
its pieces, the generated common pieces and split tails
(`Linked.commonPieces`, `Linked.commonTails`) and the kept RELRO ranges,
when every winning common alignment divides `β` (else a moved base is
misaligned, `LinkError.commonBase`) and the moved pieces still end by
`2 ^ 47`. The resolution, the owners and the input definitions do not
move. At the bias the moved program is well formed (`Linked.wfErrors`,
`linkWith_rebase_wf`); each split tail is a placed foreign piece
(`linkWith_tail_piece`), so the pieces' disjointness facts hold of it;
and an extent disjoint from the tails stays disjoint from the rebased
tails (`tails_disjoint_rebase`). The strengthened `declsFit` at the bias
is PR 3's (#1076). Nothing here is trusted.
-/

namespace VerifiedCC.Target.PieTransfer

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkWithFacts

namespace Rebase

variable (β : Nat)

/-- The common bases moved by `β`. -/
def shiftCommons (commons : List (Label × Nat)) : List (Label × Nat) := commons.map fun x => (x.1, x.2 + β)

theorem linkInputs_rebase (cs : List Component) : linkInputs (cs.map (·.rebase β)) = linkInputs cs := by
  simp only [linkInputs, zipIdx_map, List.flatMap_map, Component.inputDefs, comp_defs]

theorem linkContributions_rebase (cs : List Component) :
    linkContributions (cs.map (·.rebase β)) = linkContributions cs := by
  simp only [linkContributions, linkInputs_rebase]

theorem winningDef_rebase (cs : List Component) (n : Label) :
    winningDef (cs.map (·.rebase β)) n = winningDef cs n := by
  simp only [winningDef, linkInputs_rebase]

theorem keepsLabel_rebase (cs : List Component) (i : Nat) (l : Label) :
    keepsLabel (cs.map (·.rebase β)) i l = keepsLabel cs i l := by
  simp only [keepsLabel, linkContributions_rebase, defsOf_rebase]

theorem eraseWith_rebase (cs : List Component) (i : Nat) (p : Piece) (c : Component) :
    eraseWith (cs.map (·.rebase β)) i (p.rebase β) (c.rebase β) = (eraseWith cs i p c).rebase β := by
  simp only [eraseWith, keepsLabel_rebase, comp_defs, comp_foreign, piece_dirs]; rfl

theorem badCommons_rebase (cs : List Component) : badCommons (cs.map (·.rebase β)) = badCommons cs := by
  simp only [badCommons, List.flatMap_map, SymDef.commonValid, comp_defs, comp_labels]

theorem names_rebase (cs : List Component) :
    ((cs.map (·.rebase β)).flatMap (·.defs)).map (·.name) = (cs.flatMap (·.defs)).map (·.name) := by
  simp [List.flatMap_map]

theorem commonResolved_rebase (cs : List Component) :
    commonResolved (cs.map (·.rebase β)) = commonResolved cs := by
  simp only [commonResolved, names_rebase, linkContributions_rebase]

theorem ourCommonSize_rebase (cs : List Component) (n : Label) :
    ourCommonSize (cs.map (·.rebase β)) n = ourCommonSize cs n := by
  simp [ourCommonSize, List.filter_map, List.flatMap_map, Function.comp_def]

theorem filter_shift (commons : List (Label × Nat)) (n : Label) :
    (shiftCommons β commons).filter (·.1 == n) = shiftCommons β (commons.filter (·.1 == n)) := by
  simp only [shiftCommons, List.filter_map]; rfl

theorem commonAllocs_rebase (commons : List (Label × Nat)) (cs : List Component) :
    commonAllocs (shiftCommons β commons) (cs.map (·.rebase β)) =
      (commonAllocs commons cs).map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 + β) := by
  unfold commonAllocs
  rw [commonResolved_rebase, List.map_filterMap]
  apply filterMap_congr'
  rintro ⟨n, s, a⟩ _
  simp only [filter_shift, ourCommonSize_rebase]
  generalize commons.filter (·.1 == n) = l
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem commonBaseErrors_rebase {commons : List (Label × Nat)} {cs : List Component}
    (hal : ∀ x ∈ commonResolved cs, x.2.2 ∣ β) :
    commonBaseErrors (shiftCommons β commons) (cs.map (·.rebase β)) = commonBaseErrors commons cs := by
  unfold commonBaseErrors
  rw [commonResolved_rebase]
  congr 1
  · apply filterMap_congr'
    rintro ⟨n, s, a⟩ hx
    have ha := hal _ hx
    simp only at ha
    simp only [filter_shift]
    generalize commons.filter (·.1 == n) = l
    match l with
    | [] => rfl
    | [(_, b)] =>
      simp only [shiftCommons, List.map_cons, List.map_nil]
      rw [show (b + β) % a = b % a by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ha]; simp]
    | _ :: _ :: _ => rfl
  · simp only [shiftCommons, List.map_map]; rfl

theorem commonPiecesFor_rebase (n : Label) (s o b : Nat) :
    commonPiecesFor n s o (b + β) = (commonPiecesFor n s o b).map (·.rebase β) := by
  unfold commonPiecesFor
  simp only [List.map_append]
  congr 1
  · split <;> rfl
  · split
    · simp only [List.map_cons, List.map_nil]
      split
      · rfl
      · simp only [Piece.rebase, List.cons.injEq, and_true]
        rw [Nat.add_right_comm]
    · rfl

theorem commonTailFor_rebase (s o b : Nat) :
    commonTailFor s o (b + β) = (commonTailFor s o b).map (rebaseRange β) := by
  unfold commonTailFor
  split
  · simp only [List.map_cons, List.map_nil, rebaseRange, List.cons.injEq, and_true, Prod.mk.injEq]
    omega
  · rfl

theorem insertBy_rebase_pair (x : Piece × Option Nat) : ∀ (l : List (Piece × Option Nat)),
    insertBy (·.1.base) (x.1.rebase β, x.2) (l.map fun y => (y.1.rebase β, y.2)) =
      (insertBy (·.1.base) x l).map fun y => (y.1.rebase β, y.2)
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, insertBy, piece_base]
    by_cases h : x.1.base ≤ y.1.base
    · simp [h]
    · simp [h, insertBy_rebase_pair x ys]

theorem sortBy_rebase_pair (l : List (Piece × Option Nat)) :
    sortBy (·.1.base) (l.map fun y => (y.1.rebase β, y.2)) = (sortBy (·.1.base) l).map fun y => (y.1.rebase β, y.2) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sortBy, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, insertBy_rebase_pair]

theorem relroCandidatesWith_rebase (cs : List Component) (cps : List Piece) :
    Linked.relroCandidatesWith (cs.map (·.rebase β)) (cps.map (·.rebase β)) =
      (Linked.relroCandidatesWith cs cps).map (rebaseRange β) := by
  unfold Linked.relroCandidatesWith
  rw [zipIdx_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext ⟨c, i⟩
  simp only [comp_relro, List.filter_map]
  congr 1
  apply List.filter_congr
  intro ⟨lo, hi⟩ _
  simp only [Function.comp_def, rebaseRange, List.any_map, comp_pieces, comp_foreign, piece_hi, piece_base,
    piece_foreign, Nat.add_lt_add_iff_right]

theorem multiErrsW_rebase (cs : List Component) : multiErrsW (cs.map (·.rebase β)) = multiErrsW cs := by
  simp only [multiErrsW, names_rebase, defsOf_rebase]

theorem undefErrsW_rebase (cs : List Component) : undefErrsW (cs.map (·.rebase β)) = undefErrsW cs := by
  simp [undefErrsW, zipIdx_map, List.flatMap_map, comp_refs, defsOf_rebase]

theorem notLabelErrsW_rebase (cs : List Component) : notLabelErrsW (cs.map (·.rebase β)) = notLabelErrsW cs := by
  simp [notLabelErrsW, zipIdx_map, List.flatMap_map, comp_labels]

theorem twoLabelErrs_rebase (cs : List Component) : twoLabelErrs (cs.map (·.rebase β)) = twoLabelErrs cs := by
  simp [twoLabelErrs, zipIdx_map, List.flatMap_map, comp_labels, keepsLabel_rebase]

theorem noArityErrsW_rebase (cs : List Component) : noArityErrsW (cs.map (·.rebase β)) = noArityErrsW cs := by
  simp [noArityErrsW, List.filter_map, List.flatMap_map, comp_mentions, winningDef_rebase, List.getElem?_map,
    Option.map_map, Function.comp_def]

theorem envErrsL_rebase (L : Linked) (prof : Profile) (envRet : Label) :
    envErrsL (L.rebase β) prof envRet = envErrsL L prof envRet := by
  simp only [envErrsL, linked_pieces, List.any_map, Function.comp_def, piece_foreign, piece_kind, piece_labels]
  rfl

theorem roObjErrsL_rebase {L : Linked} (hwf : L.wfErrors = []) (hβ : Rebase.Fits β L) {cs : List Component}
    (h : roObjErrsL L cs = []) : roObjErrsL (L.rebase β) (cs.map (·.rebase β)) = [] := by
  unfold roObjErrsL at h ⊢
  by_cases hk : L.ofKind .rodata = []
  · rw [ofKind, hk]; rfl
  · have hk' : (L.rebase β).ofKind .rodata ≠ [] := by rw [ofKind]; simpa using hk
    simp only [hk', ↓reduceIte]
    simp only [hk, ↓reduceIte] at h
    rw [hull]; simp only [hk, ↓reduceIte]
    simp only [List.filter_map, List.flatMap_map, Function.comp_def, comp_foreign, comp_writable]
    rw [List.filterMap_eq_nil_iff] at h ⊢
    intro x hx
    have hx' := h x hx
    obtain ⟨l, n⟩ := x
    simp only at hx' ⊢
    rw [addr]
    cases ha : L.addr l with
    | none => rfl
    | some a =>
      rw [ha] at hx'
      dsimp only at hx'
      simp only [Option.map_some, (addr_nat hwf hβ ha).2.1, linked_writableSize]
      generalize L.writableSize l n = n at hx' ⊢
      have hC : a.toBitVec.toNat + n ≤ (L.hull SecKind.rodata).fst ∨
          (L.hull SecKind.rodata).snd ≤ a.toBitVec.toNat := by
        apply Classical.byContradiction; intro hc; simp only [hc, ↓reduceIte] at hx'; cases hx'
      have hC' : a.toBitVec.toNat + β + n ≤ (L.hull SecKind.rodata).fst + β ∨
          (L.hull SecKind.rodata).snd + β ≤ a.toBitVec.toNat + β := by omega
      simp only [hC', ↓reduceIte]

theorem cpsW_rebase (commons : List (Label × Nat)) (cs : List Component) :
    cpsW (shiftCommons β commons) (cs.map (·.rebase β)) = (cpsW commons cs).map (·.rebase β) := by
  unfold cpsW
  rw [commonAllocs_rebase, List.flatMap_map, List.map_flatMap]
  congr 1
  funext ⟨n, s, o, b⟩
  exact commonPiecesFor_rebase β n s o b

theorem tails_rebase (commons : List (Label × Nat)) (cs : List Component) :
    ((commonAllocs (shiftCommons β commons) (cs.map (·.rebase β))).flatMap fun x =>
      commonTailFor x.2.1 x.2.2.1 x.2.2.2) =
    ((commonAllocs commons cs).flatMap fun x => commonTailFor x.2.1 x.2.2.1 x.2.2.2).map (rebaseRange β) := by
  rw [commonAllocs_rebase, List.flatMap_map, List.map_flatMap]
  congr 1
  funext ⟨n, s, o, b⟩
  exact commonTailFor_rebase β s o b

theorem placedW_rebase (commons : List (Label × Nat)) (cs : List Component) :
    placedW (shiftCommons β commons) (cs.map (·.rebase β)) =
      (placedW commons cs).map fun y => (y.1.rebase β, y.2) := by
  unfold placedW
  rw [cpsW_rebase, ← sortBy_rebase_pair, List.map_append]
  congr 2
  · rw [zipIdx_map, List.flatMap_map, List.map_flatMap]
    congr 1
    funext ⟨c, i⟩
    simp only [comp_pieces, List.map_map, Function.comp_def, eraseWith_rebase]
  · simp only [List.map_map, Function.comp_def]

theorem linkWithL0_rebase (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) :
    linkWithL0 (shiftCommons β commons) (cs.map (·.rebase β)) envRet prof =
      (linkWithL0 commons cs envRet prof).rebase β := by
  unfold linkWithL0
  simp only [placedW_rebase, cpsW_rebase, tails_rebase, winningDef_rebase, linkContributions_rebase,
    linkInputs_rebase, List.getElem?_map, Option.map_map, Function.comp_def, comp_foreign, List.filter_map,
    List.flatMap_map, ownVols_rebase]
  simp only [Linked.rebase, List.map_map, Function.comp_def]
  rfl

theorem linkWithErrs_rebase {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    (h : linkWithErrs commons cs envRet prof = []) (hβ : Rebase.Fits β (linkWithL0 commons cs envRet prof))
    (hal : ∀ x ∈ commonResolved cs, x.2.2 ∣ β) :
    linkWithErrs (shiftCommons β commons) (cs.map (·.rebase β)) envRet prof = [] := by
  simp only [linkWithErrs, List.append_eq_nil_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  rw [multiErrsW_rebase, undefErrsW_rebase, notLabelErrsW_rebase, twoLabelErrs_rebase,
    commonBaseErrors_rebase β hal, noArityErrsW_rebase, linkWithL0_rebase, envErrsL_rebase]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, wf_rebase h7 hβ⟩, h8⟩, roObjErrsL_rebase β h7 hβ h9⟩

/-- **The link with commons at a bias** (docs/design/COMMONS.md, section
5): a successful `linkWith` of `cs` with the common bases `commons`,
whose winning common alignments all divide `β` and whose pieces, moved by
`β`, end by `2 ^ 47`, gives at the moved components and bases the moved
program (`Linked.rebase`): every piece, common piece, split tail and
kept RELRO range moved by `β`, the resolution, the owners, the input
definitions, the boundary and the symbols unchanged. -/
theorem linkWith_rebase {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    {L : Linked} (h : linkWith commons cs envRet prof = .ok L) (hβ : Rebase.Fits β L)
    (hal : ∀ n s a, L.resolution n = some (.commonStorage s a) → a ∣ β) :
    linkWith (shiftCommons β commons) (cs.map (·.rebase β)) envRet prof = .ok (L.rebase β) := by
  obtain ⟨hb, he, rfl⟩ := linkWith_ok h
  have hal' : ∀ x ∈ commonResolved cs, x.2.2 ∣ β := by
    rintro ⟨n, s, a⟩ hx
    apply hal n s a
    rw [linkWith_resolution h]
    unfold commonResolved at hx
    obtain ⟨m, -, hm⟩ := List.mem_filterMap.mp hx
    split at hm
    · rename_i s' a' hsa
      injection hm with hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact hsa
    · cases hm
  have hβ0 : Rebase.Fits β (linkWithL0 commons cs envRet prof) := hβ
  have hwf : (linkWithL0 commons cs envRet prof).wfErrors = [] := by
    simp only [linkWithErrs, List.append_eq_nil_iff] at he; exact he.1.1.2
  rw [linkWith_eq, badCommons_rebase, hb, linkWithErrs_rebase β he hβ0 hal']
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  unfold linkWithL
  simp only [linkWithL0_rebase, linked_commonPieces, relroCandidatesWith_rebase, relroKept_rebase_of β hwf hβ0,
    exe_program]
  rfl

/-- `linkWith_rebase`, when the alignment of every common request divides
`β` (the winning one is one of them, `commonStorage_align`). -/
theorem linkWith_rebase_of_requests {commons : List (Label × Nat)} {cs : List Component} {envRet : Label}
    {prof : Profile} {L : Linked} (h : linkWith commons cs envRet prof = .ok L) (hβ : Rebase.Fits β L)
    (hreq : ∀ y ∈ linkContributions cs, ∀ s a, y.2.form = .common s a → a ∣ β) :
    linkWith (shiftCommons β commons) (cs.map (·.rebase β)) envRet prof = .ok (L.rebase β) :=
  linkWith_rebase β h hβ fun n s a hr => by
    rw [linkWith_resolution h] at hr
    obtain ⟨y, hy, -, s', hf⟩ := commonStorage_align hr
    exact hreq y hy s' a hf

/-- At the bias, the moved program is well formed (`Linked.wfErrors`),
and its split tails and common pieces are the moved ones. -/
theorem linkWith_rebase_wf {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    {L : Linked} (h : linkWith commons cs envRet prof = .ok L) (hβ : Rebase.Fits β L) :
    (L.rebase β).wfErrors = [] ∧ (L.rebase β).commonTails = L.commonTails.map (rebaseRange β) ∧
      (L.rebase β).commonPieces = L.commonPieces.map (·.rebase β) := by
  obtain ⟨-, he, rfl⟩ := linkWith_ok h
  simp only [linkWithErrs, List.append_eq_nil_iff] at he
  exact ⟨wf_rebase he.1.1.2 hβ, rfl, rfl⟩

/-- **Each split tail is a placed foreign piece** of a successful
`linkWith`: the foreign common piece `[lo, hi)` (`commonPiecesFor`), one
of `L.pieces`. So the layout facts of `Linked.wfErrors` (disjointness
from every other piece) hold of the tail. -/
theorem linkWith_tail_piece {commons : List (Label × Nat)} {cs : List Component} {envRet : Label}
    {prof : Profile} {L : Linked} (h : linkWith commons cs envRet prof = .ok L) {t : Nat × Nat}
    (ht : t ∈ L.commonTails) :
    ∃ p ∈ L.commonPieces, p ∈ L.pieces ∧ p.foreign = true ∧ p.base = t.1 ∧ p.hi = t.2 := by
  obtain ⟨-, -, rfl⟩ := linkWith_ok h
  change t ∈ (commonAllocs commons cs).flatMap (fun (_, s, o, b) => commonTailFor s o b) at ht
  obtain ⟨⟨n, s, o, b⟩, hal, ht⟩ := List.mem_flatMap.mp ht
  simp only [commonTailFor] at ht
  split at ht
  · rename_i hos
    simp only [List.mem_singleton] at ht; subst ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hos
    let p : Piece := { foreign := true, kind := .bss, base := b + o, dirs := [blank (s - o)] }
    have hp : p ∈ cpsW commons cs := List.mem_flatMap.mpr ⟨(n, s, o, b), hal, by
      simp only [commonPiecesFor, hos.1, hos.2, ↓reduceIte, Nat.pos_iff_ne_zero.mp hos.1, List.mem_append,
        List.mem_cons]
      exact Or.inr (Or.inl rfl)⟩
    refine ⟨p, hp, ?_, rfl, rfl, ?_⟩
    · change p ∈ (placedW commons cs).map (·.1)
      exact List.mem_map.mpr ⟨(p, none), (mem_sortBy _ _ _).mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl⟩
    · simp only [p, Piece.hi, Piece.size, blank, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  · cases ht

/-- **Disjointness from the split tails moves with the bias**: an extent
`[a, e)` disjoint from every split tail of `L` is, moved by `β`, disjoint
from every split tail of `L.rebase β` (the tails' rebased coordinates,
`linkWith_rebase`, not the old ones). -/
theorem tails_disjoint_rebase (L : Linked) {a e : Nat}
    (h : ∀ t ∈ L.commonTails, e ≤ t.1 ∨ t.2 ≤ a) :
    ∀ t ∈ (L.rebase β).commonTails, e + β ≤ t.1 ∨ t.2 ≤ a + β := by
  intro t ht
  simp only [linked_commonTails, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  have := h t' ht'
  simp only [rebaseRange]; omega

end Rebase

end VerifiedCC.Target.PieTransfer
