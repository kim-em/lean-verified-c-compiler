/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkWithFacts

/-!
# What a successful `linkWith` gives our components (issue #1076)

The refinement proofs read a few facts of the link of our components
with foreign ones: where our pieces are, that resolution erases none of
our labels, and that the link is well formed. These are those facts from
`Link.linkWith commons`, for any foreign components (commons included);
the refinement proofs read them here, so they do not go through the
`linkWith []` transfer. The separate derivation of the same facts from
`Link.link` remains available.
-/

namespace VerifiedCC.Target.LinkWithOut

open VerifiedCC.Target.Link VerifiedCC.Target.LinkWithFacts

variable {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}

/-- The pieces of a successful `linkWith`: the components' pieces, each
erased as resolution asks (`eraseWith`), and the common pieces, sorted
by base. -/
theorem linkWith_pieces (h : linkWith commons cs envRet prof = .ok L) :
    L.pieces = (placedW commons cs).map (·.1) := by
  rw [(linkWith_ok h).2.2]; rfl

/-- A successful `linkWith` is well formed. -/
theorem linkWith_wf (h : linkWith commons cs envRet prof = .ok L) : L.wfErrors = [] := by
  have he := (linkWith_ok h).2.1
  have hL := (linkWith_ok h).2.2
  have hw : (linkWithL0 commons cs envRet prof).wfErrors = [] := by
    unfold linkWithErrs at he
    simp only [List.append_eq_nil_iff] at he
    exact he.1.1.2
  rw [hL]
  exact (wfErrors_congr rfl rfl).trans hw

/-- In a successful `linkWith`, each name has at most one strong regular
definition. -/
theorem linkWith_multi (h : linkWith commons cs envRet prof = .ok L) (l : Label)
    (hl : l ∈ (cs.flatMap (·.defs)).map (·.name)) :
    ((defsOf cs l).filter fun d => d.2.form == .regular && !d.2.weak).length ≤ 1 := by
  have he := (linkWith_ok h).2.1
  unfold linkWithErrs at he
  simp only [List.append_eq_nil_iff] at he
  have hm : multiErrsW cs = [] := he.1.1.1.1.1.1.1.1
  unfold multiErrsW at hm
  rw [List.filterMap_eq_nil_iff] at hm
  have := hm l (List.mem_eraseDups.mpr hl)
  split at this
  · assumption
  · cases this

/-- The contribution of a row is strong exactly when it is a strong
regular definition. -/
theorem contribution_strong (d : SymDef) :
    (d.contribution.form == .strong) = (d.form == .regular && !d.weak) := by
  unfold SymDef.contribution
  cases d.form <;> cases d.weak <;> rfl

/-- A single strong contribution is the resolution. -/
theorem expectedResolution_of_strong {ds : List (InputDefId × Contribution)} {n : Label} {x : InputDefId}
    {c : Contribution} (h : (ds.filter (·.2.name == n)).filter (·.2.form == .strong) = [(x, c)]) :
    expectedResolution ds n = some (.regular x) := by
  unfold expectedResolution; dsimp only; rw [h]

/-- **A strong regular row is the resolution**: in a successful
`linkWith`, the `i`-th component's strong regular row `d` is the input
definition `x` (of component `i`) its name resolves to, and the
provider's definition is `d`. -/
theorem strong_resolution (h : linkWith commons cs envRet prof = .ok L) {i : Nat} {c : Component}
    (hc : cs[i]? = some c) {d : SymDef} (hd : d ∈ c.defs) (hw : d.weak = false) (hr : d.form = .regular) :
    ∃ x, x.comp = i ∧ (x, d) ∈ linkInputs cs ∧ L.resolution d.name = some (.regular x) ∧
      L.providerDef d.name = some d := by
  let D := (defsOf cs d.name).filter fun d => d.2.form == .regular && !d.2.weak
  have hmem : (i, d) ∈ D := by
    simp only [D, List.mem_filter, defsOf, List.mem_flatMap, List.mem_map]
    refine ⟨⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, d, ?_, rfl⟩, by simp [hw, hr]⟩
    simp [hd]
  have hlen : D.length ≤ 1 :=
    linkWith_multi h d.name (List.mem_map.mpr ⟨d, List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hd⟩, rfl⟩)
  have hD : D = [(i, d)] := by
    match hF : D, hmem, hlen with
    | [y], hm, _ => simp only [List.mem_singleton] at hm; rw [hm]
    | [], hm, _ => simp at hm
    | _ :: _ :: _, _, hl => simp at hl
  obtain ⟨R, hRdef⟩ : ∃ R, R = ((linkInputs cs).filter (·.2.name == d.name)).filter
      fun y => y.2.form == .regular && !y.2.weak := ⟨_, rfl⟩
  have hRD : R.map (fun y => (y.1.comp, y.2)) = D := by
    simp only [hRdef, D, ← linkInputs_filter, List.filter_map]
    rfl
  have hS : ((linkContributions cs).filter (·.2.name == d.name)).filter (·.2.form == .strong) =
      R.map fun (x, d) => (x, d.contribution) := by
    rw [contribs_filter, List.filter_map, hRdef]
    simp only [Function.comp_def, contribution_strong]
  rw [hD] at hRD
  cases R with
  | nil => simp at hRD
  | cons y t =>
    cases t with
    | cons _ _ => simp at hRD
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hRD
      simp only [List.map_cons, List.map_nil] at hS
      have hy : y ∈ linkInputs cs := by
        have : y ∈ [y] := List.mem_singleton_self _
        rw [hRdef] at this
        exact (List.mem_filter.mp (List.mem_filter.mp this).1).1
      have hres := expectedResolution_of_strong hS
      obtain ⟨y1, y2⟩ := y
      obtain ⟨h1, rfl⟩ := hRD
      refine ⟨y1, h1, hy, by rw [linkWith_resolution h]; exact hres, ?_⟩
      rw [linkWith_providerDef h, winningDef_of (y := (y1, y2)) hres hy]
      rfl

/-- **A strong regular definition of ours keeps its label**: in a
successful `linkWith`, the `i`-th component's strong regular row of `l`
is the one `l` resolves to, so erasure keeps the label (`keepsLabel`). -/
theorem keepsLabel_of_strong (h : linkWith commons cs envRet prof = .ok L) {i : Nat} {c : Component}
    (hc : cs[i]? = some c) {d : SymDef} (hd : d ∈ c.defs) (hw : d.weak = false) (hr : d.form = .regular) :
    keepsLabel cs i d.name = true := by
  obtain ⟨x, hx, -, hres, -⟩ := strong_resolution h hc hd hw hr
  rw [linkWith_resolution h] at hres
  unfold keepsLabel
  rw [hres]
  simp [hx]

/-- **A component whose regular definitions are strong is not erased**
by a successful `linkWith`: each of its regular rows wins, so every label
it defines is kept (`eraseWith` only sets the piece's classification).
Its common rows name no label (`SymDef.commonValid`), and erasure reads
only the regular ones. -/
theorem eraseWith_of_strong (h : linkWith commons cs envRet prof = .ok L) {i : Nat} {c : Component}
    (hc : cs[i]? = some c) (hs : ∀ d ∈ c.defs, d.form = .regular → d.weak = false) (p : Piece) :
    eraseWith cs i p c = { p with foreign := c.foreign } := by
  unfold eraseWith
  congr 1
  conv => rhs; rw [← List.map_id p.dirs]
  apply List.map_congr_left
  intro d _
  split
  · next l _ =>
    have : (c.defs.any (fun e => e.name == l && e.form == .regular) && !keepsLabel cs i l) = false := by
      cases hany : c.defs.any (fun e => e.name == l && e.form == .regular)
      · rfl
      · obtain ⟨e, he, hn⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hn
        obtain ⟨hn', hr⟩ := hn
        have := keepsLabel_of_strong h hc he (hs e he hr) hr
        rw [hn'] at this; simp [this]
    rw [this]; rfl
  · rfl

end VerifiedCC.Target.LinkWithOut
