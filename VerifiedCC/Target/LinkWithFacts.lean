/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link

/-!
# Facts about the link with commons (docs/design/COMMONS.md, section 4)

Proved facts about the trusted `Link.linkWith` (`Target/X64/Link.lean`);
nothing here is trusted.

* `linkWith_inputs`, `linkWith_resolution`, `linkWith_providerDef`: a
  successful `linkWith` keeps its input definitions, so its resolution is
  `expectedResolution` of the components' contributions and its
  provider's input definition is the winning row (`winningDef`), the row
  that resolution names (`winningDef_resolution`).
* `linkInputs_nodup`: input definitions are distinct
  (`InputDefId`), so the resolver's row is unique.
* `linkWith_nil_of_link` (**the `linkWith []` transfer**): from a
  successful `link`, on inputs with no common-form definition, whose
  foreign components keep each name they define and label more than once
  (`DupLabelsKept`, implied by at most one label of each name per
  foreign component, `dupLabelsKept_of_nodup`), `linkWith []` succeeds
  with the same placed pieces (so the same addresses, layout and
  `wfErrors`' verdict), boundary, symbols and volatile table, no common
  pieces, each piece owned by its component, and the resolution
  `regular` at `link`'s winner (`winner`).
* `linkWith_nil_of_link_relro`: the same `linkWith []` result keeps the
  same RELRO ranges when no range meets another foreign component's
  nonempty piece (`RelroApartFromForeign`, the one overlap on which the
  two first filters disagree, `relroCandidatesWith_nil`); no RELRO range
  in a nonforeign component and at most one foreign component imply it
  (`relroApart_of_one_foreign`,
  `linkWith_nil_of_link_relro_of_one_foreign`). Without a premise the
  ranges differ (`LinkTests.relro_transfer_needs_nonforeign_empty`,
  `LinkTests.relro_transfer_needs_one_foreign`).
-/

namespace VerifiedCC.Target.LinkWithFacts

open VerifiedCC.Target.Link

/-! ## The input definitions -/

theorem inputDefsFrom_snd (i : Nat) : ∀ (seen : List Label) (ds : List SymDef),
    (inputDefsFrom i seen ds).map (·.2) = ds
  | _, [] => rfl
  | seen, d :: ds => by simp [inputDefsFrom, inputDefsFrom_snd i _ ds]

theorem inputDefsFrom_mem (i : Nat) : ∀ (seen : List Label) (ds : List SymDef), ∀ y ∈ inputDefsFrom i seen ds,
    y.1.comp = i ∧ y.1.name = y.2.name ∧ y.2 ∈ ds ∧ seen.count y.1.name ≤ y.1.nth
  | _, [], y, h => by simp [inputDefsFrom] at h
  | seen, d :: ds, y, h => by
    simp only [inputDefsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, rfl, List.mem_cons_self .., Nat.le_refl _⟩
    · obtain ⟨h1, h2, h3, h4⟩ := inputDefsFrom_mem i (d.name :: seen) ds y h
      refine ⟨h1, h2, List.mem_cons_of_mem _ h3, ?_⟩
      rw [List.count_cons] at h4
      omega

theorem inputDefsFrom_nodup (i : Nat) : ∀ (seen : List Label) (ds : List SymDef),
    ((inputDefsFrom i seen ds).map (·.1)).Nodup
  | _, [] => by simp [inputDefsFrom]
  | seen, d :: ds => by
    simp only [inputDefsFrom, List.map_cons, List.nodup_cons]
    refine ⟨?_, inputDefsFrom_nodup i _ ds⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    obtain ⟨-, -, -, hk⟩ := inputDefsFrom_mem i _ ds y hy
    rw [he] at hk
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hk
    omega

theorem inputDefsFrom_filter (i : Nat) (n : Label) : ∀ (seen : List Label) (ds : List SymDef),
    ((inputDefsFrom i seen ds).filter (·.2.name == n)).map (fun y => (y.1.comp, y.2)) =
      (ds.filter (·.name == n)).map (i, ·)
  | _, [] => rfl
  | seen, d :: ds => by
    simp only [inputDefsFrom, List.filter_cons]
    split <;> simp [inputDefsFrom_filter i n _ ds]

theorem zipIdx_flatMap_mem {α β : Type} {G : α × Nat → List β} :
    ∀ (l : List α) (k : Nat) (y : β), y ∈ (l.zipIdx k).flatMap G →
      ∃ i a, l[i]? = some a ∧ y ∈ G (a, k + i)
  | [], _, _, h => by simp at h
  | a :: l, k, y, h => by
    simp only [List.zipIdx_cons, List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, a, rfl, by simpa using h⟩
    · obtain ⟨i, b, hb, hy⟩ := zipIdx_flatMap_mem l (k + 1) y h
      exact ⟨i + 1, b, by simpa using hb, by rw [show k + (i + 1) = k + 1 + i by omega]; exact hy⟩

/-- Every input definition is a row of its component. -/
theorem linkInputs_mem {cs : List Component} {y : InputDefId × SymDef} (h : y ∈ linkInputs cs) :
    ∃ c, cs[y.1.comp]? = some c ∧ y.2 ∈ c.defs ∧ y.1.name = y.2.name := by
  unfold linkInputs at h
  obtain ⟨i, c, hc, hy⟩ := zipIdx_flatMap_mem cs 0 y h
  obtain ⟨h1, h2, h3, -⟩ := inputDefsFrom_mem _ _ _ y hy
  exact ⟨c, by rw [h1]; simpa using hc, h3, h2⟩

theorem linkInputs_nodup_from : ∀ (cs : List Component) (k : Nat),
    (((cs.zipIdx k).flatMap fun (c, i) => c.inputDefs i).map (·.1)).Nodup ∧
      ∀ y ∈ (cs.zipIdx k).flatMap (fun (c, i) => c.inputDefs i), k ≤ y.1.comp
  | [], _ => by simp
  | c :: cs, k => by
    obtain ⟨ih1, ih2⟩ := linkInputs_nodup_from cs (k + 1)
    simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.mem_append]
    refine ⟨List.nodup_append.mpr ⟨inputDefsFrom_nodup _ _ _, ih1, ?_⟩, ?_⟩
    · intro a ha b hb he
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      have h1 := (inputDefsFrom_mem _ _ _ y hy).1
      have h2 := ih2 z hz
      rw [he] at h1
      omega
    · rintro y (hy | hy)
      · exact Nat.le_of_eq (inputDefsFrom_mem _ _ _ y hy).1.symm
      · have := ih2 y hy; omega

/-- **Input definitions are distinct.** -/
theorem linkInputs_nodup (cs : List Component) : ((linkInputs cs).map (·.1)).Nodup :=
  (linkInputs_nodup_from cs 0).1

theorem find_id {P : List (InputDefId × SymDef)} (hn : (P.map (·.1)).Nodup) {y : InputDefId × SymDef}
    (hy : y ∈ P) : P.find? (·.1 == y.1) = some y := by
  induction P with
  | nil => simp at hy
  | cons z P ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp
    · have : (z.1 == y.1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro he; exact hn.1 (he ▸ List.mem_map_of_mem hy')
      rw [this]; exact ih hn.2 hy'

/-- The names the contributions of `linkInputs` carry are the rows'. -/
theorem contribs_filter (cs : List Component) (n : Label) :
    (linkContributions cs).filter (·.2.name == n) =
      ((linkInputs cs).filter (·.2.name == n)).map fun (x, d) => (x, d.contribution) := by
  simp only [linkContributions, List.filter_map]
  rfl

/-- The rows of one name, as `defsOf` lists them. -/
theorem linkInputs_filter (cs : List Component) (n : Label) :
    ((linkInputs cs).filter (·.2.name == n)).map (fun y => (y.1.comp, y.2)) = defsOf cs n := by
  simp only [linkInputs, defsOf, List.filter_flatMap, List.map_flatMap]
  congr 1
  funext ⟨c, i⟩
  exact inputDefsFrom_filter i n [] c.defs

theorem expectedResolution_mem {cs : List (InputDefId × Contribution)} {n : Label} {x : InputDefId}
    (h : expectedResolution cs n = some (.regular x)) : ∃ c, (x, c) ∈ cs := by
  unfold expectedResolution at h
  dsimp only at h
  split at h
  · rename_i d c' hd
    have hx : d = x := by injection h with h; injection h
    subst hx
    have : (d, c') ∈ (cs.filter (·.2.name == n)).filter (·.2.form == .strong) := by rw [hd]; simp
    exact ⟨c', (List.mem_filter.mp (List.mem_filter.mp this).1).1⟩
  · cases h
  · split at h
    · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
      have hx : y.1 = x := by injection he
      refine ⟨y.2, ?_⟩
      rw [← hx]
      exact (List.mem_filter.mp (List.mem_of_mem_head? hy)).1
    · cases h

/-- **The winning row is the row the resolution names.** -/
theorem winningDef_resolution (cs : List Component) (n : Label) {x : InputDefId} :
    expectedResolution (linkContributions cs) n = some (.regular x) →
      ∃ d, winningDef cs n = some (x, d) ∧ (x, d) ∈ linkInputs cs := by
  intro h
  have h' := h
  obtain ⟨c, hc⟩ := expectedResolution_mem h
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hc
  have hx : y.1 = x := congrArg Prod.fst he
  refine ⟨y.2, ?_, by rw [← hx]; exact hy⟩
  unfold winningDef winningRow
  rw [show ((linkInputs cs).map fun (x, d) => (x, d.contribution)) = linkContributions cs from rfl, h']
  dsimp only
  rw [← hx, find_id (linkInputs_nodup cs) hy]

/-- A winning row is regular in the resolution. -/
theorem winningDef_some {cs : List Component} {n : Label} {y : InputDefId × SymDef}
    (h : winningDef cs n = some y) : expectedResolution (linkContributions cs) n = some (.regular y.1) ∧
      y ∈ linkInputs cs := by
  unfold winningDef winningRow at h
  rw [show ((linkInputs cs).map fun (x, d) => (x, d.contribution)) = linkContributions cs from rfl] at h
  split at h
  · rename_i x hx
    have hm := List.mem_of_find?_eq_some h
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    exact ⟨by rw [hx, this], hm⟩
  · cases h

theorem foldl_max_mem {α : Type} (f : α → Nat) : ∀ (rs : List α) (m : Nat),
    rs.foldl (fun acc x => max acc (f x)) m = m ∨ ∃ x ∈ rs, rs.foldl (fun acc x => max acc (f x)) m = f x
  | [], m => .inl rfl
  | x :: rs, m => by
    simp only [List.foldl_cons]
    rcases foldl_max_mem f rs (max m (f x)) with h | ⟨y, hy, h⟩
    · rw [h]
      rcases Nat.le_total m (f x) with hm | hm
      · exact .inr ⟨x, List.mem_cons_self .., Nat.max_eq_right hm⟩
      · exact .inl (Nat.max_eq_left hm)
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem foldl_max_le {α : Type} (f : α → Nat) : ∀ (rs : List α) (m : Nat), ∀ x ∈ rs,
    f x ≤ rs.foldl (fun acc x => max acc (f x)) m
  | [], _, _, h => by simp at h
  | y :: rs, m, x, h => by
    simp only [List.foldl_cons]
    have hge : ∀ k, k ≤ rs.foldl (fun acc x => max acc (f x)) k := by
      intro k
      clear h
      induction rs generalizing k with
      | nil => exact Nat.le_refl _
      | cons z zs ih => simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (hge _)
    · exact foldl_max_le f rs _ x h

/-- **A common allocation's alignment is one of its requests'**: the
largest, which some request of the name asks for. -/
theorem commonStorage_align {cs : List (InputDefId × Contribution)} {n : Label} {s a : Nat}
    (h : expectedResolution cs n = some (.commonStorage s a)) :
    ∃ y ∈ cs, y.2.name = n ∧ ∃ s', y.2.form = .common s' a := by
  unfold expectedResolution at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · generalize hrs : commonRequests (cs.filter (·.2.name == n)) = rs at h
    cases rs with
    | nil =>
      dsimp only at h
      cases hh : (cs.filter (·.2.name == n)).head? <;> simp [hh] at h
    | cons r rs' =>
      dsimp only at h
      simp only [Option.some.injEq, Resolution.commonStorage.injEq] at h
      obtain ⟨-, ha⟩ := h
      subst ha
      obtain ⟨x, hx, he⟩ : ∃ x ∈ r :: rs', (r :: rs').foldl (fun m x => max m x.2) 0 = x.2 := by
        rcases foldl_max_mem (·.2) (r :: rs') 0 with h0 | h1
        · have := foldl_max_le (·.2) (r :: rs') 0 r (List.mem_cons_self ..)
          exact ⟨r, List.mem_cons_self .., by rw [h0] at this ⊢; omega⟩
        · exact h1
      rw [he]
      rw [← hrs] at hx
      unfold commonRequests at hx
      obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.mp hx
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      refine ⟨y, hy1, by simpa using hy2, ?_⟩
      revert hyx
      rcases y with ⟨_, _, f, _⟩
      cases f <;> simp
      intro h; rw [← h]

/-! ## The link's decomposition -/

/-- `linkWith`'s common pieces. -/
def cpsW (commons : List (Label × Nat)) (cs : List Component) : List Piece :=
  (commonAllocs commons cs).flatMap fun (n, s, o, b) => commonPiecesFor n s o b

/-- `linkWith`'s placed pieces, each with its owner. -/
def placedW (commons : List (Label × Nat)) (cs : List Component) : List (Piece × Option Nat) :=
  sortBy (·.1.base)
    ((cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => (eraseWith cs i p c, some i)) ++
      (cpsW commons cs).map (·, none))

/-- The linked program `linkWith` builds before it keeps the RELRO
ranges (its `let`-bound `L`). -/
def linkWithL0 (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) : Linked :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  let allocs := commonAllocs commons cs
  let cps := cpsW commons cs
  let placed := placedW commons cs
  let wins := names.filterMap fun l =>
    (winningDef cs l).map fun (x, d) => ((cs[x.comp]?.map Component.foreign).getD true, d)
  { pieces := placed.map (·.1)
    externs := wins.filterMap fun (f, d) => if f && d.func then d.arity.map (d.name, ·) else none
    exported := wins.filterMap fun (f, d) => if !f && d.func then some d.name else none
    envRet
    symbols := names.filterMap fun l =>
      match winningDef cs l with
      | some (_, d) => some d
      | none =>
        match expectedResolution (linkContributions cs) l with
        | some (.commonStorage s _) => some { name := l, weak := false, func := false, size := s }
        | _ => none
    vols := (cs.filter (!·.foreign)).flatMap Component.ownVols
    relro := []
    profile := prof
    inputs := linkInputs cs
    owners := placed.map (·.2)
    commonPieces := cps
    commonTails := allocs.flatMap fun (_, s, o, b) => commonTailFor s o b
    got := gotKept cs
    fixedLoad := cs.any (·.fixedLoad) }

def multiErrsW (cs : List Component) : List LinkError :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  names.filterMap fun l =>
    if ((defsOf cs l).filter fun d => d.2.form == .regular && !d.2.weak).length ≤ 1 then none
    else some (LinkError.multiplyDefined l)

def undefErrsW (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) =>
    if c.foreign then [] else (c.refs.eraseDups.filter fun l => (defsOf cs l).isEmpty).map (LinkError.undefinedRef i)

def notLabelErrsW (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) =>
    (c.defs.filter fun d => d.form == .regular && d.name ∉ c.labels).map fun d => LinkError.defNotLabel i d.name

def twoLabelErrs (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) => if c.foreign then
    ((dupLabels c.labels).filter fun l => c.defs.any (fun e => e.name == l && e.form == .regular) && !keepsLabel cs i l).map
      LinkError.duplicateLabel
  else []

def noArityErrsW (cs : List Component) : List LinkError :=
  ((cs.filter (!·.foreign)).flatMap Component.mentions).eraseDups.filterMap fun l =>
    match winningDef cs l with
    | some (x, d) =>
      if (cs[x.comp]?.map Component.foreign).getD true && d.func && d.arity.isNone then some (LinkError.noArity l)
      else none
    | none => none

def envErrsL (L : Linked) (prof : Profile) (envRet : Label) : List LinkError :=
  if prof == .lib || L.pieces.any fun p => p.foreign && p.kind == .text && envRet ∈ p.labels then []
  else [LinkError.envRet envRet]

def linkWithErrs (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) :
    List LinkError :=
  let L := linkWithL0 commons cs envRet prof
  multiErrsW cs ++ undefErrsW cs ++ notLabelErrsW cs ++ twoLabelErrs cs ++ commonBaseErrors commons cs ++
    noArityErrsW cs ++ L.wfErrors ++ envErrsL L prof envRet ++ L.readOnlyObjects cs

/-- The linked program a successful `linkWith` returns. -/
def linkWithL (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) : Linked :=
  let L := linkWithL0 commons cs envRet prof
  let relro := Linked.relroKept (Linked.relroCandidatesWith cs L.commonPieces) cs L
  { L with relro, envRet := if prof == .lib then freshLabel L.exe.program else envRet }

theorem linkWith_eq (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) :
    linkWith commons cs envRet prof =
      if !(badCommons cs).isEmpty then .error (badCommons cs)
      else if (linkWithErrs commons cs envRet prof).isEmpty then .ok (linkWithL commons cs envRet prof)
      else .error (linkWithErrs commons cs envRet prof) :=
  rfl

theorem linkWith_ok {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    {L : Linked} (h : linkWith commons cs envRet prof = .ok L) :
    badCommons cs = [] ∧ linkWithErrs commons cs envRet prof = [] ∧ L = linkWithL commons cs envRet prof := by
  rw [linkWith_eq] at h
  by_cases hb : (badCommons cs).isEmpty
  · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases he : (linkWithErrs commons cs envRet prof).isEmpty
    · simp only [he, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨List.isEmpty_iff.mp hb, List.isEmpty_iff.mp he, h.symm⟩
    · simp [he] at h
  · simp [hb] at h

/-- A link of components that carry no GOT slots has no GOT. -/
theorem gotKept_eq_nil {cs : List Component} (h : ∀ c ∈ cs, c.gotSlots = []) : gotKept cs = [] := by
  simp only [gotKept, List.flatMap_eq_nil_iff]
  intro c hc
  rw [h c hc]
  rfl

/-- **A GOT-free `linkWith` has no GOT** (for links with no candidate
GOT slots and no `fixedLoad` component): its `got` is empty and its
`fixedLoad` false. That this leaves the link's behaviour as before the
fields existed is because no check and no model reads them (TRUST.md,
*A foreign component's GOT slots*), not a conclusion of this lemma. -/
theorem linkWith_got_free {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    {L : Linked} (h : linkWith commons cs envRet prof = .ok L) (hg : ∀ c ∈ cs, c.gotSlots = [])
    (hf : ∀ c ∈ cs, c.fixedLoad = false) : L.got = [] ∧ L.fixedLoad = false := by
  rw [(linkWith_ok h).2.2]
  refine ⟨gotKept_eq_nil hg, ?_⟩
  show cs.any (·.fixedLoad) = false
  simpa using hf

/-- Two entries of a sublist `K` of `l` with the reflexive `p` are apart
when every entry `a` of `K` has at most one entry of `l` with `p a`
(itself). -/
theorem pairwise_of_filter_le_one {α : Type} {K l : List α} (p : α → α → Bool) (hrefl : ∀ a, p a a = true)
    (hsub : K.Sublist l) (h : ∀ a ∈ K, (l.filter (p a)).length ≤ 1) : K.Pairwise fun a b => p a b = false := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  cases hp : p a b with
  | false => rfl
  | true =>
    have h2 : ([a, b].filter (p a)).Sublist (l.filter (p a)) := (hab.trans hsub).filter (p a)
    simp only [List.filter_cons, hrefl a, hp, ↓reduceIte, List.filter_nil] at h2
    have := h a (hab.subset (List.mem_cons_self ..))
    have := h2.length_le
    simp at this
    omega

theorem flatMap_filter_sublist {α β : Type} (g : α → List β) (f : α → β → Bool) :
    ∀ l : List α, (l.flatMap fun c => (g c).filter (f c)).Sublist (l.flatMap g)
  | [] => List.Sublist.slnil
  | c :: l => by
    simp only [List.flatMap_cons]
    exact (List.filter_sublist).append (flatMap_filter_sublist g f l)

/-- **The kept GOT slots are for distinct names and pairwise apart**
(`gotKept`): a slot of a clash of two, for one name or meeting, is
dropped with the other, so no two kept slots clash. Proved from the
slot rule (`Component.gotSlotBad`), not assumed. -/
theorem gotKept_pairwise (cs : List Component) :
    (gotKept cs).Pairwise fun s t => s.1 ≠ t.1 ∧ (s.2 + 8 ≤ t.2 ∨ t.2 + 8 ≤ s.2) := by
  let p : Label × Nat → Label × Nat → Bool := fun x y => y.1 == x.1 || (decide (x.2 < y.2 + 8) && decide (y.2 < x.2 + 8))
  have hrefl : ∀ a, p a a = true := by intro a; simp [p]
  have hsub : (gotKept cs).Sublist (gotOf cs) := flatMap_filter_sublist _ _ cs
  have hle : ∀ a ∈ gotKept cs, ((gotOf cs).filter (p a)).length ≤ 1 := by
    intro a ha
    obtain ⟨c, -, hac⟩ := List.mem_flatMap.mp ha
    have hbad := (List.mem_filter.mp hac).2
    simp only [Component.gotSlotBad, Bool.not_or, Bool.and_eq_true, Bool.not_not, decide_eq_false_iff_not,
      Bool.not_eq_true'] at hbad
    have := hbad.1.2
    simp only [decide_eq_false_iff_not, Nat.not_lt] at this
    exact this
  refine (pairwise_of_filter_le_one p hrefl hsub hle).imp ?_
  intro a b hab
  simp only [p, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hab
  exact ⟨fun h => hab.1 h.symm, by omega⟩

/-- **The GOT of a successful `linkWith`** is for distinct names, its
slots pairwise apart (`gotKept_pairwise`). -/
theorem linkWith_got_pairwise {commons : List (Label × Nat)} {cs : List Component} {envRet : Label}
    {prof : Profile} {L : Linked} (h : linkWith commons cs envRet prof = .ok L) :
    L.got.Pairwise fun s t => s.1 ≠ t.1 ∧ (s.2 + 8 ≤ t.2 ∨ t.2 + 8 ≤ s.2) := by
  rw [(linkWith_ok h).2.2]
  exact gotKept_pairwise cs

/-- **A successful `linkWith` keeps its input definitions.** -/
theorem linkWith_inputs {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    {L : Linked} (h : linkWith commons cs envRet prof = .ok L) : L.inputs = linkInputs cs := by
  rw [(linkWith_ok h).2.2]; rfl

/-- **The resolution of a successful `linkWith`** is `expectedResolution`
of the components' contributions. -/
theorem linkWith_resolution {commons : List (Label × Nat)} {cs : List Component} {envRet : Label}
    {prof : Profile} {L : Linked} (h : linkWith commons cs envRet prof = .ok L) (n : Label) :
    L.resolution n = expectedResolution (linkContributions cs) n := by
  rw [Linked.resolution, linkWith_inputs h]; rfl

/-- **The provider's input definition** of a successful `linkWith` is
the winning row. -/
theorem linkWith_providerDef {commons : List (Label × Nat)} {cs : List Component} {envRet : Label}
    {prof : Profile} {L : Linked} (h : linkWith commons cs envRet prof = .ok L) (n : Label) :
    L.providerDef n = (winningDef cs n).map (·.2) := by
  rw [Linked.providerDef, linkWith_inputs h]; rfl

/-! ## The `linkWith []` transfer -/

section Transfer

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), flatMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem any_congr' {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self ..), any_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons]
    rw [h a (List.mem_cons_self ..), filterMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem insertBy_map_fst {α β : Type} (key : α → Nat) (x : α × β) : ∀ (l : List (α × β)),
    (insertBy (fun y => key y.1) x l).map (·.1) = insertBy key x.1 (l.map (·.1))
  | [] => rfl
  | y :: ys => by
    simp only [insertBy, List.map_cons]
    split <;> simp [insertBy_map_fst key x ys]

theorem sortBy_map_fst {α β : Type} (f : α × β → Nat) (key : α → Nat) (hf : ∀ y, f y = key y.1)
    (l : List (α × β)) : (sortBy f l).map (·.1) = sortBy key (l.map (·.1)) := by
  have : f = fun y => key y.1 := funext hf
  subst this
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sortBy, List.foldr_cons, List.map_cons] at ih ⊢; rw [insertBy_map_fst, ih]

theorem mem_insertBy {α : Type} (key : α → Nat) (x : α) : ∀ (l : List α) (y : α),
    y ∈ insertBy key x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertBy]
  | z :: zs, y => by
    simp only [insertBy]
    split
    · simp
    · simp only [List.mem_cons, mem_insertBy key x zs y]; exact or_left_comm

theorem mem_sortBy {α : Type} (key : α → Nat) (l : List α) (y : α) : y ∈ sortBy key l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sortBy, List.foldr_cons] at ih ⊢; rw [mem_insertBy, ih, List.mem_cons]

theorem length_insertBy {α : Type} (key : α → Nat) (x : α) : ∀ (l : List α),
    (insertBy key x l).length = l.length + 1
  | [] => rfl
  | z :: zs => by simp only [insertBy]; split <;> simp [length_insertBy key x zs]

variable {cs : List Component}

/-- The common-free link of `cs`: every definition is regular. -/
abbrev AllRegular (cs : List Component) : Prop := ∀ c ∈ cs, ∀ d ∈ c.defs, d.form = .regular

theorem badCommons_nil (hreg : AllRegular cs) : badCommons cs = [] := by
  unfold badCommons
  rw [List.flatMap_eq_nil_iff]
  intro c hc
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro d hd
  simp [SymDef.commonValid, hreg c hc d hd]

theorem defsOf_mem {l : Label} {x : Nat × SymDef} (h : x ∈ defsOf cs l) :
    ∃ c, cs[x.1]? = some c ∧ x.2 ∈ c.defs ∧ x.2.name = l := by
  unfold defsOf at h
  obtain ⟨i, c, hc, hx⟩ := zipIdx_flatMap_mem cs 0 x h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hd', he⟩ := List.mem_filter.mp hd
  exact ⟨c, by simpa using hc, hd', by simpa using he⟩

theorem winner_isNone (l : Label) : (winner cs l).isNone = (defsOf cs l).isEmpty := by
  unfold winner
  dsimp only
  cases h : defsOf cs l with
  | nil => rfl
  | cons y ys => simp only [List.find?_cons]; split <;> simp

theorem defsOf_names {l : Label} (h : defsOf cs l ≠ []) :
    l ∈ ((cs.flatMap (·.defs)).map (·.name)).eraseDups := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨c, hc, hd, hn⟩ := defsOf_mem hx
  rw [List.mem_eraseDups, List.mem_map]
  exact ⟨x.2, List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hd⟩, hn⟩

theorem commonRequests_nil {ds : List (InputDefId × Contribution)}
    (h : ∀ y ∈ ds, ∀ s a, y.2.form ≠ .common s a) : commonRequests ds = [] := by
  unfold commonRequests
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨x, ⟨nm, f, fn⟩⟩ hy
  have := h _ hy
  cases f <;> simp_all

theorem expectedResolution_noCommon {ds : List (InputDefId × Contribution)} {n : Label}
    (h : ∀ y ∈ ds, ∀ s a, y.2.form ≠ .common s a) {s a : Nat} :
    expectedResolution ds n ≠ some (.commonStorage s a) := by
  unfold expectedResolution
  dsimp only
  split
  · simp
  · simp
  · rw [commonRequests_nil fun y hy => h y (List.mem_filter.mp hy).1]
    simp

theorem ids_unique {P : List (InputDefId × SymDef)} (hn : (P.map (·.1)).Nodup) {a b : InputDefId × SymDef}
    (ha : a ∈ P) (hb : b ∈ P) (he : a.1 = b.1) : a = b := by
  have h1 := find_id hn ha
  have h2 := find_id hn hb
  rw [he] at h1
  rw [h1] at h2; exact Option.some.inj h2

theorem winningDef_of {n : Label} {y : InputDefId × SymDef}
    (h : expectedResolution (linkContributions cs) n = some (.regular y.1)) (hy : y ∈ linkInputs cs) :
    winningDef cs n = some y := by
  obtain ⟨d, hd, hm⟩ := winningDef_resolution cs n h
  rw [hd]
  exact congrArg some (ids_unique (linkInputs_nodup cs) hm hy rfl)

theorem winningDef_none {n : Label}
    (h : ∀ x, expectedResolution (linkContributions cs) n ≠ some (.regular x)) : winningDef cs n = none := by
  unfold winningDef winningRow
  rw [show ((linkInputs cs).map fun (x, d) => (x, d.contribution)) = linkContributions cs from rfl]
  split
  · rename_i x hx; exact absurd hx (h x)
  · rfl

/-- **The resolution of a common-free link is `link`'s winner**, when
the name has at most one strong definition: `expectedResolution` names
the winning row (`winningDef`), which is `winner`'s. -/
theorem resolution_winner (hreg : AllRegular cs) (n : Label)
    (h1 : ((defsOf cs n).filter (!·.2.weak)).length ≤ 1) :
    (winningDef cs n).map (fun y => (y.1.comp, y.2)) = winner cs n ∧
      expectedResolution (linkContributions cs) n = (winningDef cs n).map (fun y => .regular y.1) := by
  let g : InputDefId × SymDef → Nat × SymDef := fun y => (y.1.comp, y.2)
  let f : InputDefId × SymDef → InputDefId × Contribution := fun y => (y.1, y.2.contribution)
  let Q := (linkInputs cs).filter (·.2.name == n)
  have hQ : Q.map g = defsOf cs n := linkInputs_filter cs n
  have hQin : ∀ y ∈ Q, y ∈ linkInputs cs := fun y hy => (List.mem_filter.mp hy).1
  have hQreg : ∀ y ∈ Q, y.2.form = .regular := by
    intro y hy
    obtain ⟨c, hc, hd, -⟩ := linkInputs_mem (hQin y hy)
    exact hreg c (List.mem_of_getElem? hc) _ hd
  have hds : (linkContributions cs).filter (·.2.name == n) = Q.map f := contribs_filter cs n
  have hstrong : (Q.map f).filter (·.2.form == .strong) = (Q.filter (!·.2.weak)).map f := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro y hy
    simp only [Function.comp_apply, f, SymDef.contribution, hQreg y hy]
    cases y.2.weak <;> rfl
  have hcomm : commonRequests (Q.map f) = [] := by
    apply commonRequests_nil
    intro y hy s a
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    simp only [f, SymDef.contribution, hQreg z hz]
    cases z.2.weak <;> simp
  have hwin : winner cs n = match (Q.filter (!·.2.weak)) with
      | [] => (Q.map g).head?
      | y :: _ => some (g y) := by
    unfold winner
    dsimp only
    rw [← hQ, List.find?_map, ← List.head?_filter]
    cases hS : Q.filter (!·.2.weak) with
    | nil =>
      simp only []
      rw [show (Q.filter ((fun x : Nat × SymDef => !x.2.weak) ∘ g)) = Q.filter (!·.2.weak) from rfl, hS]
      rfl
    | cons y ys =>
      rw [show (Q.filter ((fun x : Nat × SymDef => !x.2.weak) ∘ g)) = Q.filter (!·.2.weak) from rfl, hS]
      rfl
  have hlen : (Q.filter (!·.2.weak)).length ≤ 1 := by
    rw [← hQ, List.filter_map, List.length_map] at h1; exact h1
  have hres : expectedResolution (linkContributions cs) n = match (Q.filter (!·.2.weak)) with
      | [] => Q.head?.map fun y => .regular y.1
      | y :: _ => some (.regular y.1) := by
    unfold expectedResolution
    dsimp only
    rw [hds, hstrong]
    cases hS : Q.filter (!·.2.weak) with
    | nil =>
      simp only [List.map_nil]
      rw [hcomm, List.head?_map, Option.map_map]; rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons _ _ => rw [hS] at hlen; simp at hlen
  cases hS : Q.filter (!·.2.weak) with
  | nil =>
    rw [hS] at hwin hres
    cases hq : Q with
    | nil =>
      rw [hq] at hwin hres
      have hn : winningDef cs n = none := winningDef_none fun x hx => by rw [hres] at hx; cases hx
      rw [hn, hwin, hres]; exact ⟨rfl, rfl⟩
    | cons y ys =>
      rw [hq] at hwin hres
      have hy : y ∈ Q := by rw [hq]; exact List.mem_cons_self ..
      have hw := winningDef_of (y := y) hres (hQin y hy)
      rw [hw, hwin, hres]; exact ⟨rfl, rfl⟩
  | cons y ys =>
    rw [hS] at hwin hres
    have hy : y ∈ Q := (List.mem_filter.mp (hS ▸ List.mem_cons_self .. : y ∈ Q.filter (!·.2.weak))).1
    have hw := winningDef_of (y := y) hres (hQin y hy)
    rw [hw, hwin, hres]; exact ⟨rfl, rfl⟩

theorem dupLabels_nil {ls : List Label} (h : ls.Nodup) : dupLabels ls = [] := by
  unfold dupLabels
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro ⟨l, i⟩ hx
  have hget := List.mem_zipIdx_iff_getElem?.mp hx
  simp only at hget
  have hi : i < ls.length := (List.getElem?_eq_some_iff.mp hget).1
  have hl : ls[i] = l := (List.getElem?_eq_some_iff.mp hget).2
  have hsplit : ls = ls.take i ++ ls[i] :: ls.drop (i + 1) := by simp
  rw [hsplit, List.nodup_append] at h
  simp only [Bool.not_eq_true, List.contains_eq_mem, decide_eq_false_iff_not]
  intro hm
  exact h.2.2 l hm l (by rw [← hl]; exact List.mem_cons_self ..) rfl

/-- The linked program `link` builds before it keeps the RELRO ranges, at
profile `prof` (its `let`-bound `L`). -/
def linkL0P (cs : List Component) (envRet : Label) (prof : Profile) : Linked :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  let pieces := sortBy (·.base) (cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => erase cs i p c)
  let wins := names.filterMap fun l => (winner cs l).map fun (i, d) => ((cs[i]?.map Component.foreign).getD true, d)
  { pieces
    externs := wins.filterMap fun (f, d) => if f && d.func then d.arity.map (d.name, ·) else none
    exported := wins.filterMap fun (f, d) => if !f && d.func then some d.name else none
    envRet
    symbols := wins.map (·.2)
    vols := (cs.filter (!·.foreign)).flatMap Component.ownVols
    relro := []
    profile := prof
    got := gotKept cs
    fixedLoad := cs.any (·.fixedLoad) }

def linkErrsP (cs : List Component) (envRet : Label) (prof : Profile) : List LinkError :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  let multi := names.filterMap fun l =>
    if ((defsOf cs l).filter (!·.2.weak)).length ≤ 1 then none else some (LinkError.multiplyDefined l)
  let undef := cs.zipIdx.flatMap fun (c, i) =>
    if c.foreign then [] else (c.refs.eraseDups.filter fun l => (winner cs l).isNone).map (LinkError.undefinedRef i)
  let notLabel := cs.zipIdx.flatMap fun (c, i) =>
    (c.defs.filter fun d => d.name ∉ c.labels).map fun d => LinkError.defNotLabel i d.name
  let L := linkL0P cs envRet prof
  let noArity := ((cs.filter (!·.foreign)).flatMap Component.mentions).eraseDups.filterMap fun l =>
    match winner cs l with
    | some (i, d) =>
      if (cs[i]?.map Component.foreign).getD true && d.func && d.arity.isNone then some (LinkError.noArity l) else none
    | none => none
  multi ++ undef ++ notLabel ++ noArity ++ L.wfErrors ++ envErrsL L prof envRet ++ L.readOnlyObjects cs

theorem link_eqP (cs : List Component) (envRet : Label) (prof : Profile) :
    link cs envRet prof =
      if (linkErrsP cs envRet prof).isEmpty then
        .ok { linkL0P cs envRet prof with
          relro := Linked.relroKept (Linked.relroCandidates cs) cs (linkL0P cs envRet prof),
          envRet := if prof == .lib then freshLabel (linkL0P cs envRet prof).exe.program else envRet }
      else .error (linkErrsP cs envRet prof) :=
  rfl

theorem wfErrors_congr {L L' : Linked} (hp : L.pieces = L'.pieces) (he : L.externs = L'.externs) :
    L.wfErrors = L'.wfErrors := by
  unfold Linked.wfErrors; rw [hp, he]

theorem exe_congr {L L' : Linked} (hp : L.pieces = L'.pieces) : L.exe = L'.exe := by
  unfold Linked.exe; rw [hp]

theorem addr_congr {L L' : Linked} (hp : L.pieces = L'.pieces) : L.addr = L'.addr := by
  funext l; unfold Linked.addr; rw [exe_congr hp]

theorem readOnlyObjects_congr {L L' : Linked} (hp : L.pieces = L'.pieces) (cs : List Component) :
    L.readOnlyObjects cs = L'.readOnlyObjects cs := by
  cases L; cases L'; cases hp; rfl

theorem envErrsL_congr {L L' : Linked} (hp : L.pieces = L'.pieces) (prof : Profile) (envRet : Label) :
    envErrsL L prof envRet = envErrsL L' prof envRet := by
  unfold envErrsL; rw [hp]

/-- The labels premise of the `linkWith []` transfer: a repeated label
(`dupLabels`) of a foreign component that the component defines by a
regular row is one the component keeps (`keepsLabel`), so `linkWith`'s
`twoLabels` check passes. (When the component keeps the name, `link`'s
success already excludes the repeat through `Linked.wfErrors`'
`duplicateLabel` scan.) -/
abbrev DupLabelsKept (cs : List Component) : Prop :=
  ∀ i c, cs[i]? = some c → c.foreign = true → ∀ l ∈ dupLabels c.labels,
    c.defs.any (fun e => e.name == l && e.form == .regular) = true → keepsLabel cs i l = true

/-- At most one label of each name per foreign component suffices for
`DupLabelsKept`. -/
theorem dupLabelsKept_of_nodup (hlab : ∀ c ∈ cs, c.foreign = true → c.labels.Nodup) : DupLabelsKept cs := by
  intro i c hc hf l hl
  rw [dupLabels_nil (hlab c (List.mem_of_getElem? hc) hf)] at hl
  cases hl

/-- Two elements a filter keeps are at one index when it keeps at most
one. -/
theorem index_eq_of_filter_length {α : Type} {P : α → Bool} : ∀ {l : List α},
    (l.filter P).length ≤ 1 → ∀ {i j : Nat} {a b : α}, l[i]? = some a → l[j]? = some b → P a = true → P b = true → i = j
  | [], _, _, _, _, _, ha, _, _, _ => by simp at ha
  | x :: l, hl, i, j, a, b, ha, hb, hPa, hPb => by
    have hrest : ∀ {k : Nat} {c : α}, l[k]? = some c → P c = true → P x = true → False := by
      intro k c hk hPc hPx
      have hm : c ∈ l.filter P := List.mem_filter.mpr ⟨List.mem_of_getElem? hk, hPc⟩
      simp only [List.filter_cons, hPx, ↓reduceIte, List.length_cons] at hl
      have : l.filter P = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this] at hm; cases hm
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
        exact (hrest (by simpa using hb) hPb hPa).elim
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
        exact (hrest (by simpa using ha) hPa hPb).elim
      | succ j =>
        have hl' : (l.filter P).length ≤ 1 := by
          have : (l.filter P).length ≤ ((x :: l).filter P).length := by
            rw [List.filter_cons]; split <;> simp
          omega
        exact congrArg (· + 1) (index_eq_of_filter_length hl' (by simpa using ha) (by simpa using hb) hPa hPb)

/-- The RELRO premise of the `linkWith []` transfer: no nonempty range of
a component meets a nonempty piece of another foreign component. That is
the one overlap on which `link`'s first RELRO filter
(`Linked.relroCandidates`, any other component's piece drops a range)
and `linkWith []`'s (`Linked.relroCandidatesWith`, only another
nonforeign component's piece does, and there are no common pieces)
disagree. -/
abbrev RelroApartFromForeign (cs : List Component) : Prop :=
  ∀ (i j : Nat) (c c' : Component), i ≠ j → cs[i]? = some c → cs[j]? = some c' → c'.foreign = true →
    ∀ r ∈ c.relro, r.1 < r.2 → ∀ p ∈ c'.pieces, ¬ (p.base < p.hi ∧ r.1 < p.hi ∧ p.base < r.2)

/-- **The RELRO candidates agree** when no common piece is placed and no
range meets another foreign component's piece (`RelroApartFromForeign`):
for every other component the two "meets another component's piece"
tests agree. -/
theorem relroCandidatesWith_nil (hdis : RelroApartFromForeign cs) :
    Linked.relroCandidatesWith cs [] = Linked.relroCandidates cs := by
  unfold Linked.relroCandidatesWith Linked.relroCandidates
  apply flatMap_congr'
  rintro ⟨c, i⟩ hx
  have hci : cs[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hx
  apply List.filter_congr
  rintro ⟨lo, hi⟩ hr
  simp only [List.any_nil, Bool.not_false, Bool.and_true]
  by_cases hlt : lo < hi
  · congr 2
    apply any_congr'
    rintro ⟨c', j⟩ hy
    have hcj : cs[j]? = some c' := List.mem_zipIdx_iff_getElem?.mp hy
    by_cases hj : j = i
    · subst hj; simp
    · cases hf' : c'.foreign
      · simp
      · have hno : (c'.pieces.any fun p => p.base < p.hi && lo < p.hi && p.base < hi) = false := by
          rw [List.any_eq_false]
          intro p hp hp'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
          exact hdis i j c c' (Ne.symm hj) hci hcj hf' (lo, hi) hr hlt p hp ⟨hp'.1.1, hp'.1.2, hp'.2⟩
        simp [hno]
  · simp [hlt]

/-- No RELRO range in a nonforeign component and at most one foreign
component give `RelroApartFromForeign`: a range is the foreign
component's, and every other component is nonforeign. -/
theorem relroApart_of_one_foreign (hro : ∀ c ∈ cs, c.foreign = false → c.relro = [])
    (hone : (cs.filter (·.foreign)).length ≤ 1) : RelroApartFromForeign cs := by
  intro i j c c' hij hci hcj hf' r hr
  have hf : c.foreign = true := by
    cases hc : c.foreign
    · rw [hro c (List.mem_of_getElem? hci) hc] at hr; cases hr
    · rfl
  exact absurd (index_eq_of_filter_length hone hci hcj hf hf') hij

theorem relroKept_congr {L L' : Linked} (hp : L.pieces = L'.pieces) (rs : List (Nat × Nat))
    (cs : List Component) : Linked.relroKept rs cs L = Linked.relroKept rs cs L' := by
  rw [Linked.relroKept_eq, Linked.relroKept_eq, Linked.writableExtents_eq, Linked.writableExtents_eq,
    addr_congr hp]

/-- **The `linkWith []` transfer** (docs/design/COMMONS.md, section 4,
*Compatibility*). From a successful `link`, on inputs with no
common-form definition (`AllRegular`) and whose foreign components keep
each name they define by a regular row and label more than once
(`DupLabelsKept`; at most one label of each name per foreign component
suffices, `dupLabelsKept_of_nodup`), `linkWith []` succeeds and
preserves what the statements read: the placed pieces (so the
addresses, the layout and `wfErrors`' verdict), each with its component
(`Linked.owners`), the boundary, the symbols, the volatile table, the
profile and the environment's return label; there are no common pieces
or tails; and each defined name resolves `regular` to the winning row,
whose component and definition are `link`'s winner's, and a name no
input defines has no resolution. The kept RELRO ranges are equal under
a further premise (`linkWith_nil_of_link_relro`). -/
theorem linkWith_nil_of_link {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) (hreg : AllRegular cs)
    (hlab : DupLabelsKept cs) :
    ∃ L', linkWith [] cs envRet prof = .ok L' ∧
      L'.pieces = L.pieces ∧ L'.externs = L.externs ∧ L'.exported = L.exported ∧
      L'.symbols = L.symbols ∧ L'.vols = L.vols ∧ L'.profile = L.profile ∧ L'.envRet = L.envRet ∧
      L'.got = L.got ∧ L'.fixedLoad = L.fixedLoad ∧
      L'.wfErrors = L.wfErrors ∧ L'.addr = L.addr ∧
      L'.commonPieces = [] ∧ L'.commonTails = [] ∧ L'.inputs = linkInputs cs ∧
      L'.owners.length = L'.pieces.length ∧
      (∀ (k : Nat) p, L'.pieces[k]? = some p → ∃ i c q, L'.owners[k]? = some (some i) ∧ cs[i]? = some c ∧
        q ∈ c.pieces ∧ p = erase cs i q c) ∧
      ∀ n, (winningDef cs n).map (fun y => (y.1.comp, y.2)) = winner cs n ∧
        L'.resolution n = (winningDef cs n).map (fun y => .regular y.1) ∧
        L'.providerDef n = (winner cs n).map (·.2) := by
  rw [link_eqP] at h
  split at h
  case isFalse => cases h
  rename_i hE
  have hL := (Except.ok.inj h).symm
  subst hL
  have hE' : linkErrsP cs envRet prof = [] := List.isEmpty_iff.mp hE
  simp only [linkErrsP, List.append_eq_nil_iff] at hE'
  obtain ⟨⟨⟨⟨⟨⟨hmulti, hundef⟩, hnotLabel⟩, hnoArity⟩, hwf⟩, henv⟩, hroE⟩ := hE'
  -- Every name has at most one strong definition.
  have h1 : ∀ n, ((defsOf cs n).filter (!·.2.weak)).length ≤ 1 := by
    intro n
    by_cases hd : defsOf cs n = []
    · rw [hd]; simp
    · have hn := defsOf_names hd
      have := (List.filterMap_eq_nil_iff.mp hmulti) n hn
      revert this; split <;> simp_all
  have hR := fun n => resolution_winner hreg n (h1 n)
  have hdefreg : ∀ n, ∀ x ∈ defsOf cs n, x.2.form = .regular := by
    intro n x hx
    obtain ⟨c, hc, hd, -⟩ := defsOf_mem hx
    exact hreg c (List.mem_of_getElem? hc) _ hd
  -- The common parts are empty.
  have hnoc : ∀ y ∈ linkContributions cs, ∀ s a, y.2.form ≠ .common s a := by
    intro y hy s a
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨c, hc, hd, -⟩ := linkInputs_mem hz
    simp only [SymDef.contribution, hreg c (List.mem_of_getElem? hc) _ hd]
    cases z.2.weak <;> simp
  have hcr : commonResolved cs = [] := by
    unfold commonResolved
    rw [List.filterMap_eq_nil_iff]
    intro n _
    split
    · rename_i s a hsa; exact absurd hsa (expectedResolution_noCommon hnoc)
    · rfl
  have hallocs : commonAllocs [] cs = [] := by unfold commonAllocs; rw [hcr]; rfl
  have hbase : commonBaseErrors [] cs = [] := by unfold commonBaseErrors; rw [hcr]; rfl
  -- Erasure agrees.
  have herase : ∀ x ∈ cs.zipIdx, x.1.pieces.map (fun p => eraseWith cs x.2 p x.1) =
      x.1.pieces.map (fun p => erase cs x.2 p x.1) := by
    rintro ⟨c, i⟩ hx
    have hci : cs[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hx
    apply List.map_congr_left
    intro p _
    simp only [eraseWith, erase]
    congr 1
    apply List.map_congr_left
    intro d _
    split
    · rename_i l _
      have hany : (c.defs.any fun e => e.name == l && e.form == .regular) = c.defs.any (·.name == l) :=
        any_congr' fun e he => by simp [hreg c (List.mem_of_getElem? hci) e he]
      rw [hany]
      by_cases ha : c.defs.any (·.name == l) = true
      · have hne : defsOf cs l ≠ [] := by
          obtain ⟨e, he, hel⟩ := List.any_eq_true.mp ha
          intro hd
          have : (i, e) ∈ defsOf cs l := by
            unfold defsOf
            exact List.mem_flatMap.mpr ⟨(c, i), hx, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hel⟩, rfl⟩⟩
          rw [hd] at this; cases this
        obtain ⟨hw, hres⟩ := hR l
        cases hwd : winningDef cs l with
        | none =>
          rw [hwd] at hw
          have := winner_isNone (cs := cs) l
          rw [← hw] at this
          simp only [Option.map_none, Option.isNone_none] at this
          exact absurd (List.isEmpty_iff.mp this.symm) hne
        | some y =>
          rw [hwd] at hw hres
          have hk : keepsLabel cs i l = (y.1.comp == i) := by unfold keepsLabel; rw [hres]; rfl
          have hp : preempted cs i l = (y.1.comp != i) := by unfold preempted; rw [← hw]; rfl
          rw [hk, hp, ha]
          rfl
      · rw [Bool.not_eq_true] at ha; rw [ha]; rfl
    · rfl
  -- The pieces.
  have hpieces : (linkWithL0 [] cs envRet prof).pieces = (linkL0P cs envRet prof).pieces := by
    simp only [linkWithL0, linkL0P, placedW, cpsW, hallocs, List.flatMap_nil, List.map_nil, List.append_nil]
    rw [sortBy_map_fst _ (fun p : Piece => p.base) (fun _ => rfl), List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [flatMap_congr' herase]
  -- The winners.
  have hwins : ∀ (F : Nat → Bool), (((cs.flatMap (·.defs)).map (·.name)).eraseDups.filterMap fun l =>
      (winningDef cs l).map fun y => (F y.1.comp, y.2)) =
      (((cs.flatMap (·.defs)).map (·.name)).eraseDups.filterMap fun l =>
      (winner cs l).map fun x => (F x.1, x.2)) := by
    intro F
    apply filterMap_congr'
    intro l _
    rw [← (hR l).1, Option.map_map]; rfl
  have hext : (linkWithL0 [] cs envRet prof).externs = (linkL0P cs envRet prof).externs := by
    simp only [linkWithL0, linkL0P]; rw [hwins (fun j => (cs[j]?.map Component.foreign).getD true)]
  have hexp : (linkWithL0 [] cs envRet prof).exported = (linkL0P cs envRet prof).exported := by
    simp only [linkWithL0, linkL0P]; rw [hwins (fun j => (cs[j]?.map Component.foreign).getD true)]
  have hsym : (linkWithL0 [] cs envRet prof).symbols = (linkL0P cs envRet prof).symbols := by
    simp only [linkWithL0, linkL0P]
    rw [List.map_filterMap]
    apply filterMap_congr'
    intro l _
    obtain ⟨hw, hres⟩ := hR l
    cases hwd : winningDef cs l with
    | none =>
      rw [hwd] at hw hres
      rw [← hw, hres]; rfl
    | some y => rw [hwd] at hw; rw [← hw]; rfl
  -- The errors.
  have hmultiW : multiErrsW cs = [] := by
    rw [← hmulti]
    unfold multiErrsW
    apply filterMap_congr'
    intro l _
    rw [List.filter_congr (fun x hx => by simp [hdefreg l x hx] : ∀ x ∈ defsOf cs l,
      (x.2.form == .regular && !x.2.weak) = !x.2.weak)]
  have hundefW : undefErrsW cs = [] := by
    rw [← hundef]
    unfold undefErrsW
    apply flatMap_congr'
    intro x _
    simp only [winner_isNone]
  have hnotW : notLabelErrsW cs = [] := by
    rw [← hnotLabel]
    unfold notLabelErrsW
    apply flatMap_congr'
    rintro ⟨c, i⟩ hx
    have hc : c ∈ cs := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)
    simp only
    rw [List.filter_congr (fun d hd => by simp [hreg c hc d hd] : ∀ d ∈ c.defs,
      (d.form == .regular && decide (d.name ∉ c.labels)) = decide (d.name ∉ c.labels))]
  have htwo : twoLabelErrs cs = [] := by
    unfold twoLabelErrs
    rw [List.flatMap_eq_nil_iff]
    rintro ⟨c, i⟩ hx
    have hci : cs[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hx
    show (if c.foreign then _ else []) = []
    by_cases hf : c.foreign = true
    · simp only [hf, ↓reduceIte, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
      exact hlab i c hci hf l hl
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hnoArityW : noArityErrsW cs = [] := by
    rw [← hnoArity]
    unfold noArityErrsW
    apply filterMap_congr'
    intro l _
    have hw := (hR l).1
    cases hwd : winningDef cs l with
    | none => rw [hwd] at hw; rw [← hw]; rfl
    | some y => rw [hwd] at hw; rw [← hw]; rfl
  have hErrs : linkWithErrs [] cs envRet prof = [] := by
    simp only [linkWithErrs, List.append_eq_nil_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hmultiW, hundefW⟩, hnotW⟩, htwo⟩, hbase⟩, hnoArityW⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [wfErrors_congr hpieces hext]; exact hwf
    · rw [envErrsL_congr hpieces]; exact henv
    · rw [readOnlyObjects_congr hpieces]; exact hroE
  have hok : linkWith [] cs envRet prof = .ok (linkWithL [] cs envRet prof) := by
    rw [linkWith_eq, badCommons_nil hreg, hErrs]; rfl
  refine ⟨_, hok, hpieces, hext, hexp, hsym, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · show (if prof == .lib then freshLabel (linkWithL0 [] cs envRet prof).exe.program else envRet) =
      (if prof == .lib then freshLabel (linkL0P cs envRet prof).exe.program else envRet)
    rw [exe_congr hpieces]
  · exact wfErrors_congr hpieces hext
  · exact addr_congr hpieces
  · show cpsW [] cs = []; unfold cpsW; rw [hallocs]; rfl
  · show (commonAllocs [] cs).flatMap _ = []; rw [hallocs]; rfl
  · show (List.map _ _).length = (List.map _ _).length; simp
  · intro k p hp
    simp only [linkWithL, linkWithL0, placedW, cpsW, hallocs, List.flatMap_nil, List.map_nil, List.append_nil,
      List.getElem?_map] at hp ⊢
    obtain ⟨⟨p', o⟩, hk, he⟩ := Option.map_eq_some_iff.mp hp
    simp only at he; subst he
    have hmem := (mem_sortBy _ _ _).mp (List.mem_of_getElem? hk)
    obtain ⟨⟨c, i⟩, hx, hq⟩ := List.mem_flatMap.mp hmem
    obtain ⟨q, hq', hqe⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl⟩ := hqe
    have hci : cs[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hx
    refine ⟨i, c, q, by rw [hk]; rfl, hci, hq', ?_⟩
    exact List.map_inj_left.mp (herase (c, i) hx) q hq'
  · intro n
    refine ⟨(hR n).1, ?_, ?_⟩
    · show expectedResolution ((linkInputs cs).map fun (x, d) => (x, d.contribution)) n = _
      exact (hR n).2
    · show (winningRow (linkInputs cs) n).map (·.2) = _
      rw [← (hR n).1, Option.map_map]; rfl

/-- **The `linkWith []` transfer keeps the RELRO ranges** when no range
meets another foreign component's piece (`RelroApartFromForeign`), at
the witness of `linkWith_nil_of_link` (`linkWith` is a function). Not
without a premise: `LinkTests.relro_transfer_needs_nonforeign_empty`
and `LinkTests.relro_transfer_needs_one_foreign`. -/
theorem linkWith_nil_of_link_relro {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) (hreg : AllRegular cs) (hlab : DupLabelsKept cs)
    (hdis : RelroApartFromForeign cs) :
    ∃ L', linkWith [] cs envRet prof = .ok L' ∧ L'.relro = L.relro := by
  obtain ⟨L', hok, hp, -, -, -, -, -, -, -, -, -, -, hcp, -⟩ := linkWith_nil_of_link h hreg hlab
  refine ⟨L', hok, ?_⟩
  have hL' := (linkWith_ok hok).2.2
  subst hL'
  rw [link_eqP] at h
  split at h
  case isFalse => cases h
  have hL := (Except.ok.inj h).symm
  subst hL
  have hcps : cpsW [] cs = [] := hcp
  show Linked.relroKept (Linked.relroCandidatesWith cs (cpsW [] cs)) cs (linkWithL0 [] cs envRet prof) =
    Linked.relroKept (Linked.relroCandidates cs) cs (linkL0P cs envRet prof)
  rw [hcps, relroCandidatesWith_nil hdis]
  exact relroKept_congr hp _ _

/-- `linkWith_nil_of_link_relro` when no nonforeign component has a RELRO
range and at most one component is foreign (`relroApart_of_one_foreign`),
the image checker's inputs. -/
theorem linkWith_nil_of_link_relro_of_one_foreign {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) (hreg : AllRegular cs) (hlab : DupLabelsKept cs)
    (hro : ∀ c ∈ cs, c.foreign = false → c.relro = []) (hone : (cs.filter (·.foreign)).length ≤ 1) :
    ∃ L', linkWith [] cs envRet prof = .ok L' ∧ L'.relro = L.relro :=
  linkWith_nil_of_link_relro h hreg hlab (relroApart_of_one_foreign hro hone)

end Transfer

end VerifiedCC.Target.LinkWithFacts
