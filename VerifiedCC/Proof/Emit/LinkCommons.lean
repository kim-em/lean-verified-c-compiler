/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SymPlace

/-!
# The linker's storage for our commons (issue #1077)

A common of our units (`.comm`, `Emit.isComm`) that no strong definition
preempts resolves to common storage: `Link.linkWith` allocates it at its
base in `commons` (`Link.commonAllocs`) as the pieces `commonPiecesFor`
(docs/design/COMMONS.md, section 4). Our units' extent of it
(`Link.ourCommonSize`, the largest size our commons request) is a
nonforeign `.bss` piece labelled with the name at the base. When a
foreign common requests more, the rest is a foreign tail piece, split
off and unlabelled.

`LinkOut.ourCommon_piece` (in LinkOut.lean, which `LinkOut.common` reads)
gives such a piece's shape, from a nonforeign piece of
`Linked.commonPieces`, which `LinkOut.only` admits beside our components'
pieces:
* its name resolves to common storage of size `s` and alignment `a`;
* it has the one base `b` in `commons`, a multiple of `a`;
* it is the `.bss` piece `[b, b + o)`, labelled with the name at `b`,
  for our extent `o > 0`;
* when `o < s`, the foreign tail `[b + o, b + s)` is a common piece too.

Here:
* `ourCommon_resolves`: a common request of ours is preempted by a
  strong regular definition of the name (ours or foreign), or the name
  resolves to common storage whose piece of our extent, at least the
  request's size (`le_ourCommonSize`), is a common piece at its aligned
  base;
* `commonPiece_mem` places a common piece among the link's pieces;
* `ourCommon_run` makes its label start a run of `o` bytes in it
  (`LabelRunIn`), so the emission proofs' run lemmas (`labelRun_addr`)
  give its address, `b`.

Its bytes are blank (`.bss`). The objects our units may modify stay
writable through `LinkOut.writable`: an emitted unit lists each of its
globals that is not read-only, commons included, among its component's
`writable` objects.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target

variable {prof : Link.Profile}

/-- **A common piece is placed** among the link's pieces. -/
theorem commonPiece_mem {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {q : Link.Piece} (hq : q ∈ L.commonPieces) : q ∈ L.pieces := by
  rw [linkWith_commonPieces h] at hq
  rw [LinkWithOut.linkWith_pieces h, LinkWithFacts.placedW, List.mem_map]
  refine ⟨(q, none), ?_, rfl⟩
  rw [(perm_sortBy _ _).mem_iff, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- **The label of our commons' storage starts a run of our extent**
(`LabelRunIn`) in its piece. -/
theorem ourCommon_run {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {n : Kraken.Label} {o b : Nat}
    (hq : ({ foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank o] } : Link.Piece) ∈
      L.commonPieces) :
    LabelRunIn L n o { foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank o] } := by
  refine ⟨commonPiece_mem h hq, [], [Link.blank o], [], rfl, ?_, ?_⟩
  · intro d hd l he
    rw [List.mem_singleton] at hd
    subst hd
    cases he
  · show o ≤ sizeOf [Link.blank o]
    simp [Emit.sizeOf, Link.blank]

/-- A row of a component is an input definition of the link. -/
theorem mem_linkInputs {cs : List Link.Component} {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {d : Link.SymDef} (hd : d ∈ c.defs) : ∃ x, x.comp = i ∧ (x, d) ∈ Link.linkInputs cs := by
  have : d ∈ (c.inputDefs i).map (·.2) := by
    rw [Link.Component.inputDefs, LinkWithFacts.inputDefsFrom_snd]; exact hd
  obtain ⟨y, hy, hyd⟩ := List.mem_map.mp this
  obtain ⟨h1, -, -, -⟩ := LinkWithFacts.inputDefsFrom_mem _ _ _ y hy
  refine ⟨y.1, h1, ?_⟩
  rw [← hyd]
  unfold Link.linkInputs
  exact List.mem_flatMap.mpr ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, hy⟩

/-- `ourCommonSize`'s fold is at least each common request of the name
it reads. -/
theorem ourFold_le (n : Kraken.Label) : ∀ (ds : List Link.SymDef) (m : Nat),
    m ≤ ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m ∧
    ∀ d ∈ ds, d.name = n → d.form ≠ .regular →
      d.size ≤ ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m
  | [], m => ⟨Nat.le_refl _, fun _ h => by simp at h⟩
  | e :: ds, m => by
    simp only [List.foldl_cons]
    have hm : m ≤ (if e.name == n && e.form != .regular then max m e.size else m) := by
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    obtain ⟨ih1, ih2⟩ := ourFold_le n ds (if e.name == n && e.form != .regular then max m e.size else m)
    refine ⟨Nat.le_trans hm ih1, fun d hd hn hr => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · have : (d.name == n && d.form != .regular) = true := by simp [hn, hr]
      simp only [this, ↓reduceIte] at ih1 ⊢
      exact Nat.le_trans (Nat.le_max_right _ _) ih1
    · exact ih2 d hd hn hr

/-- A common request of a nonforeign component is at most our units'
extent of the name (`ourCommonSize`). -/
theorem le_ourCommonSize {cs : List Link.Component} {c : Link.Component} (hc : c ∈ cs) (hf : c.foreign = false)
    {d : Link.SymDef} (hd : d ∈ c.defs) {al : Nat} (hform : d.form = .common al) :
    d.size ≤ Link.ourCommonSize cs d.name := by
  unfold Link.ourCommonSize
  refine (ourFold_le d.name _ 0).2 d (List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hf]⟩, hd⟩) rfl ?_
  rw [hform]; exact fun h => by cases h

/-- **How our common resolves** in a successful `linkWith`: a common
request (`.comm`) of the name `d.name` by a nonforeign component is
preempted by a strong regular definition of the name (some component's
row), or the name resolves to common storage of size `s` and
alignment `a`, at its one base `b` in `commons`, a multiple of `a`, and
the linker's piece of our extent (at least `d.size`) is a common piece,
labelled with the name at `b` (`ourCommon_piece`, `ourCommon_run`). -/
theorem ourCommon_resolves {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {i : Nat} {c : Link.Component} (hc : cs[i]? = some c) (hf : c.foreign = false)
    {d : Link.SymDef} (hd : d ∈ c.defs) {al : Nat} (hform : d.form = .common al) :
    (∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef), cs[j]? = some c' ∧ d' ∈ c'.defs ∧ d'.name = d.name ∧ d'.form = .regular ∧ d'.weak = false) ∨
    (∃ s a b, (d.name, s, a) ∈ Link.commonResolved cs ∧ commons.filter (·.1 == d.name) = [(d.name, b)] ∧
      b % a = 0 ∧ d.size ≤ Link.ourCommonSize cs d.name ∧
      ({ foreign := false, kind := .bss, base := b,
         dirs := [⟨.label d.name, 0⟩, Link.blank (Link.ourCommonSize cs d.name)] } : Link.Piece) ∈ L.commonPieces) := by
  by_cases hstrong : ∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef), cs[j]? = some c' ∧ d' ∈ c'.defs ∧ d'.name = d.name ∧ d'.form = .regular ∧
      d'.weak = false
  · exact .inl hstrong
  right
  have hnone : ((Link.linkContributions cs).filter (·.2.name == d.name)).filter (·.2.form == .strong) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy hs
    obtain ⟨hy, hn⟩ := List.mem_filter.mp hy
    obtain ⟨⟨x, e⟩, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨c', hc', he', -⟩ := LinkWithFacts.linkInputs_mem he
    rw [LinkWithOut.contribution_strong] at hs
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    simp only [Link.SymDef.contribution, beq_iff_eq] at hn
    exact hstrong ⟨x.comp, c', e, hc', he', hn, hs.1, hs.2⟩
  obtain ⟨x, -, hx⟩ := mem_linkInputs hc hd
  have hreq : (d.size, al) ∈ Link.commonRequests ((Link.linkContributions cs).filter (·.2.name == d.name)) := by
    unfold Link.commonRequests
    refine List.mem_filterMap.mpr ⟨(x, d.contribution), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x, d), hx, rfl⟩,
      by simp [Link.SymDef.contribution]⟩, ?_⟩
    simp [Link.SymDef.contribution, hform]
  obtain ⟨S, A, hres⟩ : ∃ S A, Link.expectedResolution (Link.linkContributions cs) d.name =
      some (.commonStorage S A) := by
    unfold Link.expectedResolution
    dsimp only
    rw [hnone]
    dsimp only
    generalize hrs : Link.commonRequests ((Link.linkContributions cs).filter (·.2.name == d.name)) = rs at hreq
    cases rs with
    | nil => cases hreq
    | cons r rs' => exact ⟨_, _, rfl⟩
  have hmemr : (d.name, S, A) ∈ Link.commonResolved cs := by
    unfold Link.commonResolved
    refine List.mem_filterMap.mpr ⟨d.name, List.mem_eraseDups.mpr
      (List.mem_map.mpr ⟨d, List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hd⟩, rfl⟩), ?_⟩
    rw [hres]
  -- the one base, from `commonBaseErrors`
  obtain ⟨-, he', -⟩ := LinkWithFacts.linkWith_ok h
  have hbe : Link.commonBaseErrors commons cs = [] := by
    unfold LinkWithFacts.linkWithErrs at he'
    simp only [List.append_eq_nil_iff] at he'
    exact he'.1.1.1.1.2
  have h1 := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp (by unfold Link.commonBaseErrors at hbe; exact hbe)).1
    (d.name, S, A) hmemr
  dsimp only at h1
  obtain ⟨b, hfl, hmod⟩ : ∃ b, commons.filter (·.1 == d.name) = [(d.name, b)] ∧ b % A = 0 := by
    rcases hfl : List.filter (fun x => x.fst == d.name) commons with _ | ⟨⟨x', b⟩, _ | ⟨_, _⟩⟩ <;>
      rw [hfl] at h1
    · cases h1
    · have hx' : x' = d.name := by
        have : (x', b) ∈ commons.filter (·.1 == d.name) := by rw [hfl]; exact List.mem_singleton_self _
        simpa using (List.mem_filter.mp this).2
      subst hx'
      exact ⟨b, hfl, by simpa using h1⟩
    · cases h1
  have hle := le_ourCommonSize (List.mem_of_getElem? hc) hf hd hform
  refine ⟨S, A, b, hmemr, hfl, hmod, hle, ?_⟩
  -- the piece of our extent
  have hpos : 0 < Link.ourCommonSize cs d.name := by
    obtain ⟨hbad, -, -⟩ := LinkWithFacts.linkWith_ok h
    have hv : d.commonValid c = true := by
      unfold Link.badCommons at hbad
      have := List.flatMap_eq_nil_iff.mp hbad c (List.mem_of_getElem? hc)
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
      simpa using this d hd
    simp only [Link.SymDef.commonValid, hform, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
    omega
  rw [linkWith_commonPieces h]
  unfold LinkWithFacts.cpsW
  refine List.mem_flatMap.mpr ⟨(d.name, S, Link.ourCommonSize cs d.name, b), ?_, ?_⟩
  · unfold Link.commonAllocs
    refine List.mem_filterMap.mpr ⟨(d.name, S, A), hmemr, ?_⟩
    dsimp only
    rw [hfl]
  · unfold Link.commonPiecesFor
    simp [hpos]

end VerifiedCC.Proof.Emit
