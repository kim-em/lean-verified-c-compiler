/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkWithOut
import VerifiedCC.Proof.Emit.LinkHulls

/-!
# What the emission proofs read of a link (`LinkOut`, issue #1076)

The emission proofs (`Proof.Emit`) and the composition (`Main`) read a
few facts of the link of our components with foreign ones: that it is
well formed, that our pieces are in it unerased, that every nonforeign
piece of it is one of ours or one of its common pieces
(`Linked.commonPieces`), that a nonforeign common piece is a blank
`.bss` piece labelled at its base, and that no object our units may
modify is read-only in the image. `LinkOut cs L` collects them. Both
`Link.link` (`linkOut_of_link`, which has no common pieces) and
`Link.linkWith commons` (`linkOut_of_linkWith`) give it, for any foreign
components (commons included), when our components' definition rows
are nonweak (`OursStrong`: regular, or a common request), as an emitted
unit's are (`oursStrong_compsOf`). For a successful `linkWith`, a
nonforeign common piece is the linker's storage of our extent of a
common allocation (`ourCommon_piece`). The proofs of
`linkOut_of_linkWith` read `linkWith` directly, not through the
`linkWith []` transfer.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target

variable {prof : Link.Profile}

/-! ## Sorting by base -/

theorem perm_insertBy {α : Type} (key : α → Nat) (x : α) : ∀ l : List α, (Link.insertBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold Link.insertBy
    split
    · exact .refl _
    · exact ((perm_insertBy key x ys).cons y).trans (.swap x y ys)

theorem perm_sortBy {α : Type} (key : α → Nat) : ∀ l : List α, (Link.sortBy key l).Perm l
  | [] => .refl _
  | x :: xs => by
    show (Link.insertBy key x (Link.sortBy key xs)).Perm (x :: xs)
    exact (perm_insertBy key x _).trans ((perm_sortBy key xs).cons x)

/-! ## `Link.link`'s pieces and resolution -/

theorem link_pieces {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) :
    L.pieces = Link.sortBy (·.base)
      (cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => Link.erase cs i p c) := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → L = x := by
    intro b _ x e h
    by_cases hb : b
    · simp only [hb, ite_true, Except.ok.injEq] at h; exact h.symm
    · simp [hb] at h
  unfold Link.link at h
  rw [key _ _ _ h]

theorem link_multi {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) (l : Kraken.Label) (hl : l ∈ (cs.flatMap (·.defs)).map (·.name)) :
    ((Link.defsOf cs l).filter (!·.2.weak)).length ≤ 1 := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → b := by
    intro b _ x e h
    by_cases hb : b
    · exact hb
    · simp [hb] at h
  unfold Link.link at h
  have he := key _ _ _ h
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at he
  have hm := he.1.1.1.1.1.1
  rw [List.filterMap_eq_nil_iff] at hm
  have := hm l (List.mem_eraseDups.mpr hl)
  revert this; split
  · intro _; assumption
  · simp

/-- **No preemption of a strong definition**: in a successful link, a
strong definition of `l` by component `i` is the one `l` binds to. -/
theorem not_preempted {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {d : Link.SymDef} (hd : d ∈ c.defs) (hw : d.weak = false) : Link.preempted cs i d.name = false := by
  have hmem : (i, d) ∈ Link.defsOf cs d.name := by
    simp only [Link.defsOf, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, d, ⟨hd, by simp⟩, rfl⟩
  have hlen := link_multi h d.name (List.mem_map.mpr ⟨d, List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hd⟩, rfl⟩)
  have hf : (i, d) ∈ (Link.defsOf cs d.name).filter (!·.2.weak) := List.mem_filter.mpr ⟨hmem, by simp [hw]⟩
  unfold Link.preempted Link.winner
  cases hfind : (Link.defsOf cs d.name).find? (fun d => !d.2.weak) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (by simp [hw]) (hfind _ hmem)
  | some w =>
    have hw' : w ∈ (Link.defsOf cs d.name).filter (!·.2.weak) :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hfind, List.find?_some (p := fun d : Nat × Link.SymDef => !d.2.weak) hfind⟩
    have key : ∀ (fl : List (Nat × Link.SymDef)), (i, d) ∈ fl → w ∈ fl → fl.length ≤ 1 → w = (i, d) := by
      intro fl h1 h2 h3
      match fl, h1, h2, h3 with
      | [], h1, _, _ => cases h1
      | [x], h1, h2, _ =>
        simp only [List.mem_singleton] at h1 h2; rw [h1, h2]
      | _ :: _ :: _, _, _, h3 => simp at h3
    have := key _ hf hw' hlen
    subst this
    simp only [hfind]
    simp

/-- A component of strong definitions is not erased by a successful
link: none of its definitions is preempted. -/
theorem erase_of_strong {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (hl : Link.link cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    (hstrong : ∀ d ∈ c.defs, d.weak = false) (p : Link.Piece) :
    Link.erase cs i p c = { p with foreign := c.foreign } := by
  unfold Link.erase
  congr 1
  conv => rhs; rw [← List.map_id p.dirs]
  apply List.map_congr_left
  intro d _
  split
  · next l _ =>
    have : (c.defs.any (·.name == l) && Link.preempted cs i l) = false := by
      cases hany : c.defs.any (·.name == l)
      · rfl
      · obtain ⟨d', hd', hn⟩ := List.any_eq_true.mp hany
        have hn' : d'.name = l := by simpa using hn
        have := not_preempted hl hc hd' (hstrong d' hd')
        rw [hn'] at this; simp [this]
    rw [this]; rfl
  · rfl

/-! ## The predicate -/

/-- Every definition row of a nonforeign component is nonweak
(`weak = false`), regular or a common request (`.comm`), as an emitted
unit's are. -/
def OursStrong (cs : List Link.Component) : Prop :=
  ∀ c ∈ cs, c.foreign = false → ∀ d ∈ c.defs, d.weak = false

/-- The pieces of the nonforeign components of `cs`, in link order, each
classified nonforeign. -/
def ourPieces (cs : List Link.Component) : List Link.Piece :=
  cs.zipIdx.flatMap fun ci => if ci.1.foreign then [] else ci.1.pieces.map fun p => { p with foreign := false }

/-- **What the emission proofs read of a link** of components `cs` into
`L`: it is well formed; every input occurrence of a piece of our
components is in it unerased, with its multiplicity (`sub`); every
nonforeign piece of it is one of ours or one of its common pieces
(`only`, `Linked.commonPieces`); its nonforeign common pieces are
blank `.bss` pieces each labelled at its base (`common`); and no byte of
an object a nonforeign component may modify is read-only in the image
(`writable`). That a nonforeign common piece is the storage of our
extent of a common allocation holds of a successful `linkWith`
(`linkOut_of_linkWith`, `ourCommon_piece`), not of every such `L`. -/
structure LinkOut (cs : List Link.Component) (L : Link.Linked) : Prop where
  wf : L.wfErrors = []
  sub : ∃ rest, L.pieces.Perm (ourPieces cs ++ rest)
  only : ∀ q ∈ L.pieces, q.foreign = false → q ∈ ourPieces cs ∨ q ∈ L.commonPieces
  /-- A nonforeign common piece is a `.bss` piece of a positive length
  `o`, labelled with a name at its base, then `o` blank bytes (that `o`
  is our extent of the name, `ourCommonSize`, is `ourCommon_piece`'s, for
  a successful `linkWith`). -/
  common : ∀ q ∈ L.commonPieces, q.foreign = false → ∃ n o b, 0 < o ∧
    q = { foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank o] }
  writable : ∀ c ∈ cs, c.foreign = false → ∀ {l : Kraken.Label} {n : Nat}, (l, n) ∈ c.writable →
    ∀ {a : Int64}, L.addr l = some a → ∀ (st : Link.Linked.Stack) {y : Nat},
      a.toBitVec.toNat ≤ y → y < a.toBitVec.toNat + n → ¬ (L.toImage st).ReadOnlyAt y

theorem mem_ourPieces {cs : List Link.Component} {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    (hf : c.foreign = false) {p : Link.Piece} (hp : p ∈ c.pieces) : { p with foreign := false } ∈ ourPieces cs := by
  unfold ourPieces
  rw [List.mem_flatMap]
  refine ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, ?_⟩
  simp only [hf, Bool.false_eq_true, ite_false, List.mem_map]
  exact ⟨p, hp, rfl⟩

theorem mem_ourPieces_iff {cs : List Link.Component} {q : Link.Piece} :
    q ∈ ourPieces cs ↔ ∃ (i : Nat) (c : Link.Component) (p : Link.Piece), cs[i]? = some c ∧ c.foreign = false ∧ p ∈ c.pieces ∧ q = { p with foreign := false } := by
  unfold ourPieces
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨c, i⟩, hci, hq⟩
    rw [List.mem_zipIdx_iff_getElem?] at hci
    cases hf : c.foreign
    · simp only [hf, Bool.false_eq_true, ite_false, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨i, c, p, by simpa using hci, hf, hp, rfl⟩
    · simp [hf] at hq
  · rintro ⟨i, c, p, hc, hf, hp, rfl⟩
    refine ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, ?_⟩
    simp only [hf, Bool.false_eq_true, ite_false, List.mem_map]
    exact ⟨p, hp, rfl⟩

/-- **Our pieces are in the link.** -/
theorem LinkOut.mem {cs : List Link.Component} {L : Link.Linked} (h : LinkOut cs L) {i : Nat}
    {c : Link.Component} (hc : cs[i]? = some c) (hf : c.foreign = false) {p : Link.Piece} (hp : p ∈ c.pieces) :
    { p with foreign := false } ∈ L.pieces :=
  have ⟨_, hr⟩ := h.sub
  hr.mem_iff.mpr (List.mem_append_left _ (mem_ourPieces hc hf hp))

/-- A pointwise sublist of a `flatMap`. -/
theorem flatMap_sublist_flatMap {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, (f x).Sublist (g x)) → (l.flatMap f).Sublist (l.flatMap g)
  | [], _ => .slnil
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append (flatMap_sublist_flatMap fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## From `Link.link` -/

/-- The read-only ranges of a link with its RELRO ranges set to `r` (as
`Link.link` and `Link.linkWith` set them on success): the `.rodata`
ranges, then `r`. -/
theorem relro_set_readOnly (L : Link.Linked) (r : List (Nat × Nat)) (e : Kraken.Label) (st : Link.Linked.Stack) :
    (({ L with relro := r, envRet := e } : Link.Linked).toImage st).readOnly = L.hulls .rodata ++ r := rfl

/-- Setting the RELRO ranges and the return label moves no label. -/
theorem relro_set_addr (L : Link.Linked) (r : List (Nat × Nat)) (e l : Kraken.Label) :
    ({ L with relro := r, envRet := e } : Link.Linked).addr l = L.addr l := rfl

/-- **An object our units may modify is not read-only**, for a linked
program `L0` whose pieces are well formed (`wfErrors`: in address
order, so each loaded object's `.rodata` range is inside the global
hull, `hulls_sub_hull`), whose `.rodata` check passed (`Link.Linked.readOnlyObjects`) and
whose RELRO ranges are then `relroKept` of any candidates. -/
theorem writable_of_kept {cs : List Link.Component} {L0 : Link.Linked} (cands : List (Nat × Nat)) (e : Kraken.Label)
    (hwf : L0.wfErrors = []) (hro : L0.readOnlyObjects cs = []) {c : Link.Component} (hc : c ∈ cs) (hf : c.foreign = false)
    {l : Kraken.Label} {n : Nat} (hw : (l, n) ∈ c.writable) {a : Int64}
    (ha : ({ L0 with relro := Link.Linked.relroKept cands cs L0, envRet := e } : Link.Linked).addr l = some a)
    (st : Link.Linked.Stack) {y : Nat} (hy1 : a.toBitVec.toNat ≤ y) (hy2 : y < a.toBitVec.toNat + n) :
    ¬ (({ L0 with relro := Link.Linked.relroKept cands cs L0, envRet := e } : Link.Linked).toImage st).ReadOnlyAt y := by
  have hmem : (l, n) ∈ (cs.filter (!·.foreign)).flatMap Link.Component.writable :=
    List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hf]⟩, hw⟩
  rw [relro_set_addr] at ha
  rintro ⟨r, hr, h1, h2⟩
  rw [relro_set_readOnly] at hr
  simp only [List.mem_append] at hr
  rcases hr with hr | hr
  · obtain ⟨hne, -, -⟩ := hulls_sub_hull hwf hr
    simp only [Link.Linked.readOnlyObjects, hne, ↓reduceIte, List.filterMap_eq_nil_iff] at hro
    have := hro (l, n) hmem
    simp only [ha] at this
    split at this
    · rename_i hall
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      have := hall r hr
      omega
    · cases this
  · rw [Link.Linked.relroKept_eq] at hr
    obtain ⟨-, hk⟩ := List.mem_filter.mp hr
    simp only [List.all_eq_true] at hk
    rw [Link.Linked.writableExtents_eq] at hk
    have := hk (a.toBitVec.toNat, a.toBitVec.toNat + n)
      (List.mem_filterMap.mpr ⟨(l, n), hmem, by rw [Option.map_eq_some_iff]; exact ⟨a, ha, rfl⟩⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

/-- **`Link.link` gives `LinkOut`** of components whose nonforeign ones
have nonweak definitions. -/
theorem linkOut_of_link {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) (hs : ∀ c ∈ cs, c.foreign = false → ∀ d ∈ c.defs, d.weak = false) :
    LinkOut cs L := by
  have hstrong : ∀ {i c}, cs[i]? = some c → c.foreign = false → ∀ p, Link.erase cs i p c = { p with foreign := false } :=
    fun {i c} hc hf p => by rw [erase_of_strong h hc (hs c (List.mem_of_getElem? hc) hf) p, hf]
  have hpieces := link_pieces h
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → b ∧ x = L := by
    intro b _ x e h
    by_cases hb : b
    · simp [hb] at h; exact ⟨hb, h⟩
    · simp [hb] at h
  have h' := h
  unfold Link.link at h'
  obtain ⟨he, hL⟩ := key _ _ _ h'
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hL]; exact he.1.1.2
  · rw [hpieces]
    obtain ⟨rest, hr⟩ := List.Sublist.exists_perm_append (l₁ := ourPieces cs)
        (l₂ := cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => Link.erase cs i p c) (by
      apply flatMap_sublist_flatMap
      rintro ⟨c, i⟩ hci
      rw [List.mem_zipIdx_iff_getElem?] at hci
      have hc : cs[i]? = some c := by simpa using hci
      cases hf : c.foreign
      · simp only [Bool.false_eq_true, ite_false]
        rw [List.map_congr_left (fun p _ => (hstrong hc hf p))]
        exact List.Sublist.refl _
      · exact List.nil_sublist _)
    exact ⟨rest, (perm_sortBy _ _).trans hr⟩
  · intro q hq hqf
    rw [hpieces, mem_sortBy_iff, List.mem_flatMap] at hq
    obtain ⟨⟨c, i⟩, hci, hq⟩ := hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_zipIdx_iff_getElem?] at hci
    have hc : cs[i]? = some c := by simpa using hci
    have hf : c.foreign = false := hqf
    rw [hstrong hc hf p]
    exact .inl (mem_ourPieces hc hf hp)
  · intro q hq
    subst hL
    simp at hq
  · intro c hc hf l n hw a ha st y hy1 hy2
    subst hL
    exact writable_of_kept _ _ he.1.1.2 he.2 hc hf hw ha st hy1 hy2
where
  mem_sortBy_iff {α : Type} {key : α → Nat} {y : α} {l : List α} : y ∈ Link.sortBy key l ↔ y ∈ l :=
    (perm_sortBy key l).mem_iff

/-! ## From `Link.linkWith` -/

/-- A successful `linkWith`'s common pieces are its `commonPiecesFor`
pieces of each allocation. -/
theorem linkWith_commonPieces {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L) :
    L.commonPieces = LinkWithFacts.cpsW commons cs := by
  obtain ⟨-, -, hL⟩ := LinkWithFacts.linkWith_ok h
  subst hL; rfl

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

/-- `ourCommonSize`'s fold is at most a bound of its start and of each
common request of the name it reads. -/
theorem ourFold_ub (n : Kraken.Label) {S : Nat} : ∀ (ds : List Link.SymDef) (m : Nat), m ≤ S →
    (∀ d ∈ ds, d.name = n → d.form ≠ .regular → d.size ≤ S) →
    ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m ≤ S
  | [], _, hm, _ => hm
  | e :: ds, m, hm, h => by
    simp only [List.foldl_cons]
    refine ourFold_ub n ds _ ?_ fun d hd => h d (List.mem_cons_of_mem _ hd)
    split
    · rename_i he
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at he
      exact Nat.max_le.mpr ⟨hm, h e (List.mem_cons_self ..) he.1 he.2⟩
    · exact hm

/-- A common request of a name resolved to common storage of size `S`
is at most `S` bytes. -/
theorem request_le_storage {ds : List (Link.InputDefId × Link.Contribution)} {n : Kraken.Label} {S A : Nat}
    (h : Link.expectedResolution ds n = some (.commonStorage S A)) {s a : Nat}
    (hr : (s, a) ∈ Link.commonRequests (ds.filter (·.2.name == n))) : s ≤ S := by
  unfold Link.expectedResolution at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · generalize hrs : Link.commonRequests (ds.filter (·.2.name == n)) = rs at h hr
    cases rs with
    | nil => cases hr
    | cons r rs' =>
      dsimp only at h
      simp only [Option.some.injEq, Link.Resolution.commonStorage.injEq] at h
      rw [← h.1]
      exact LinkWithFacts.foldl_max_le (·.1) (r :: rs') 0 (s, a) hr

/-- A common request of a row of the link is among the requests of its
name. -/
theorem request_mem {cs : List Link.Component} {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {d : Link.SymDef} (hd : d ∈ c.defs) {al : Nat} (hform : d.form = .common al) :
    (d.size, al) ∈ Link.commonRequests ((Link.linkContributions cs).filter (·.2.name == d.name)) := by
  obtain ⟨x, -, hx⟩ := mem_linkInputs hc hd
  unfold Link.commonRequests
  refine List.mem_filterMap.mpr ⟨(x, d.contribution), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x, d), hx, rfl⟩,
    by simp [Link.SymDef.contribution]⟩, ?_⟩
  simp [Link.SymDef.contribution, hform]

/-- **Our extent of a common allocation is inside it**: when `n`
resolves to common storage of size `S`, our units' extent
(`ourCommonSize`) is at most `S`. -/
theorem ourCommonSize_le {cs : List Link.Component} {n : Kraken.Label} {S A : Nat}
    (h : Link.expectedResolution (Link.linkContributions cs) n = some (.commonStorage S A)) :
    Link.ourCommonSize cs n ≤ S := by
  unfold Link.ourCommonSize
  refine ourFold_ub n _ 0 (Nat.zero_le _) fun d hd hn hr => ?_
  obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_filter.mp hc).1
  cases hf : d.form with
  | regular => exact absurd hf hr
  | common al =>
    have := request_mem hi hd hf
    rw [hn] at this
    exact request_le_storage h this

/-- A name of `commonResolved` resolves to its common storage. -/
theorem commonResolved_res {cs : List Link.Component} {n : Kraken.Label} {s a : Nat}
    (h : (n, s, a) ∈ Link.commonResolved cs) :
    Link.expectedResolution (Link.linkContributions cs) n = some (.commonStorage s a) := by
  unfold Link.commonResolved at h
  obtain ⟨n', -, he⟩ := List.mem_filterMap.mp h
  split at he
  · rename_i s' a' hres
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact hres
  · cases he

/-- **The shape of the linker's piece of our commons**: a nonforeign
common piece of a successful `linkWith` is the `.bss` piece of our
extent `o = ourCommonSize cs n`, `0 < o ≤ s`, of the common storage of
a name `n` (size `s`, alignment `a`), at its one base `b` in `commons`, a multiple
of `a`, labelled `n` at `b`; when `o < s`, the foreign tail
`[b + o, b + s)` is a common piece too. -/
theorem ourCommon_piece {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {q : Link.Piece} (hq : q ∈ L.commonPieces) (hf : q.foreign = false) :
    ∃ n s a b, (n, s, a) ∈ Link.commonResolved cs ∧ commons.filter (·.1 == n) = [(n, b)] ∧ b % a = 0 ∧
      0 < Link.ourCommonSize cs n ∧ Link.ourCommonSize cs n ≤ s ∧
      q = { foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank (Link.ourCommonSize cs n)] } ∧
      (Link.ourCommonSize cs n < s →
        ({ foreign := true, kind := .bss, base := b + Link.ourCommonSize cs n,
           dirs := [Link.blank (s - Link.ourCommonSize cs n)] } : Link.Piece) ∈ L.commonPieces) := by
  have hcp := linkWith_commonPieces h
  rw [hcp] at hq
  unfold LinkWithFacts.cpsW at hq
  obtain ⟨⟨n, s, o, b⟩, ha, hq⟩ := List.mem_flatMap.mp hq
  unfold Link.commonAllocs at ha
  obtain ⟨⟨n', s', a⟩, hr, he⟩ := List.mem_filterMap.mp ha
  dsimp only at he
  rcases hfl : List.filter (fun x => x.fst == n') commons with _ | ⟨⟨x, b'⟩, _ | ⟨_, _⟩⟩ <;>
    rw [hfl] at he
  · cases he
  rotate_left
  · cases he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have hx : x = n' := by
    have : (x, b') ∈ commons.filter (·.1 == n') := by rw [hfl]; exact List.mem_singleton_self _
    simpa using (List.mem_filter.mp this).2
  subst hx
  -- the base's alignment, from `commonBaseErrors`
  obtain ⟨-, he', -⟩ := LinkWithFacts.linkWith_ok h
  have hbe : Link.commonBaseErrors commons cs = [] := by
    unfold LinkWithFacts.linkWithErrs at he'
    simp only [List.append_eq_nil_iff] at he'
    exact he'.1.1.1.1.2
  have hmod : b' % a = 0 := by
    unfold Link.commonBaseErrors at hbe
    have h1 := (List.append_eq_nil_iff.mp hbe).1
    have := List.filterMap_eq_nil_iff.mp h1 (x, s', a) hr
    dsimp only at this
    rw [hfl] at this
    simpa using this
  unfold Link.commonPiecesFor at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · by_cases ho : 0 < Link.ourCommonSize cs x
    · simp only [ho, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      refine ⟨x, s', a, b', hr, hfl, hmod, ho, ourCommonSize_le (commonResolved_res hr), rfl, fun hlt => ?_⟩
      rw [hcp]
      unfold LinkWithFacts.cpsW
      refine List.mem_flatMap.mpr ⟨(x, s', Link.ourCommonSize cs x, b'), ha, ?_⟩
      unfold Link.commonPiecesFor
      rw [List.mem_append]
      refine .inr ?_
      have hne : ¬ Link.ourCommonSize cs x = 0 := by omega
      simp only [hlt, hne, ↓reduceIte, List.mem_singleton]
    · simp [ho] at hq
  · split at hq
    · rw [List.mem_singleton] at hq
      subst hq
      split at hf <;> cases hf
    · cases hq

/-- **A successful `Link.linkWith commons` gives `LinkOut`** of
components whose nonforeign ones have nonweak definition rows
(`OursStrong`: regular rows or common requests), for any foreign
components and common bases. -/
theorem linkOut_of_linkWith {commons : List (Kraken.Label × Nat)} {cs : List Link.Component} {envRet : Kraken.Label}
    {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L) (hs : OursStrong cs) : LinkOut cs L := by
  have hstrong : ∀ {i c}, cs[i]? = some c → c.foreign = false → ∀ p,
      Link.eraseWith cs i p c = { p with foreign := false } :=
    fun {i c} hc hf p => by
      rw [LinkWithOut.eraseWith_of_strong h hc (fun d hd _ => hs c (List.mem_of_getElem? hc) hf d hd) p, hf]
  have hpieces := LinkWithOut.linkWith_pieces h
  refine ⟨LinkWithOut.linkWith_wf h, ?_, ?_, ?_, ?_⟩
  · rw [hpieces, LinkWithFacts.placedW]
    obtain ⟨rest, hr⟩ := List.Sublist.exists_perm_append (l₁ := ourPieces cs)
        (l₂ := (((cs.zipIdx.flatMap fun (x : Link.Component × Nat) =>
            x.1.pieces.map fun p => (Link.eraseWith cs x.2 p x.1, some x.2)) ++
          (LinkWithFacts.cpsW commons cs).map (fun q : Link.Piece => (q, (none : Option Nat))))).map
            (fun x : Link.Piece × Option Nat => x.1)) (by
      rw [List.map_append]
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      rw [List.map_flatMap]
      apply flatMap_sublist_flatMap
      rintro ⟨c, i⟩ hci
      rw [List.mem_zipIdx_iff_getElem?] at hci
      have hc : cs[i]? = some c := by simpa using hci
      cases hf : c.foreign
      · simp only [Bool.false_eq_true, ite_false]
        rw [List.map_congr_left (fun p _ => (hstrong hc hf p).symm), List.map_map]
        exact List.Sublist.refl _
      · exact List.nil_sublist _)
    exact ⟨rest, ((perm_sortBy _ _).map _).trans hr⟩
  · intro q hq hqf
    rw [hpieces, LinkWithFacts.placedW, List.mem_map] at hq
    obtain ⟨⟨q', o⟩, hq, rfl⟩ := hq
    rw [(perm_sortBy _ _).mem_iff, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨⟨c, i⟩, hci, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hq
      cases he
      rw [List.mem_zipIdx_iff_getElem?] at hci
      have hc : cs[i]? = some c := by simpa using hci
      have hf : c.foreign = false := hqf
      show Link.eraseWith cs i p c ∈ _ ∨ _
      rw [hstrong hc hf p]
      exact .inl (mem_ourPieces hc hf hp)
    · obtain ⟨q'', hq'', he⟩ := List.mem_map.mp hq
      cases he
      obtain ⟨-, -, hL⟩ := LinkWithFacts.linkWith_ok h
      subst hL
      exact .inr hq''
  · intro q hq hf
    obtain ⟨n, s, a, b, -, -, -, ho, -, rfl, -⟩ := ourCommon_piece h hq hf
    exact ⟨n, _, b, ho, rfl⟩
  · intro c hc hf l n hw a ha st y hy1 hy2
    obtain ⟨-, he, hL⟩ := LinkWithFacts.linkWith_ok h
    subst hL
    have hro : (LinkWithFacts.linkWithL0 commons cs envRet prof).readOnlyObjects cs = [] := by
      unfold LinkWithFacts.linkWithErrs at he
      simp only [List.append_eq_nil_iff] at he
      exact he.2
    have hwf : (LinkWithFacts.linkWithL0 commons cs envRet prof).wfErrors = [] := by
      unfold LinkWithFacts.linkWithErrs at he
      simp only [List.append_eq_nil_iff] at he
      exact he.1.1.2
    exact writable_of_kept _ _ hwf hro hc hf hw ha st hy1 hy2

end VerifiedCC.Proof.Emit
