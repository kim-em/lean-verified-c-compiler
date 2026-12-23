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
`.bss` piece labelled at its base, that no object our units may
modify is read-only in the image, and that each of our common requests
has a strong regular row of its name or a placed storage piece
(`commonRes`). `LinkOut cs L` collects them. `Link.link`
(`linkOut_of_link`, which has no common pieces) gives it when our
components' definition rows are regular and nonweak; `Link.linkWith commons`
(`linkOut_of_linkWith`) when they are nonweak (`OursStrong`: regular,
or a common request), as an emitted unit's are (`oursStrong_compsOf`);
both for any foreign components (commons included). For a successful `linkWith`, a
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
blank `.bss` pieces each labelled at its base (`common`); no byte of
an object a nonforeign component may modify is read-only in the image
(`writable`); and each common request of a nonforeign component has a
strong regular row of its name or a storage piece (`commonRes`). That a nonforeign common piece is the storage of our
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
  /-- A common request (`.comm`) of a nonforeign component: a strong
  regular row of its name exists, or, with none, the link has a
  nonforeign blank `.bss` piece of at least the request's size labelled
  with the name at its base, a multiple of the request's alignment. For
  a successful `linkWith`, the row is the name's resolution and
  provider, and the piece a common piece of its storage
  (`ourCommon_resolves`). -/
  commonRes : ∀ (i : Nat) (c : Link.Component), cs[i]? = some c → c.foreign = false →
    ∀ d ∈ c.defs, ∀ al, d.form = .common al →
      (∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef), cs[j]? = some c' ∧ d' ∈ c'.defs ∧
        d'.name = d.name ∧ d'.form = .regular ∧ d'.weak = false) ∨
      ((¬ ∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef), cs[j]? = some c' ∧ d' ∈ c'.defs ∧
          d'.name = d.name ∧ d'.form = .regular ∧ d'.weak = false) ∧
        ∃ b o, b % al = 0 ∧ d.size ≤ o ∧
        ({ foreign := false, kind := .bss, base := b, dirs := [⟨.label d.name, 0⟩, Link.blank o] } : Link.Piece) ∈
          L.pieces)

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
have nonweak definitions, all regular (`hreg`, which discharges
`commonRes` vacuously; `Link.link` allocates no common storage). -/
theorem linkOut_of_link {cs : List Link.Component} {envRet : Kraken.Label} {L : Link.Linked}
    (h : Link.link cs envRet prof = .ok L) (hs : ∀ c ∈ cs, c.foreign = false → ∀ d ∈ c.defs, d.weak = false)
    (hreg : ∀ c ∈ cs, c.foreign = false → ∀ d ∈ c.defs, d.form = .regular) :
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · intro i c hc hf d hd al hform
    rw [hreg c (List.mem_of_getElem? hc) hf d hd] at hform; cases hform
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

/-- **A common piece is placed** among the link's pieces. -/
theorem commonPiece_mem {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {q : Link.Piece} (hq : q ∈ L.commonPieces) : q ∈ L.pieces := by
  rw [linkWith_commonPieces h] at hq
  rw [LinkWithOut.linkWith_pieces h, LinkWithFacts.placedW, List.mem_map]
  refine ⟨(q, none), ?_, rfl⟩
  rw [(perm_sortBy _ _).mem_iff, List.mem_append]
  exact .inr (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- Of two powers of two, the smaller divides the larger. -/
theorem pow2_dvd {a b : Nat} (ha : a.IsPowerOfTwo) (hb : b.IsPowerOfTwo) (h : a ≤ b) : a ∣ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp h)

/-- **Each alignment divides the largest**, when all are powers of two. -/
theorem dvd_foldl_max {α : Type} (f : α → Nat) (rs : List α) (hp : ∀ x ∈ rs, (f x).IsPowerOfTwo) :
    ∀ x ∈ rs, f x ∣ rs.foldl (fun m x => max m (f x)) 0 := by
  intro x hx
  have hle := LinkWithFacts.foldl_max_le f rs 0 x hx
  rcases LinkWithFacts.foldl_max_mem f rs 0 with h0 | ⟨y, hy, he⟩
  · rw [h0]; exact Nat.dvd_zero _
  · rw [he] at hle ⊢
    exact pow2_dvd (hp x hx) (hp y hy) hle

/-- The alignment a valid common request asks for is a power of two. -/
theorem commonValid_pow2 {c : Link.Component} {d : Link.SymDef} {al : Nat} (hv : d.commonValid c = true)
    (hform : d.form = .common al) : al.IsPowerOfTwo := by
  simp only [Link.SymDef.commonValid, hform, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hpos⟩, hand⟩ := hv.1
  exact (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).mp hand

/-- In a successful `linkWith`, every common row is valid. -/
theorem commonValid_of {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {c : Link.Component} (hc : c ∈ cs) {d : Link.SymDef} (hd : d ∈ c.defs) : d.commonValid c = true := by
  obtain ⟨hbad, -, -⟩ := LinkWithFacts.linkWith_ok h
  unfold Link.badCommons at hbad
  have := List.flatMap_eq_nil_iff.mp hbad c hc
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
  simpa using this d hd

/-- **A common request's alignment divides its storage's**, in a
successful `linkWith`: the storage's is the largest request's, and all
are powers of two. -/
theorem request_align_dvd {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L) {n : Kraken.Label}
    {S A : Nat} (hres : Link.expectedResolution (Link.linkContributions cs) n = some (.commonStorage S A)) {s a : Nat}
    (hr : (s, a) ∈ Link.commonRequests ((Link.linkContributions cs).filter (·.2.name == n))) : a ∣ A := by
  have hp : ∀ x ∈ Link.commonRequests ((Link.linkContributions cs).filter (·.2.name == n)), x.2.IsPowerOfTwo := by
    intro x hx
    unfold Link.commonRequests at hx
    obtain ⟨⟨y, k⟩, hy, hyx⟩ := List.mem_filterMap.mp hx
    obtain ⟨⟨y', e⟩, he, hye⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    cases hye
    obtain ⟨c', hc', he', -⟩ := LinkWithFacts.linkInputs_mem he
    have hv := commonValid_of h (List.mem_of_getElem? hc') he'
    revert hyx
    unfold Link.SymDef.contribution
    cases hf : e.form with
    | regular => cases e.weak <;> simp
    | common a' =>
      simp only [Option.some.injEq]
      rintro rfl
      exact commonValid_pow2 hv hf
  unfold Link.expectedResolution at hres
  dsimp only at hres
  split at hres
  · cases hres
  · cases hres
  · generalize hrs : Link.commonRequests ((Link.linkContributions cs).filter (·.2.name == n)) = rs at hres hr hp
    cases rs with
    | nil => cases hr
    | cons r rs' =>
      dsimp only at hres
      simp only [Option.some.injEq, Link.Resolution.commonStorage.injEq] at hres
      rw [← hres.2]
      exact dvd_foldl_max (·.2) (r :: rs') hp (s, a) hr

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
preempted by a strong regular definition `d'` of the name (some
component's row, the input definition `x` the name resolves to, `d'` the
provider's definition), or the name resolves to common storage of size
`s` and alignment `a`, at its one base `b` in `commons`, a multiple of
`a`, so of the request's alignment `al` (`request_align_dvd`), and the linker's piece of our extent (at least `d.size`, at most
`s`) is a common piece, labelled with the name at `b`
(`ourCommon_piece`, `ourCommon_run`). -/
theorem ourCommon_resolves {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {i : Nat} {c : Link.Component} (hc : cs[i]? = some c) (hf : c.foreign = false)
    {d : Link.SymDef} (hd : d ∈ c.defs) {al : Nat} (hform : d.form = .common al) :
    (∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef) (x : Link.InputDefId), cs[j]? = some c' ∧ d' ∈ c'.defs ∧
      d'.name = d.name ∧ d'.form = .regular ∧ d'.weak = false ∧ x.comp = j ∧
      L.resolution d.name = some (.regular x) ∧ L.providerDef d.name = some d') ∨
    (∃ s a b, (d.name, s, a) ∈ Link.commonResolved cs ∧ L.resolution d.name = some (.commonStorage s a) ∧
      commons.filter (·.1 == d.name) = [(d.name, b)] ∧
      b % a = 0 ∧ b % al = 0 ∧ d.size ≤ Link.ourCommonSize cs d.name ∧ Link.ourCommonSize cs d.name ≤ s ∧
      ({ foreign := false, kind := .bss, base := b,
         dirs := [⟨.label d.name, 0⟩, Link.blank (Link.ourCommonSize cs d.name)] } : Link.Piece) ∈ L.commonPieces) := by
  by_cases hstrong : ∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef), cs[j]? = some c' ∧ d' ∈ c'.defs ∧ d'.name = d.name ∧ d'.form = .regular ∧
      d'.weak = false
  · obtain ⟨j, c', d', hc', hd', hn, hr, hw⟩ := hstrong
    obtain ⟨x, hx, -, hres, hprov⟩ := LinkWithOut.strong_resolution h hc' hd' hw hr
    rw [hn] at hres hprov
    exact .inl ⟨j, c', d', x, hc', hd', hn, hr, hw, hx, hres, hprov⟩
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
  have hreq := request_mem hc hd hform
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
  have hmod' : b % al = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (request_align_dvd h hres hreq) (Nat.dvd_of_mod_eq_zero hmod))
  refine ⟨S, A, b, hmemr, by rw [LinkWithFacts.linkWith_resolution h]; exact hres, hfl, hmod, hmod', hle,
    ourCommonSize_le hres, ?_⟩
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
  refine ⟨LinkWithOut.linkWith_wf h, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i c hc hf d hd al hform
    by_cases hs : ∃ (j : Nat) (c' : Link.Component) (d' : Link.SymDef), cs[j]? = some c' ∧ d' ∈ c'.defs ∧
        d'.name = d.name ∧ d'.form = .regular ∧ d'.weak = false
    · exact .inl hs
    rcases ourCommon_resolves h hc hf hd hform with ⟨j, c', d', -, hc', hd', hn, hr, hw, -⟩ |
        ⟨-, -, b, -, -, -, -, hal, hle, -, hq⟩
    · exact (hs ⟨j, c', d', hc', hd', hn, hr, hw⟩).elim
    · exact .inr ⟨hs, b, _, hal, hle, commonPiece_mem h hq⟩

end VerifiedCC.Proof.Emit
