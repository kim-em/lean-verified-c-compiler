/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Links

/-!
# The link's strong definitions, from the check `linkWith` runs

Theorem 2's premises link the compiled units with foreign components by
`Link.linkWith`, which refuses two strong regular definitions of a name
(`LinkError.multiplyDefined`, `LinkWithOut.linkWith_multi`). This file
reads that check at the source's contributions
(`Main.inputContributions`), which the statements' resolved source
`srcAt` is computed from:

* **`oneStrong_of_link`**: each name has at most one strong contribution
  (`Proof.Iface.OneStrong`). A strong contribution of a unit is a strong
  regular row of its compiled component (`src_row`: the row's contribution
  equals the unit's, so it keeps the strong form), a unit
  contributes at most one row of each name (`Setting.src_nodup`'s
  argument), and the foreign rows are the link's own (`link_contribs`,
  which identifies the foreign suffix before filtering).
* **`commonStorage_of_link`**: a common definition `srcAt` keeps
  resolves, in the link, to the commons' storage: the source's
  resolution is (`Proof.Iface.commonStorage_at`), so the name has no
  strong contribution; a strong row of a compiled unit would be one
  (`row_src`, which carries the row's contribution back to the unit), and
  the foreign rows are the source's. The unit's
  common request (`comp_def_comm`) then makes the storage the commons'.

Both are what `Chain.links` asks (`Main/Compose.lean`). `StartPremises`
carries both link facts: the emission's `CommEnv` uses `OneStrong`, and
the data-image proof consumes `CommonsStored`.
-/

namespace VerifiedCC.Main.OneStrong

open LeanCFrontend VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.Emit VerifiedCC.Backend.X64
open VerifiedCC.Proof.Iface
open VerifiedCC.IR hiding Label
open VerifiedCC.Main.Links

variable {prof : Link.Profile} {units : List (Opts × Ast.Program)} {lcs : List Lc.Unit} {objs : List Obj}
  {bases : List (List Nat)} {foreign : List Link.Component}

/-- Unit `i` of a pipeline: its source, lowering and object, the object
emitted from the lowering after the passes (`mOf`). -/
theorem unit_of_pipeline (hp : Pipeline units lcs objs) {i : Nat} {o : Opts} {P : Ast.Program}
    (hu : units[i]? = some (o, P)) :
    ∃ U obj, lcs[i]? = some U ∧ objs[i]? = some obj ∧ lower P = .ok U ∧ emit o (mOf o U) place = .ok obj := by
  have hl : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  have hP : (units.map (·.2))[i]? = some P := by simp [List.getElem?_map, hu]
  obtain ⟨U, hU, hlow⟩ := lower_get_left hl hP
  have he := emit_of_pipeline hp
  obtain ⟨obj, ho, hem⟩ := objs_get _ _ _ he.1 he.2 i _ (ms_get_of hU)
  have hopt : optsOf (units.map (·.1)) i = o := by simp [optsOf, List.getElem?_map, hu]
  simp only [rulesOf, optsAt, hopt] at hem
  exact ⟨U, obj, hU, ho, hlow, hem⟩

theorem objs_length (hp : Pipeline units lcs objs) : objs.length = units.length := by
  have he := emit_of_pipeline hp
  rw [Proof.Emit.objs_length _ _ _ he.1 he.2]; simp [hp.2.2.1]

/-! ### Counting strong rows -/

/-- The strong contributions of `n` among the link's are its strong
regular definitions (`Link.defsOf`), one for one. -/
theorem strong_count (cs : List Link.Component) (n : _root_.Label) :
    (((Link.linkContributions cs).filter (·.2.name == n)).filter (·.2.form == .strong)).length =
      ((Link.defsOf cs n).filter fun d => d.2.form == .regular && !d.2.weak).length := by
  rw [LinkWithFacts.contribs_filter, ← LinkWithFacts.linkInputs_filter, List.filter_map, List.filter_map, List.length_map,
    List.length_map]
  congr 2
  funext y
  simp only [Function.comp_apply, LinkWithOut.contribution_strong]

/-- **At most one strong contribution of each name in a successful
`linkWith`** (`LinkError.multiplyDefined`). -/
theorem link_strong_le {commons : List (_root_.Label × Nat)} {cs : List Link.Component} {envRet : _root_.Label}
    {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L) (n : _root_.Label) :
    ((Link.linkContributions cs).filter fun x => x.2.name == n && x.2.form == .strong).length ≤ 1 := by
  rw [← strong_filter, strong_count]
  cases hD : (Link.defsOf cs n).filter (fun d => d.2.form == .regular && !d.2.weak) with
  | nil => simp
  | cons y t =>
    rw [← hD]
    have hy : y ∈ Link.defsOf cs n := (List.mem_filter.1 (hD ▸ List.mem_cons_self : y ∈ _)).1
    simp only [Link.defsOf, List.mem_flatMap, List.mem_map, List.mem_filter] at hy
    obtain ⟨⟨c, i⟩, hc, d, ⟨hd, hdn⟩, rfl⟩ := hy
    refine LinkWithOut.linkWith_multi h n (List.mem_map.2 ⟨d, List.mem_flatMap.2 ⟨c, ?_, hd⟩, beq_iff_eq.1 hdn⟩)
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hc)

theorem flatMap_length_le {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ a ∈ l, (f a).length ≤ (g a).length) : (l.flatMap f).length ≤ (l.flatMap g).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem length_le_one_of_nodup {l : List String} {n : String} (hnd : l.Nodup) (h : ∀ x ∈ l, x = n) : l.length ≤ 1 := by
  match l, hnd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hnd, h =>
    exfalso
    have := List.nodup_cons.1 hnd
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact this.1 (ha.trans hb.symm ▸ List.mem_cons_self)

/-! ### A unit's strong contributions are its component's strong rows -/

/-- A contribution of unit `i` is a row of its component
(`src_comp_of`). -/
theorem src_row (hp : Pipeline units lcs objs) {i : Nat} {o : Opts} {P : Ast.Program}
    (hu : units[i]? = some (o, P)) {obj : Obj} (ho : objs[i]? = some obj) (b : List Nat)
    {ct : Link.Contribution} (hct : ct ∈ Main.sourceContributions units i) :
    ∃ d ∈ (obj.toObject.component b).defs, d.contribution = ct := by
  obtain ⟨U, obj', -, ho', hlow, hem⟩ := unit_of_pipeline hp hu
  rw [ho] at ho'; cases ho'
  exact src_comp_of hu (Proof.Lower.lower_ok hlow).2.2 hem hct

/-- A row of unit `i`'s component is a contribution of the unit
(`comp_src_of`). -/
theorem row_src (hp : Pipeline units lcs objs) {i : Nat} {o : Opts} {P : Ast.Program}
    (hu : units[i]? = some (o, P)) {obj : Obj} (ho : objs[i]? = some obj) (b : List Nat)
    {d : Link.SymDef} (hd : d ∈ (obj.toObject.component b).defs) : d.contribution ∈ Main.sourceContributions units i := by
  obtain ⟨U, obj', -, ho', hlow, hem⟩ := unit_of_pipeline hp hu
  rw [ho] at ho'; cases ho'
  exact comp_src_of hu (Proof.Lower.lower_ok hlow).2.2 hem hd

/-! ### The link's contributions, split -/

/-- Our components, as Theorem 2's premises link them. -/
abbrev ours (objs : List Obj) (bases : List (List Nat)) : List Link.Component :=
  (objs.zip bases).map fun (o, b) => o.component b

theorem ours_length (hp : Pipeline units lcs objs) (hb : bases.length = objs.length) :
    (ours objs bases).length = units.length := by
  simp [ours, List.length_zip, hb, objs_length hp]

theorem ours_get {objs : List Obj} {bases : List (List Nat)} {i : Nat} {c : Link.Component}
    (h : (ours objs bases)[i]? = some c) :
    ∃ obj b, objs[i]? = some obj ∧ bases[i]? = some b ∧ c = obj.toObject.component b := by
  rw [List.getElem?_map] at h
  cases hz : (objs.zip bases)[i]? with
  | none => rw [hz] at h; cases h
  | some ob =>
    rw [hz] at h; cases h
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hz
    exact ⟨ob.1, ob.2, h1, h2, rfl⟩

/-- The link's contributions: ours, then the foreign components', which
are the source's (`Main.foreignInputs`). -/
theorem link_contribs (hp : Pipeline units lcs objs) (hb : bases.length = objs.length) :
    Link.linkContributions (ours objs bases ++ foreign) =
      (Link.linkInputs (ours objs bases)).map (fun (x, d) => (x, d.contribution)) ++
        (Main.foreignInputs units foreign).map (fun (x, d) => (x, d.contribution)) := by
  unfold Link.linkContributions
  rw [LinkOk.linkInputs_append, List.map_append, ours_length hp hb]
  rfl

theorem withInputIds_names (i : Nat) (cs : List Link.Contribution) :
    (Main.withInputIds i cs).map (·.2.name) = cs.map (·.name) := by
  unfold Main.withInputIds
  rw [List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 cs, List.map_map]
  rfl

/-- **Each name has at most one strong contribution** (`OneStrong`), from
the multiple-definition check of the link of Theorem 2's premises. -/
theorem oneStrong_of_link (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    {commons : List (_root_.Label × Nat)} {envRet : _root_.Label} {L : Link.Linked}
    (hl : Link.linkWith commons (ours objs bases ++ foreign) envRet prof = .ok L) : OneStrong units foreign := by
  intro n
  have hlink := link_strong_le hl n
  rw [link_contribs hp hb, List.filter_append, List.length_append] at hlink
  unfold Main.inputContributions
  rw [List.filter_append, List.length_append]
  refine Nat.le_trans (Nat.add_le_add_right ?_ _) hlink
  -- The units' part, unit by unit.
  rw [List.filter_flatMap, Link.linkInputs, List.map_flatMap, List.filter_flatMap]
  have hr : List.range units.length = (ours objs bases).zipIdx.map (·.2) := by
    rw [List.zipIdx_map_snd, ours_length hp hb, List.range_eq_range']
  rw [hr, List.flatMap_map]
  refine flatMap_length_le _ _ _ fun ⟨c, i⟩ hci => ?_
  have hc : (ours objs bases)[i]? = some c := List.mem_zipIdx_iff_getElem?.1 hci
  have hi : i < units.length := by
    rw [← ours_length hp hb]; exact (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨⟨o, P⟩, hu⟩ : ∃ x, units[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨obj, b, ho, -, rfl⟩ := ours_get hc
  -- At most one contribution of the name.
  have hle : ((Main.withInputIds i (Main.sourceContributions units i)).filter fun x =>
      x.2.name == n && x.2.form == .strong).length ≤ 1 := by
    obtain ⟨U, -, -, -, hlow, -⟩ := unit_of_pipeline hp hu
    have hnd := src_nodup_of hu hlow
    rw [← withInputIds_names i] at hnd
    have := length_le_one_of_nodup (n := n) (hnd.sublist ((List.filter_sublist (p := fun x : Link.InputDefId × Link.Contribution =>
      x.2.name == n && x.2.form == .strong)).map _)) (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := (List.mem_filter.1 he).2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1)
    rwa [List.length_map] at this
  cases hL : (Main.withInputIds i (Main.sourceContributions units i)).filter
      (fun x => x.2.name == n && x.2.form == .strong) with
  | nil => simp
  | cons e t =>
    rw [hL] at hle
    have he : e ∈ (Main.withInputIds i (Main.sourceContributions units i)).filter
        (fun x => x.2.name == n && x.2.form == .strong) := by rw [hL]; exact List.mem_cons_self
    obtain ⟨he, hpe⟩ := List.mem_filter.1 he
    obtain ⟨-, hct⟩ := withInputIds_inv he
    obtain ⟨d, hd, hde⟩ := src_row hp hu ho b hct
    obtain ⟨x, -, hx⟩ := mem_inputDefsFrom i [] _ d hd
    have hm : (x, d.contribution) ∈ ((Link.Component.inputDefs i (obj.component b)).map
        fun x => (x.1, x.2.contribution)).filter fun x => x.2.name == n && x.2.form == .strong :=
      List.mem_filter.2 ⟨List.mem_map.2 ⟨(x, d), hx, rfl⟩, by rw [hde]; exact hpe⟩
    have := List.length_pos_of_mem hm
    simp only [List.length_cons] at hle ⊢
    omega

/-! ### A common `srcAt` keeps resolves, in the link, to the commons' storage -/

/-- A name resolved to the commons' storage has no strong contribution. -/
theorem strong_nil_of_storage {cs : List (Link.InputDefId × Link.Contribution)} {n : _root_.Label} {sz al : Nat}
    (h : Link.expectedResolution cs n = some (.commonStorage sz al)) :
    cs.filter (fun x => x.2.name == n && x.2.form == .strong) = [] := by
  unfold Link.expectedResolution at h
  simp only at h
  rw [strong_filter] at h
  cases hL : cs.filter (fun x => x.2.name == n && x.2.form == .strong) with
  | nil => rfl
  | cons a t =>
    rw [hL] at h
    cases t with
    | nil => simp at h
    | cons _ _ => simp at h

/-- A definition `srcAt` defines that is a common definition is an entry
of the units as elaborated, unrewritten. -/
theorem keptCommon_inv {s : C.Sym} {x : Nat × Ast.GlobalVar}
    (hx : x ∈ (Main.srcAt LeanCFrontend.Target.x86_64_linux units foreign).objDefs s) (hc : x.2.isCommonDef = true) :
    ∃ P, (units.map (·.2))[x.1]? = some P ∧ x.2 ∈ P.globals.toList := by
  have hS := linkRw_srcAt units foreign
  obtain ⟨hx, -⟩ := C.Linked.mem_objDefs hx
  obtain ⟨u, g'⟩ := x
  obtain ⟨P, g, hP, hg, rfl, -⟩ := hS.objDecls_inv hx
  have hρ : srcAtRw units foreign g = g := by
    rcases hS.rw.keep g with e | ⟨-, hd, -⟩
    · exact e
    · exact absurd hd (tentative_of_commonDef hc)
  exact ⟨P, hP, by rw [hρ]; exact hg⟩

/-- **A common definition `srcAt` keeps resolves, in the link of Theorem
2's premises, to the commons' storage** (the premise `hcs` of the
startup memory's data image). -/
theorem commonStorage_of_link (hp : Pipeline units lcs objs) (hb : bases.length = objs.length)
    {commons : List (_root_.Label × Nat)} {envRet : _root_.Label} {L : Link.Linked}
    (hl : Link.linkWith commons (ours objs bases ++ foreign) envRet prof = .ok L)
    (hwf : (Main.srcAt LeanCFrontend.Target.x86_64_linux units foreign).WF) :
    ∀ s ∈ (Main.srcAt LeanCFrontend.Target.x86_64_linux units foreign).syms,
      ∀ x ∈ (Main.srcAt LeanCFrontend.Target.x86_64_linux units foreign).objDefs s, x.2.isCommonDef = true →
        ∃ sz al, L.resolution x.2.symbol = some (.commonStorage sz al) := by
  intro s _ x hx hc
  have hos := oneStrong_of_link hp hb hl
  obtain ⟨sz, al, hres⟩ := commonStorage_at hos hwf hx hc
  have hnil := strong_nil_of_storage hres
  unfold Main.inputContributions at hnil
  rw [List.filter_append, List.append_eq_nil_iff] at hnil
  obtain ⟨hA, hB⟩ := hnil
  -- No strong row of ours of the name: it would be a strong contribution of its unit.
  have hLo : ((Link.linkInputs (ours objs bases)).map (fun (x, d) => (x, d.contribution))).filter
      (fun y => y.2.name == x.2.symbol && y.2.form == .strong) = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro y hy
    obtain ⟨hy, hpy⟩ := List.mem_filter.1 hy
    obtain ⟨⟨xid, d⟩, hy2, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨c, i⟩, hci, hy3⟩ := List.mem_flatMap.1 hy2
    have hc' : (ours objs bases)[i]? = some c := List.mem_zipIdx_iff_getElem?.1 hci
    have hi : i < units.length := by
      rw [← ours_length hp hb]; exact (List.getElem?_eq_some_iff.1 hc').1
    obtain ⟨⟨o, P⟩, hu⟩ : ∃ z, units[i]? = some z := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨obj, b, ho, -, rfl⟩ := ours_get hc'
    obtain ⟨-, hd⟩ := inputDefsFrom_comp i [] _ _ _ hy3
    have hct := row_src hp hu ho b hd
    obtain ⟨z, -, hm⟩ := mem_withInputIds hct
    have : (z, d.contribution) ∈ ((List.range units.length).flatMap fun i =>
        Main.withInputIds i (Main.sourceContributions units i)).filter
          (fun y => y.2.name == x.2.symbol && y.2.form == .strong) := by
      refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩, hpy⟩
      exact hm
    rw [hA] at this; cases this
  -- Our common request of the name.
  obtain ⟨P, hP, hg⟩ := keptCommon_inv hx hc
  obtain ⟨o, hu⟩ := get_units hP
  obtain ⟨U, obj, hU, ho, hlow, hem⟩ := unit_of_pipeline hp hu
  have hst := tentative_of_commonDef hc
  obtain ⟨y, hy, hgy⟩ := mem_of_global (Proof.Lower.lower_ok hlow).2.2 hg (kept_of_def hst)
  obtain ⟨hn, -, -, hini⟩ := global_ok hgy
  have hcomm : isComm y = true := by
    have h1 := global_common hgy
    have h2 : y.name.internal = false := by rw [hn]; exact refOf_internal.2 (ext_of_commonDef hc)
    simp [isComm, h1, hc, h2, hini.2 hst]
  obtain ⟨b, hbu⟩ : ∃ b, bases[x.1]? = some b :=
    ⟨_, List.getElem?_eq_getElem (by rw [hb]; exact (List.getElem?_eq_some_iff.1 ho).1)⟩
  have hrow := comp_def_comm (b := b) hem (by rw [mOf_globals]; exact hy) hcomm
  have hcu : (ours objs bases)[x.1]? = some (obj.component b) := by
    rw [List.getElem?_map, show (objs.zip bases)[x.1]? = some (obj, b) from List.getElem?_zip_eq_some.2 ⟨ho, hbu⟩]
    rfl
  obtain ⟨xid, -, hxid⟩ := mem_inputDefsFrom x.1 [] _ _ hrow
  have hmem : (xid, ({ name := y.name.name, func := false, size := y.size, form := .common y.align } :
      Link.SymDef).contribution) ∈ Link.linkContributions (ours objs bases ++ foreign) := by
    rw [link_contribs hp hb]
    refine List.mem_append_left _ (List.mem_map.2 ⟨(xid, _), List.mem_flatMap.2 ⟨(obj.component b, x.1),
      List.mem_zipIdx_iff_getElem?.2 hcu, hxid⟩, rfl⟩)
  have hyn : y.name.name = x.2.symbol := by rw [hn]; rfl
  -- The link's resolution of the name.
  rw [LinkWithFacts.linkWith_resolution hl]
  unfold Link.expectedResolution
  simp only
  rw [strong_filter, link_contribs hp hb, List.filter_append, hLo, hB, List.nil_append]
  dsimp only
  split
  · next hrq =>
    have : (y.size, y.align) ∈ Link.commonRequests ((Link.linkContributions (ours objs bases ++ foreign)).filter
        (·.2.name == x.2.symbol)) := by
      unfold Link.commonRequests
      refine List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨hmem, ?_⟩, rfl⟩
      simp [Link.SymDef.contribution, hyn]
    rw [link_contribs hp hb] at this
    rw [hrq] at this; cases this
  · exact ⟨_, _, rfl⟩

/-- **The link's facts on the commons** (`LinksPiece`): from the checks
`linkWith` runs, at most one strong definition of each name
(`oneStrong_of_link`), and the common storage of each common definition
(`commonStorage_of_link`). -/
theorem linksPiece : LinksPiece := fun _ _ _ _ _ _ _ _ _ hp hb hl hwf =>
  ⟨oneStrong_of_link hp hb hl, commonStorage_of_link hp hb hl hwf⟩

end VerifiedCC.Main.OneStrong
