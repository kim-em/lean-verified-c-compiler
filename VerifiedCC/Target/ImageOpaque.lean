/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCheck
import VerifiedCC.Target.LinkWithFacts

/-!
# The opaque path's `linkWith []` witness (docs/design/COMMON-EVIDENCE.md, section 5.1)

With no common of ours (`ImageCommons.ourCommonNames units = []`), the
check's model is today's: `Link.link` of our placed units and one opaque
foreign component (`ImageCheck.model`). The opaque path gains no check
and no refusal; its `linkWith []` witness is proved here, not checked.

`checkFile_nil_linkWith`: a passing `checkFile` gives
`Link.linkWith [] (ours ++ [fc]) envRet = .ok L'` beside today's `link`
witness, with the same pieces, boundary, symbols, volatile table,
profile, return label and kept RELRO ranges, and `ImageFacts` of `L'`.
The premises of the transfer (`LinkWithFacts.linkWith_nil_of_link` and
`linkWith_nil_of_link_relro`) are discharged from what the accepted
verdict already establishes:

* every definition is regular: our units' by the legacy gate
  (`commonEntry`), the foreign component's by construction;
* `DupLabelsKept`: the foreign component defines no name our units
  define strongly (`fsyms` excludes `strongOurs`), and no weak row of a
  name our units define weakly (`weakTies = []`), so its row of every
  name it defines wins (`dupLabelsKept_ours_fc`);
* RELRO: our placed components have `relro = []` (`place`) and `fc` is
  the only foreign component (`relroApart_of_one_foreign`).
-/

namespace VerifiedCC.Target.ImageOpaque

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck
open VerifiedCC.Target.LinkWithFacts

/-! ## The labels premise -/

theorem mem_defsOf {cs : List Component} {i : Nat} {c : Component} {d : SymDef} {l : Label}
    (hc : cs[i]? = some c) (hd : d ∈ c.defs) (hn : d.name = l) : (i, d) ∈ defsOf cs l := by
  unfold defsOf
  rw [List.mem_flatMap]
  refine ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr hc, ?_⟩
  exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hn]⟩, rfl⟩

/-- `winner` returns a definition of `defsOf`, and a weak one only when
`defsOf` has no strong one. -/
theorem winner_spec {cs : List Component} {l : Label} {x : Nat × SymDef} (h : winner cs l = some x) :
    x ∈ defsOf cs l ∧ (x.2.weak = true → ∀ y ∈ defsOf cs l, y.2.weak = true) := by
  unfold winner at h
  dsimp only at h
  split at h
  · rename_i d hd
    cases h
    refine ⟨List.mem_of_find?_eq_some hd, fun hw => ?_⟩
    have := List.find?_some hd
    simp [hw] at this
  · rename_i hn
    refine ⟨List.mem_of_mem_head? h, fun _ y hy => ?_⟩
    have := List.find?_eq_none.mp hn y hy
    simpa using this

/-- **The foreign component keeps every label it defines**, when it is
the last component, after our nonforeign ones, every definition is
regular, no name has two strong definitions, and each of its rows of a
name our units also define is strong while every row of ours of that
name is weak (the foreign symbols exclude the names our units define
strongly, `strongOurs`, and `weakTies` refuses a weak foreign row of a
name our units define weakly). -/
theorem dupLabelsKept_ours_fc {ours : List Component} {fc : Component}
    (hof : ∀ c ∈ ours, c.foreign = false) (hreg : AllRegular (ours ++ [fc]))
    (h1 : ∀ n, ((defsOf (ours ++ [fc]) n).filter (!·.2.weak)).length ≤ 1)
    (hfc : ∀ d ∈ fc.defs, ∀ c ∈ ours, ∀ e ∈ c.defs, e.name = d.name → e.weak = true ∧ d.weak = false) :
    DupLabelsKept (ours ++ [fc]) := by
  intro i c hc hf l _ hdef
  -- The foreign component is the last.
  have hi : i = ours.length := by
    by_cases hlt : i < ours.length
    · rw [List.getElem?_append_left hlt] at hc
      have := hof c (List.mem_of_getElem? hc)
      rw [this] at hf; cases hf
    · rw [List.getElem?_append_right (by omega)] at hc
      have : i - ours.length < 1 := by
        have := (List.getElem?_eq_some_iff.mp hc).1; simpa using this
      omega
  subst hi
  have hcf : c = fc := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hc; simpa using hc.symm
  subst hcf
  obtain ⟨d0, hd0, hd0n⟩ := List.any_eq_true.mp hdef
  simp only [Bool.and_eq_true, beq_iff_eq] at hd0n
  have hmem0 : (ours.length, d0) ∈ defsOf (ours ++ [c]) l := mem_defsOf hc hd0 hd0n.1
  obtain ⟨hw1, hres⟩ := resolution_winner hreg l (h1 l)
  unfold keepsLabel
  rw [hres]
  cases hw : winningDef (ours ++ [c]) l with
  | none =>
    have hn : (winner (ours ++ [c]) l).isNone = true := by rw [← hw1, hw]; rfl
    rw [winner_isNone] at hn
    exact absurd (List.isEmpty_iff.mp hn) (List.ne_nil_of_mem hmem0)
  | some y =>
    rw [hw] at hw1
    obtain ⟨hy, hweak⟩ := winner_spec hw1.symm
    simp only [Option.map_some, beq_iff_eq]
    obtain ⟨c', hc', hyd, hyn⟩ := defsOf_mem hy
    have hb := (List.getElem?_eq_some_iff.mp hc').1
    simp only [List.length_append, List.length_singleton] at hb
    rcases Nat.lt_or_ge y.1.comp ours.length with hlt | hge
    · exfalso
      rw [List.getElem?_append_left hlt] at hc'
      obtain ⟨hyw, hd0w⟩ := hfc d0 hd0 c' (List.mem_of_getElem? hc') y.2 hyd (by rw [hyn, hd0n.1])
      have := hweak hyw _ hmem0
      rw [hd0w] at this; cases this
    · omega

/-! ## The model's components -/

/-- A successful model's components: our placed units (nonforeign, no
RELRO range, our units' definitions) and one foreign component, whose
definitions are regular and, for a name a unit of ours also defines,
strong while ours are weak (`fsyms` excludes `strongOurs`; `weakTies`
refuses a weak foreign row of a name of `weakOurs`). -/
theorem model_parts {f : Elf.File} {R : RawImage} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {L : Linked} (h : model f R units foreign envRet = .ok ([], L)) :
    ∃ ours fc, units.mapM (place f.sections f.definedSymbols) = .ok ours ∧ fc.foreign = true ∧
      link (ours ++ [fc]) envRet = .ok L ∧
      (∀ d ∈ fc.defs, d.form = .regular) ∧
      (∀ d ∈ fc.defs, ∀ u ∈ units, ∀ e ∈ u.defs, e.name = d.name → e.weak = true ∧ d.weak = false) := by
  unfold model modelWith at h
  cases hu : units.mapM (place f.sections f.definedSymbols) with
  | error e => simp [hu, bind, Except.bind, Except.mapError] at h
  | ok ours =>
    simp only [hu, bind, Except.bind, Except.mapError, pure, Except.pure] at h
    revert h
    split
    · split
      · rename_i hl
        intro h
        have h' := Prod.mk.inj (Except.ok.inj h)
        obtain ⟨hps, hL⟩ := h'
        subst hL
        refine ⟨ours, _, rfl, rfl, hl, fun d hd => ?_, fun d hd u hu' e he hn => ?_⟩
        · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hd; rfl
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
          simp only [List.append_eq_nil_iff] at hps
          have hsf := (List.mem_filter.mp hs).2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsf
          have hstrong := hsf.1.2
          have hwt := hps.1.1.1.2
          have hen : e.name = s.name := hn
          have hew : e.weak = true := by
            cases hw : e.weak
            · exfalso
              have : (units.flatMap fun u => (u.defs.filter (!·.weak)).map (·.name)).contains s.name = true := by
                simp only [List.contains_iff_mem, List.mem_flatMap, List.mem_map, List.mem_filter]
                exact ⟨u, hu', e, ⟨he, by simp [hw]⟩, hen⟩
              rw [this] at hstrong; cases hstrong
            · rfl
          refine ⟨hew, ?_⟩
          show s.weak = false
          cases hsw : s.weak
          · rfl
          · exfalso
            unfold weakTies at hwt
            rw [List.map_eq_nil_iff] at hwt
            have hm : s.name ∈ ((_ : List RawSym).filter fun s => s.weak &&
                (units.flatMap fun u => (u.defs.filter (·.weak)).map (·.name)).contains s.name).map (·.name) :=
              List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by
                simp only [hsw, Bool.true_and, List.contains_iff_mem, List.mem_flatMap, List.mem_map, List.mem_filter]
                exact ⟨u, hu', e, ⟨he, hew⟩, hen⟩⟩, rfl⟩
            rw [← List.mem_eraseDups, hwt] at hm
            cases hm
      · intro h; cases h
    · intro h; cases h

/-- A placed unit is nonforeign, has no RELRO range, and keeps the unit's
definitions. -/
theorem place_ok {secs : List Elf.Section} {syms : List Elf.Symbol} {u : CompiledUnit} {c : Component}
    (h : place secs syms u = .ok c) : c.foreign = false ∧ c.relro = [] ∧ c.defs = u.defs := by
  unfold place at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem mapM_place_mem {secs : List Elf.Section} {syms : List Elf.Symbol} :
    ∀ {units : List CompiledUnit} {ours : List Component}, units.mapM (place secs syms) = .ok ours →
      ∀ c ∈ ours, ∃ u ∈ units, place secs syms u = .ok c
  | [], ours, h, c, hc => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; cases hc
  | u :: us, ours, h, c, hc => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i c₀ hc₀
      split at h
      · cases h
      · rename_i cs hcs
        cases h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨u, List.mem_cons_self .., hc₀⟩
        · obtain ⟨u', hu', hp⟩ := mapM_place_mem hcs c hc
          exact ⟨u', List.mem_cons_of_mem _ hu', hp⟩

/-- `link`'s success: no name has two strong definitions. -/
theorem link_oneStrong {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) (n : Label) : ((defsOf cs n).filter (!·.2.weak)).length ≤ 1 := by
  rw [link_eqP] at h
  split at h
  case isFalse => cases h
  rename_i hE
  have hE' : linkErrsP cs envRet prof = [] := List.isEmpty_iff.mp hE
  simp only [linkErrsP, List.append_eq_nil_iff] at hE'
  have hmulti := hE'.1.1.1.1.1.1
  by_cases hd : defsOf cs n = []
  · rw [hd]; simp
  · have hn := defsOf_names hd
    have := (List.filterMap_eq_nil_iff.mp hmulti) n hn
    revert this; split <;> simp_all

/-! ## The witness -/

/-- **An accepted opaque verdict carries a `linkWith []` witness**
(docs/design/COMMON-EVIDENCE.md, section 5.1): beside today's `link`
witness of `checkFile_nil`, `Link.linkWith [] (ours ++ [fc]) envRet`
succeeds with the same pieces, boundary, symbols, volatile table, kept
RELRO ranges, profile and return label, no common piece or split tail,
the resolution of each name at its winning row (`winningDef`), and the
same `ImageFacts`, transported. -/
theorem checkFile_nil_linkWith {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} (h : checkFile b listing units foreign envRet start iface protos = []) :
    ∃ f R L ours fc L', Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      model f R units foreign envRet = .ok ([], L) ∧
      units.mapM (place f.sections f.definedSymbols) = .ok ours ∧ fc.foreign = true ∧
      link (ours ++ [fc]) envRet = .ok L ∧
      linkWith [] (ours ++ [fc]) envRet = .ok L' ∧
      L'.pieces = L.pieces ∧ L'.externs = L.externs ∧ L'.exported = L.exported ∧
      L'.symbols = L.symbols ∧ L'.vols = L.vols ∧ L'.relro = L.relro ∧ L'.profile = L.profile ∧
      L'.envRet = L.envRet ∧ L'.commonPieces = [] ∧ L'.commonTails = [] ∧
      (∀ n, L'.resolution n = (winningDef (ours ++ [fc]) n).map (fun y => .regular y.1)) ∧
      ImageFacts f R L listing start iface protos foreign units ∧
      ImageFacts f R L' listing start iface protos foreign units := by
  obtain ⟨f, R, L, hp, hr, hm, -, hF, hreg⟩ := checkFile_nil_facts h
  obtain ⟨ours, fc, hu, hfcf, hl, hfreg, hfc⟩ := model_parts hm
  have hours := mapM_place_mem hu
  have hof : ∀ c ∈ ours, c.foreign = false := fun c hc => by
    obtain ⟨u, -, hpl⟩ := hours c hc; exact (place_ok hpl).1
  have hro : ∀ c ∈ ours ++ [fc], c.foreign = false → c.relro = [] := by
    intro c hc hcf
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u, -, hpl⟩ := hours c hc; exact (place_ok hpl).2.1
    · rw [List.mem_singleton.mp hc, hfcf] at hcf; cases hcf
  have hone : ((ours ++ [fc]).filter (·.foreign)).length ≤ 1 := by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun c hc => by simp [hof c hc])]
    simp only [List.nil_append, List.filter_cons, List.filter_nil]
    split <;> simp
  have hallreg : AllRegular (ours ++ [fc]) := by
    intro c hc d hd
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u, hu', hpl⟩ := hours c hc
      rw [(place_ok hpl).2.2] at hd
      exact hreg u hu' d hd
    · rw [List.mem_singleton.mp hc] at hd; exact hfreg d hd
  have hlab : DupLabelsKept (ours ++ [fc]) := by
    refine dupLabelsKept_ours_fc hof hallreg (link_oneStrong hl) fun d hd c hc e he hn => ?_
    obtain ⟨u, hu', hpl⟩ := hours c hc
    rw [(place_ok hpl).2.2] at he
    exact hfc d hd u hu' e he hn
  obtain ⟨L', hok, hpc, hex, hxp, hsy, hvo, hpr, hen, hgot, hfix, -, -, hcp, hct, -, -, -, hnames⟩ :=
    linkWith_nil_of_link hl hallreg hlab
  obtain ⟨L'', hok', hrel⟩ := linkWith_nil_of_link_relro hl hallreg hlab (relroApart_of_one_foreign hro hone)
  rw [hok] at hok'
  cases hok'
  have hstrip : stripLinked L = stripLinked L' := by
    simp only [stripLinked, Linked.mk.injEq, and_true]
    have hlt : L.commonTails = [] := by unfold link at hl; obtain ⟨-, rfl⟩ := ite_ok hl; rfl
    exact ⟨hpc.symm, hex.symm, hxp.symm, hen.symm, hsy.symm, hvo.symm, hrel.symm, hpr.symm, trivial, trivial, trivial,
      hlt.trans hct.symm, hgot.symm, hfix.symm⟩
  refine ⟨f, R, L, ours, fc, L', hp, hr, hm, hu, hfcf, hl, hok, hpc, hex, hxp, hsy, hvo, hrel, hpr, hen, hcp, hct,
    fun n => (hnames n).2.1, hF, hF.of_strip hstrip fun n s a hres => ?_⟩
  rw [(hnames n).2.1] at hres
  cases hw : winningDef (ours ++ [fc]) n <;> rw [hw] at hres <;> cases hres

end VerifiedCC.Target.ImageOpaque
