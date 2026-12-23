/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Link
import VerifiedCC.Target.PieTransfer.Data
import VerifiedCC.Target.PieTransfer.Code
import VerifiedCC.Target.PieTransfer.Commons

/-!
# The linked-image check of a PIE or a shared object, at every load bias (milestone 6)

docs/design/CODE-MODELS.md, sections 5 and 10. The check (`ImageCheck.checkFile`)
reads a position-independent executable, or a shared object, at its link
addresses. The kernel loads a PIE, and `ld.so` a shared object, at a
bias `β` of its choosing (`Elf.File.BiasOk`: a multiple of
`Elf.File.biasAlign`, a shared object's page). In the state after
relocation, our pieces hold what `Elf.dataByteAt` and `Elf.codeByteAt`
give at that bias, before any initialiser of this load runs; `AtBias` states nothing
of a foreign byte's value (trusted, with the pre-start premises,
docs/TRUST.md, *Position-independent executables* and *Shared
objects*), and the linked
program the theorems are about is the model placed at its run-time
addresses: every piece moved by `β` (`Linked.rebase`).
`checkFile_nil_at` proves that a passing check of a PIE or a shared
object gives, at every bias `BiasOk` admits, the facts `AtBias` lists, the conclusions of `checkFile_nil`
about the program at its addresses, moved by the bias:
the link of the moved components, the well-formedness and initial data
of `Link.LinkLoaded`, the code bytes, the unmapped code, the segments'
permissions over the code and the `.rodata` hull (`segRo`; not the
`PT_GNU_RELRO` ranges, which a loadable segment may initially map
writable; `link` moves them with the
pieces, `Linked.rebase`, and that the loader protects them is the
trusted loader fact, docs/TRUST.md), the boundary's
addresses, the exports' fetches, the entry point (of an executable: a
shared object's is not a startup address), the pieces above 0,
the alignment of our sections, and the fit of the foreign definitions.
Not restated at the bias are the checker's own results at the link
addresses (`check L R = []`, `imageProblems … = []` and the like, which
`checkFile_nil` turns into the facts above) and the foreign contracts
agreeing with the supplied prototypes (both argument counts and the
result's class), which does not depend on the placement and is `checkFile_nil`'s (#169's seventh review).
An `ET_EXEC` file is loaded at its link addresses: `checkFile_nil`.

The four rules of a PIE (`ImageCheck.pieProblems`) carry it: our code's
relocations are PC-relative (rule 1, `Code.codeDirOk_at`), so its
encodings do not move; every address word of ours is exactly one bias
relocation of its link-time value, and no other relocation field is in
our pieces (rule 2, `Data.initMem_at`), so our data at `β` is the
model's at `β`; the bias is a multiple of every alignment that matters
(rule 3); and every piece ends inside the loadable segments (rule 4), so
the moved program stays below `2 ^ 47` (`Rebase.Fits`).

Nothing here is trusted: `Linked.rebase`, `RawImage.shift` and the
lemmas are proved facts about the trusted definitions.
-/

namespace VerifiedCC.Target.PieTransfer

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck

/-- **What a passing check's image facts give at the bias `β`**, but the
link (see the module documentation): `checkFile_nil`'s conclusions about
the program at its addresses (not the checker's results, nor the
placement-independent arity agreement), for the model moved by `β`
(`Linked.rebase`) and the reader's view of the file moved by `β`
(`Elf.dataByteAt`, `Elf.codeByteAt`), other than which link the moved
model is: `AtBias` adds the common-free check's (`link`), the common
check's handoff the link with commons
(`Main.Handoff.linkedFrom_of_checkCommons_at`). That our pieces' loaded
bytes are this view's is trusted (docs/TRUST.md). The entry point's facts
are an executable's (`f.isShared = false`), as in `checkFile_nil`. -/
structure AtBiasImage (f : Elf.File) (R : RawImage) (L : Linked) (units : List CompiledUnit) (ours : List Component)
    (start : Option Label) (iface : Option Open.Iface) (β : Nat) : Prop where
  wf : (L.rebase β).wfErrors = []
  init : InitMem (L.rebase β) (Elf.dataByteAt R f.biasRelocs β)
  codeUnmapped : ∀ a, ((L.rebase β).hull .text).1 ≤ a → a < ((L.rebase β).hull .text).2 →
    Elf.dataByteAt R f.biasRelocs β a = none
  code : ∀ p ∈ (L.rebase β).pieces, p.foreign = false → p.kind = .text → ∀ x ∈ p.withAddrs,
    codeDirOk (L.rebase β) (R.shift β) x.1 x.2 = true
  codeByte : ∀ a, (R.shift β).codeByte a = Elf.codeByteAt R β a
  segCode : ∀ g ∈ f.loads, (g.exec = false ∨ g.write = true) → ∀ a, ((L.rebase β).hull .text).1 ≤ a →
    a < ((L.rebase β).hull .text).2 → ¬ (g.pages.1 + β ≤ a ∧ a < g.pages.2 + β)
  segRo : ∀ g ∈ f.loads, (g.write = true ∨ g.exec = true) → ∀ a, ((L.rebase β).hull .rodata).1 ≤ a →
    a < ((L.rebase β).hull .rodata).2 → ¬ (g.pages.1 + β ≤ a ∧ a < g.pages.2 + β)
  boundary : ∀ st, BoundaryAddrs ((L.rebase β).toImage st) (R.shift β)
  exports : ∀ st g, ((L.rebase β).toImage st).exported g →
    ∃ pc, ((L.rebase β).toImage st).addr g = some pc ∧ Fetch ((L.rebase β).toImage st) pc
  entry : f.isShared = false → (Elf.codeByteAt R β (f.header.entry + β)).isSome ∧
    (∀ p ∈ (L.rebase β).pieces, p.foreign = false → ¬ (p.base ≤ f.header.entry + β ∧ f.header.entry + β < p.hi)) ∧
    (∀ l, start = some l → ∃ s ∈ f.definedSymbols, s.name = l ∧ s.isGlobal = true ∧ s.value + β = f.header.entry + β)
  pieces : ∀ p ∈ (L.rebase β).pieces, 0 < p.base
  aligned : ∀ x ∈ placements units (ours.map (·.rebase β)), x.2 % x.1 = 0
  fits : ∀ F, iface = some F → Open.objsFit (L.rebase β) F = true ∧ Open.declsFit (L.rebase β) F = true

/-- **What a passing check gives at the bias `β`** (see the module
documentation): the facts `AtBiasImage` lists (the same fields, by the
same names: `AtBias.toImage`), and the moved model is the link of the
moved components (`link`). -/
structure AtBias (f : Elf.File) (R : RawImage) (L : Linked) (units : List CompiledUnit) (ours : List Component)
    (fc : Component) (envRet : Label) (start : Option Label) (iface : Option Open.Iface) (β : Nat) : Prop where
  link : Link.link ((ours ++ [fc]).map (·.rebase β)) envRet = .ok (L.rebase β)
  wf : (L.rebase β).wfErrors = []
  init : InitMem (L.rebase β) (Elf.dataByteAt R f.biasRelocs β)
  codeUnmapped : ∀ a, ((L.rebase β).hull .text).1 ≤ a → a < ((L.rebase β).hull .text).2 →
    Elf.dataByteAt R f.biasRelocs β a = none
  code : ∀ p ∈ (L.rebase β).pieces, p.foreign = false → p.kind = .text → ∀ x ∈ p.withAddrs,
    codeDirOk (L.rebase β) (R.shift β) x.1 x.2 = true
  codeByte : ∀ a, (R.shift β).codeByte a = Elf.codeByteAt R β a
  segCode : ∀ g ∈ f.loads, (g.exec = false ∨ g.write = true) → ∀ a, ((L.rebase β).hull .text).1 ≤ a →
    a < ((L.rebase β).hull .text).2 → ¬ (g.pages.1 + β ≤ a ∧ a < g.pages.2 + β)
  segRo : ∀ g ∈ f.loads, (g.write = true ∨ g.exec = true) → ∀ a, ((L.rebase β).hull .rodata).1 ≤ a →
    a < ((L.rebase β).hull .rodata).2 → ¬ (g.pages.1 + β ≤ a ∧ a < g.pages.2 + β)
  boundary : ∀ st, BoundaryAddrs ((L.rebase β).toImage st) (R.shift β)
  exports : ∀ st g, ((L.rebase β).toImage st).exported g →
    ∃ pc, ((L.rebase β).toImage st).addr g = some pc ∧ Fetch ((L.rebase β).toImage st) pc
  entry : f.isShared = false → (Elf.codeByteAt R β (f.header.entry + β)).isSome ∧
    (∀ p ∈ (L.rebase β).pieces, p.foreign = false → ¬ (p.base ≤ f.header.entry + β ∧ f.header.entry + β < p.hi)) ∧
    (∀ l, start = some l → ∃ s ∈ f.definedSymbols, s.name = l ∧ s.isGlobal = true ∧ s.value + β = f.header.entry + β)
  pieces : ∀ p ∈ (L.rebase β).pieces, 0 < p.base
  aligned : ∀ x ∈ placements units (ours.map (·.rebase β)), x.2 % x.1 = 0
  fits : ∀ F, iface = some F → Open.objsFit (L.rebase β) F = true ∧ Open.declsFit (L.rebase β) F = true

/-- `AtBias` without its link. -/
theorem AtBias.toImage {f : Elf.File} {R : RawImage} {L : Linked} {units : List CompiledUnit}
    {ours : List Component} {fc : Component} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {β : Nat} (A : AtBias f R L units ours fc envRet start iface β) : AtBiasImage f R L units ours start iface β :=
  ⟨A.wf, A.init, A.codeUnmapped, A.code, A.codeByte, A.segCode, A.segRo, A.boundary, A.exports, A.entry, A.pieces,
    A.aligned, A.fits⟩

/-- `AtBiasImage` with the link of the moved components. -/
theorem AtBiasImage.withLink {f : Elf.File} {R : RawImage} {L : Linked} {units : List CompiledUnit}
    {ours : List Component} {fc : Component} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {β : Nat} (A : AtBiasImage f R L units ours start iface β)
    (h : Link.link ((ours ++ [fc]).map (·.rebase β)) envRet = .ok (L.rebase β)) :
    AtBias f R L units ours fc envRet start iface β :=
  ⟨h, A.wf, A.init, A.codeUnmapped, A.code, A.codeByte, A.segCode, A.segRo, A.boundary, A.exports, A.entry,
    A.pieces, A.aligned, A.fits⟩

/-! ## The rules of a PIE, unpacked -/

theorem pieProblems_nil {f : Elf.File} {L : Linked} {units : List CompiledUnit} {iface : Option Open.Iface}
    (hp : f.isPie = true) (h : pieProblems f L units iface = []) :
    absCodeProblems L = [] ∧ relativeProblems f L = [] ∧ biasAlignProblems f units iface = [] ∧
      beyondLoadsProblems f L = [] := by
  simp only [pieProblems, hp, ite_true, List.append_eq_nil_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Rule 4 and the bias rule: the moved program ends by `2 ^ 47`. -/
theorem fits_of {f : Elf.File} {L : Linked} {β : Nat} (h : beyondLoadsProblems f L = [])
    (hb : ∀ g ∈ f.loads, g.pages.2 + β ≤ 2 ^ 47) : Rebase.Fits β L := by
  intro p hp
  have := filterMap_nil h p hp
  obtain ⟨g, hg, hle⟩ := List.any_eq_true.mp this
  have := hb g hg
  simp only [decide_eq_true_eq] at hle
  omega

/-- Rule 3, for our units' pieces: each alignment divides `biasAlign`. -/
theorem biasAlign_units {f : Elf.File} {units : List CompiledUnit} {iface : Option Open.Iface}
    (h : biasAlignProblems f units iface = []) :
    ∀ u ∈ units, ∀ p ∈ u.pieces, p.align ∣ f.biasAlign := by
  simp only [biasAlignProblems, List.append_eq_nil_iff] at h
  intro u hu p hp
  have h1 := List.flatMap_eq_nil_iff.mp h.1.1 u hu
  have := filterMap_nil h1 p hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact Nat.dvd_of_mod_eq_zero this.2

/-- Rule 3, for the foreign objects the interface declares. -/
theorem biasAlign_iface {f : Elf.File} {units : List CompiledUnit} {F : Open.Iface}
    (h : biasAlignProblems f units (some F) = []) :
    (∀ x ∈ F.objs, x.2.2 ∣ f.biasAlign) ∧ ∀ x ∈ F.objAligns, x.2 ∣ f.biasAlign := by
  simp only [biasAlignProblems, List.append_eq_nil_iff] at h
  have h2 := h.1.2
  have key : ∀ x ∈ F.objs.map (fun (x : Label × Nat × Nat) => (x.1, x.2.2)) ++
      F.objAligns, x.2 ∣ f.biasAlign := by
    intro x hx
    have := filterMap_nil h2 x hx
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    exact Nat.dvd_of_mod_eq_zero this.2
  exact ⟨fun x hx => key (x.1, x.2.2) (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)),
    fun x hx => key x (List.mem_append_right _ hx)⟩

/-- Rule 3, for the winning common alignments of a link with commons. -/
theorem biasAlign_commons {f : Elf.File} {units : List CompiledUnit} {iface : Option Open.Iface}
    {ca : List (Label × Nat)} (h : biasAlignProblems f units iface ca = []) :
    ∀ x ∈ ca, x.2 ∣ f.biasAlign := by
  simp only [biasAlignProblems, List.append_eq_nil_iff] at h
  intro x hx
  have := filterMap_nil h.2 x hx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact Nat.dvd_of_mod_eq_zero this.2

/-- The bias is a multiple of `biasAlign`, so of every alignment rule 3 admits. -/
theorem dvd_bias {f : Elf.File} {β al : Nat} (hβ : β % f.biasAlign = 0) (h : al ∣ f.biasAlign) : al ∣ β :=
  Nat.dvd_trans h (Nat.dvd_of_mod_eq_zero hβ)

/-- A PIE's `biasAlign` is its `loadAlign` (`BiasOk` asks `biasAlign`). -/
theorem biasAlign_pie {f : Elf.File} (h : f.isShared = false) : f.biasAlign = f.loadAlign := by
  simp [Elf.File.biasAlign, h]

/-! ## The alignment of our pieces at link time -/

theorem model_alignErrors {f : Elf.File} {R : RawImage} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {L : Linked} (h : model f R units foreign envRet = .ok ([], L)) {ours : List Component}
    (hu : units.mapM (place f.sections f.definedSymbols) = .ok ours) :
    alignErrors (placements units ours) = [] := by
  unfold model modelWith at h
  simp only [hu, bind, Except.bind, Except.mapError, pure, Except.pure] at h
  revert h
  split
  · split
    · intro h
      have h' := (Prod.mk.inj (Except.ok.inj h)).1
      simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h'
      exact h'.1.2
    · intro h; cases h
  · intro h; cases h

theorem mem_placements {units : List CompiledUnit} {ours : List Component} {x : Nat × Nat}
    (hx : x ∈ placements units ours) : ∃ u ∈ units, ∃ p ∈ u.pieces, x.1 = p.align := by
  simp only [placements, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨u, c⟩, huc, ⟨p, q⟩, hpq, rfl⟩ := hx
  exact ⟨u, (List.of_mem_zip huc).1, p, (List.of_mem_zip hpq).1, rfl⟩

/-! ## The transfer -/

/-- **Image facts of a PIE or a shared object hold at every load bias**:
`ImageFacts` of a model `L` of an `isPie` file `f`, with the placement
`ours` of the units aligned at the link addresses (`alignErrors`), give,
at every bias `β` that `Elf.File.BiasOk` admits, the moved pieces' bound
(`Rebase.Fits β L`, which `Rebase.link_rebase` and
`Rebase.linkWith_rebase` take) and `AtBiasImage`. The
common-free check (`checkFile_nil_at`) and the common check
(`Main.Handoff.linkedFrom_of_checkCommons_at`) both read their image
facts here. -/
theorem atBiasImage_of_facts {f : Elf.File} {R : RawImage} {L : Linked} {listing : String}
    {start : Option Label} {iface : Option Open.Iface} {protos contracts : List ForeignFn}
    {units : List CompiledUnit} {ours : List Component}
    (hF : ImageFacts f R L listing start iface protos contracts units)
    (hal0 : alignErrors (placements units ours) = []) (hpi : f.isPie = true) {β : Nat} (hβ : f.BiasOk β) :
    Rebase.Fits β L ∧ AtBiasImage f R L units ours start iface β := by
  simp only [Elf.File.BiasOk, hpi, ite_true] at hβ
  obtain ⟨hβa, hβl⟩ := hβ
  obtain ⟨habs, hrel, hal, hbl⟩ := pieProblems_nil hpi hF.pie
  have hwf := hF.wf
  have hfits := fits_of hbl hβl
  have hcode := check_code L R hF.check
  refine ⟨hfits,
    { wf := Rebase.wf_rebase hwf hfits
      init := initMem_at hwf hfits hF.initMem hrel
      codeUnmapped := codeUnmapped_at hF.codeUnmapped
      code := ?_
      codeByte := Code.codeByte_shift R β
      segCode := ?_
      segRo := ?_
      boundary := Code.boundary_at hwf hfits hF.boundary
      exports := Code.exports_at hwf hfits hF.exported
      entry := ?_
      pieces := ?_
      aligned := ?_
      fits := ?_ }⟩
  · intro p hp' hpf hpk x hx'
    simp only [Rebase.linked_pieces, List.mem_map] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    rw [Rebase.piece_withAddrs, List.mem_map] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact Code.codeDirOk_at hwf hfits habs q hq hpf hpk y hy (hcode q hq hpf hpk y hy)
  · intro g hg hgp a h1 h2 ⟨h3, h4⟩
    rw [Rebase.hull] at h1 h2
    by_cases hk : L.ofKind .text = []
    · simp only [hk, ite_true] at h1 h2; omega
    · simp only [hk, ite_false] at h1 h2
      exact hF.segCode g hg hgp (a - β) (by omega) (by omega) ⟨by omega, by omega⟩
  · intro g hg hgp a h1 h2 ⟨h3, h4⟩
    rw [Rebase.hull] at h1 h2
    by_cases hk : L.ofKind .rodata = []
    · simp only [hk, ite_true] at h1 h2; omega
    · simp only [hk, ite_false] at h1 h2
      exact hF.segRo g hg hgp (a - β) (by omega) (by omega) ⟨by omega, by omega⟩
  · intro hsf
    refine ⟨?_, ?_, ?_⟩
    · simp only [Elf.codeByteAt, show ¬ f.header.entry + β < β by omega, ite_false, Nat.add_sub_cancel]
      exact hF.entryExec hsf
    · intro p hp' hpf ⟨h1, h2⟩
      simp only [Rebase.linked_pieces, List.mem_map] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      simp only [Rebase.piece_base, Rebase.piece_hi] at h1 h2
      exact hF.entryOutside hsf q hq hpf ⟨by omega, by omega⟩
    · intro l hl'
      obtain ⟨s, hs, h1, h2, h3⟩ := hF.entryStart hsf l hl'
      exact ⟨s, hs, h1, h2, by omega⟩
  · intro p hp'
    simp only [Rebase.linked_pieces, List.mem_map] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    simp only [Rebase.piece_base]
    have := hF.piecesAbove q hq
    omega
  · intro x hx'
    rw [Rebase.placements_rebase, List.mem_map] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    have h0 := filterMap_nil hal0 y hy
    simp only [beq_iff_eq] at h0
    obtain ⟨u, huu, p, hpp, hal1⟩ := mem_placements hy
    have hd : y.1 ∣ β := dvd_bias hβa (hal1 ▸ biasAlign_units hal u huu p hpp)
    simp only
    rw [Nat.add_mod, h0, Nat.mod_eq_zero_of_dvd hd]
    simp
  · intro F hF'
    subst hF'
    obtain ⟨h1, h2⟩ := hF.ifaceFits F rfl
    obtain ⟨ha1, ha2⟩ := biasAlign_iface hal
    exact ⟨by rw [Rebase.objsFit_rebase]; exact h1,
      Rebase.declsFit_rebase hwf hfits (fun x hx => dvd_bias hβa (ha1 x hx)) (fun x hx => dvd_bias hβa (ha2 x hx)) h2⟩

/-- **A passing check of a PIE or a shared object holds at every load
bias** (see the module
documentation): the file, its loader view, the model and its components
are `checkFile_nil`'s, and at every bias `β` that `Elf.File.BiasOk`
admits (the kernel's for a PIE, `ld.so`'s for a shared object) the model
moved by `β` has the facts `AtBias` lists,
those `checkFile_nil` gives about the program at the link addresses, for
the image view at `β` (`Elf.dataByteAt`, `Elf.codeByteAt`) in the state
after relocation (`atBiasImage_of_facts`, and the link of the moved
components). -/
theorem checkFile_nil_at {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} (h : checkFile b listing units foreign envRet start iface protos = []) :
    ∃ f R L ours fc, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧ model f R units foreign envRet = .ok ([], L) ∧
      units.mapM (place f.sections f.definedSymbols) = .ok ours ∧ fc.foreign = true ∧
      link (ours ++ [fc]) envRet = .ok L ∧
      (f.isPie = true → ∀ β, f.BiasOk β → AtBias f R L units ours fc envRet start iface β) := by
  obtain ⟨f, R, L, hp, hr, hm, ⟨ours, fc, hu, hf, hl⟩, hF, -⟩ := checkFile_nil_facts h
  refine ⟨f, R, L, ours, fc, hp, hr, hm, hu, hf, hl, fun hpi β hβ => ?_⟩
  obtain ⟨hfits, A⟩ := atBiasImage_of_facts hF (model_alignErrors hm hu) hpi hβ
  exact A.withLink (Rebase.link_rebase hl hfits)

/-- The transfer's interface for a shared object: a passing check, `isPie`
and `BiasOk` alone give `AtBias` (no `isShared = false` premise). -/
example {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    (h : checkFile b listing units foreign envRet start iface = []) :
    ∃ f R L ours fc, Elf.parse b = .ok f ∧
      (f.isPie = true → ∀ β, f.BiasOk β → AtBias f R L units ours fc envRet start iface β) := by
  obtain ⟨f, R, L, ours, fc, hp, -, -, -, -, -, hat⟩ := checkFile_nil_at h
  exact ⟨f, R, L, ours, fc, hp, hat⟩

end VerifiedCC.Target.PieTransfer
