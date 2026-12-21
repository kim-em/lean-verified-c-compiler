/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Handoff
import VerifiedCC.Target.ImageCommonsFacts

/-!
# The handoff for a link with commons of ours (issue #1167)

`Main.Handoff.linkedFrom_of_check` turns the opaque check's accepted
verdict into `Main.LinkedFrom`. This file does the same for the common
check, `ImageCommons.checkFileCommons`, which the driver runs on a link to
which a unit of ours contributes a common symbol (docs/TRUST.md, *Links
with common symbols of ours*): `linkedFrom_of_checkCommons`.

The chain is `checkFileCommons_nil` (the model's link is the trusted
`Link.linkWith` of the common bases and `ours ++ foreign`, with the image
facts of that link), then `ImageCommonsFacts`'s two facts of the model
(its foreign components are foreign; no placed section of our units
misses its alignment, `alignErrors`), then
`Handoff.linkedFrom_of_components`.

It states the link addresses only. The opaque path's half at a load bias
(`PieTransfer.checkFile_nil_at`) has no counterpart for the common check
yet: issue #1179.
-/

namespace VerifiedCC.Main.Handoff

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.ImageCheck VerifiedCC.Target.LinkCheck
open VerifiedCC.Backend.X64 (Object)

/-- The checker's units of `objs` named by `names` are those named by
`names`' first `objs.length` entries: `unitsOf` pairs them in order and
drops a surplus name. -/
theorem unitsOf_take (names : List String) (objs : List Object) :
    unitsOf names objs = unitsOf (names.take objs.length) objs := by
  unfold unitsOf
  congr 1
  induction objs generalizing names with
  | nil => simp
  | cons o objs ih =>
    cases names with
    | nil => simp
    | cons n names => simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons, ← ih]

/-- **The checker's placement as `LinkedFrom`, with any foreign
components**: `linkedFrom_of_placed` with the foreign components `fcs`
for its one foreign component, and at least as many names as objects
(`unitsOf` drops a surplus name). -/
theorem linkedFrom_of_placedWith
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : objs.length ≤ names.length)
    {secs : List Elf.Section} {syms : List Elf.Symbol} {ours : List Component}
    (hu : (unitsOf names objs).mapM (place secs syms) = .ok ours)
    (hal : alignErrors (placements (unitsOf names objs) ours) = [])
    {fcs : List Component} (hfc : ∀ c ∈ fcs, c.foreign = true) {commons : List (Label × Nat)} {envRet : Label}
    {prof : Profile} {L : Linked} (hl : linkWith commons (ours ++ fcs) envRet prof = .ok L) :
    Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) commons fcs envRet L prof := by
  rw [unitsOf_take names objs] at hu hal
  have hn' : (names.take objs.length).length = objs.length := by simp; omega
  obtain ⟨hlo, -⟩ := mapM_getElem hobjs
  obtain ⟨hlu, hpu⟩ := mapM_getElem hu
  have hcl : (unitsOf (names.take objs.length) objs).length = objs.length := by simp [unitsOf, hn']
  have hplace : ∀ (i : Nat) (h1 : i < ours.length) (h2 : i < objs.length),
      place secs syms (unitOf ((names.take objs.length)[i]'(by omega)) objs[i]) = .ok ours[i] := by
    intro i h1 h2
    have := hpu i (by omega) h1
    simpa [unitsOf] using this
  exact linkedFrom_of_components hobjs hn' (by omega)
    (fun i h1 h2 => place_component (hplace i h1 h2))
    (fun i h1 h2 => (place_unitOf (hplace i h1 h2)).2.1)
    (fun x hx => by simpa using LinkCheck.filterMap_nil hal x hx) hfc hl

/-- **A passing common check as `LinkedFrom`, at the link addresses**
(issue #1167): when `compileObj` gives the objects `objs` for `units`, and
`names` has at least one name per object, a passing `checkFileCommons` of
the checker's units of them (`unitsOf names objs`), with any input
witness `w` and replayed objects `uobjs`, gives everything
`ImageCommons.checkFileCommons_nil` does, for the one model `M` the check
accepted (`modelCommons … = .ok ([], M)`, at the check's focus
`focusOf (unitsOf names objs) uobjs (canonWitness w)`, which `gather` and
the common evidence and witness facts are also at): the file `f`, its view `R`, the
components the check placed (`ours`, `M.ours`), the model's foreign
components (`foreign`, `M.foreign`: the evidence components and the
opaque one), its common bases (`commons`, `M.commons`) and its link `L`
(`M.L`), the trusted `Link.linkWith` of `commons` and `ours ++ foreign`;
the gathered evidence `g`; the image facts, the common evidence and the
dynamic facts of that `L`; the witness's consistency and the intake. And
of the same `L`: every component of `foreign` is foreign, and `L` is a
`Main.LinkedFrom compileObj` link of `units` at the placed bases, with
those common bases and foreign components, of the default profile `.exe`,
as `linkedFrom_of_check`'s. Unlike `linkedFrom_of_check`, it gives no
`LinkedFrom` witness at a load bias: the image facts it keeps
(`ImageFacts.commonAlign` among them) are of the link addresses, and the
rebased witness is issue #1179's. -/
theorem linkedFrom_of_checkCommons {b : ByteArray} {listing : String}
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : objs.length ≤ names.length)
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (h : ImageCommons.checkFileCommons b listing (unitsOf names objs) contracts envRet start iface protos w uobjs =
      []) :
    ∃ f R ours foreign commons L g M, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      (unitsOf names objs).mapM (place f.sections f.definedSymbols) = .ok ours ∧
      linkWith commons (ours ++ foreign) envRet = .ok L ∧
      ImageCommons.gather f (unitsOf names objs)
          (Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name)))
          (ImageCommons.focusOf (unitsOf names objs) uobjs (ImageCommons.canonWitness w)) uobjs = .ok g ∧
      ImageCommons.modelCommons f R (unitsOf names objs) contracts envRet
          (ImageCommons.focusOf (unitsOf names objs) uobjs (ImageCommons.canonWitness w)) g = .ok ([], M) ∧
      M.ours = ours ∧ M.foreign = foreign ∧ M.commons = commons ∧ M.L = L ∧
      ImageFacts f R L listing start iface protos contracts (unitsOf names objs) ∧
      ImageCommons.CommonEvidence (unitsOf names objs) uobjs f R
          (ImageCommons.focusOf (unitsOf names objs) uobjs (ImageCommons.canonWitness w)) g L ∧
      ImageCommons.DynamicFacts f (unitsOf names objs) L ∧
      ImageCommons.WitnessValid (unitsOf names objs) uobjs
          (ImageCommons.focusOf (unitsOf names objs) uobjs (ImageCommons.canonWitness w)) ∧
      ImageCommons.preStage f (unitsOf names objs) (ImageCommons.canonWitness w) uobjs = .ok () ∧
      (∀ c ∈ foreign, c.foreign = true) ∧
      Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) commons foreign envRet L := by
  obtain ⟨f, R, ours, foreign, commons, L, g, M, hp, hr, hu, hl, hg, hm, hmo, hmf, hmc, hmL, hF, hE, hD, hW, hpre⟩ :=
    ImageCommons.checkFileCommons_nil h
  have hfc : ∀ c ∈ foreign, c.foreign = true := hmf ▸ ImageCommons.modelCommons_foreign hm
  have hal : alignErrors (placements (unitsOf names objs) ours) = [] :=
    hmo ▸ ImageCommons.modelCommons_alignErrors hm
  exact ⟨f, R, ours, foreign, commons, L, g, M, hp, hr, hu, hl, hg, hm, hmo, hmf, hmc, hmL, hF, hE, hD, hW, hpre,
    hfc, linkedFrom_of_placedWith hobjs hn hu hal hfc hl⟩

end VerifiedCC.Main.Handoff
