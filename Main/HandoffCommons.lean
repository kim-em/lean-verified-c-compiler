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
(its foreign components are foreign; its placements are aligned), then
`Handoff.linkedFrom_of_components`.

It states the link addresses only. The opaque path's half at a load bias
(`PieTransfer.checkFile_nil_at`) has no counterpart for the common check
yet: issue #1179.
-/

namespace VerifiedCC.Main.Handoff

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.ImageCheck VerifiedCC.Target.LinkCheck
open VerifiedCC.Backend.X64 (Object)

/-- **The checker's placement as `LinkedFrom`, with any foreign
components**: `linkedFrom_of_placed` with the foreign components `fcs`
for its one foreign component. -/
theorem linkedFrom_of_placedWith
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : names.length = objs.length)
    {secs : List Elf.Section} {syms : List Elf.Symbol} {ours : List Component}
    (hu : (unitsOf names objs).mapM (place secs syms) = .ok ours)
    (hal : alignErrors (placements (unitsOf names objs) ours) = [])
    {fcs : List Component} (hfc : ∀ c ∈ fcs, c.foreign = true) {commons : List (Label × Nat)} {envRet : Label}
    {prof : Profile} {L : Linked} (hl : linkWith commons (ours ++ fcs) envRet prof = .ok L) :
    Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) commons fcs envRet L prof := by
  obtain ⟨hlo, -⟩ := mapM_getElem hobjs
  obtain ⟨hlu, hpu⟩ := mapM_getElem hu
  have hcl : (unitsOf names objs).length = objs.length := by simp [unitsOf, hn]
  have hplace : ∀ (i : Nat) (h1 : i < ours.length) (h2 : i < objs.length),
      place secs syms (unitOf (names[i]'(by omega)) objs[i]) = .ok ours[i] := by
    intro i h1 h2
    have := hpu i (by omega) h1
    simpa [unitsOf] using this
  exact linkedFrom_of_components hobjs hn (by omega)
    (fun i h1 h2 => place_component (hplace i h1 h2))
    (fun i h1 h2 => (place_unitOf (hplace i h1 h2)).2.1)
    (fun x hx => by simpa using LinkCheck.filterMap_nil hal x hx) hfc hl

/-- **A passing common check as `LinkedFrom`, at the link addresses**
(issue #1167): a passing `checkFileCommons` of the objects `objs` that
`compileObj` gives for `units` (`unitsOf`, the checker's units of them),
with any input witness `w` and replayed objects `uobjs`, gives the file
and its view, the components the check placed (`ours`), the model's
foreign components (`foreign`: the evidence components and the opaque
one, each foreign), its common bases (`commons`) and its link `L`, the
trusted `Link.linkWith` of `commons` and `ours ++ foreign`, with the
image facts of `L`; and `L` is a `Main.LinkedFrom compileObj` link of
`units` at the placed bases, with those common bases and foreign
components. The witness is of the default profile `.exe`, as
`linkedFrom_of_check`'s. Unlike `linkedFrom_of_check`, it says nothing at
a load bias (issue #1179). -/
theorem linkedFrom_of_checkCommons {b : ByteArray} {listing : String}
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : names.length = objs.length)
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (h : ImageCommons.checkFileCommons b listing (unitsOf names objs) contracts envRet start iface protos w uobjs =
      []) :
    ∃ f R ours foreign commons L, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      (unitsOf names objs).mapM (place f.sections f.definedSymbols) = .ok ours ∧
      (∀ c ∈ foreign, c.foreign = true) ∧
      linkWith commons (ours ++ foreign) envRet = .ok L ∧
      ImageFacts f R L listing start iface protos contracts (unitsOf names objs) ∧
      Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) commons foreign envRet L := by
  obtain ⟨f, R, ours, foreign, commons, L, g, M, hp, hr, hu, hl, -, hm, hmo, hmf, -, -, hF, -⟩ :=
    ImageCommons.checkFileCommons_nil h
  have hfc : ∀ c ∈ foreign, c.foreign = true := hmf ▸ ImageCommons.modelCommons_foreign hm
  have hal : alignErrors (placements (unitsOf names objs) ours) = [] :=
    hmo ▸ ImageCommons.modelCommons_alignErrors hm
  exact ⟨f, R, ours, foreign, commons, L, hp, hr, hu, hfc, hl, hF,
    linkedFrom_of_placedWith hobjs hn hu hal hfc hl⟩

end VerifiedCC.Main.Handoff
