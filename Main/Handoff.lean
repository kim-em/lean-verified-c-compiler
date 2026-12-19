/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Emit.LinkFacts
import VerifiedCC.Target.PieTransfer

namespace VerifiedCC.Main.Handoff

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.ImageCheck VerifiedCC.Target.LinkCheck
open VerifiedCC.Backend.X64 (Object ObjSection)

/-- The checker's unit of a compiled object (`Driver.CUnit.unitOfObj` of
its `Obj`): a piece per section, with its kind, directives and alignment,
the object's definitions and writable objects, and the external names
its asm program makes hidden (#469). -/
def unitOf (name : String) (o : Object) : CompiledUnit where
  name
  pieces := o.sections.map fun s => { kind := s.kind, dirs := s.dirs, align := s.align }
  defs := o.defs
  writable := o.writable
  hidden := o.asm.symbols.filterMap fun s =>
    if s.binding != .local && s.visibility == .hidden then some s.name else none

/-- The piece of `Object.component` for the section `s` at `b`. -/
def secPiece (s : ObjSection) (b : Nat) : Piece := { foreign := false, kind := s.kind, base := b, dirs := s.dirs }

theorem mapM_getElem {α β ε : Type} {g : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys →
      ys.length = xs.length ∧ ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), g xs[i] = .ok ys[i]
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hxs : xs.mapM g with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok ys' =>
        simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hl, hm⟩ := mapM_getElem hxs
        refine ⟨by simp [hl], ?_⟩
        intro i h1 h2
        cases i with
        | zero => exact hx
        | succ i => exact hm i (by simpa using h1) (by simpa using h2)

theorem zipIdx_pieces {g : UnitPiece × Nat → Except Problem Piece}
    (hg : ∀ p i y, g (p, i) = .ok y → y = { foreign := false, kind := p.kind, base := y.base, dirs := p.dirs }) :
    ∀ (l : List ObjSection) (n : Nat) (ys : List Piece),
      ((l.map fun s => ({ kind := s.kind, dirs := s.dirs, align := s.align } : UnitPiece)).zipIdx n).mapM g = .ok ys →
      ys = (l.zip (ys.map (·.base))).map (fun x => secPiece x.1 x.2)
  | [], n, ys, h => by
    simp only [List.map_nil, List.zipIdx_nil, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | s :: l, n, ys, h => by
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons] at h
    cases hx : g ({ kind := s.kind, dirs := s.dirs, align := s.align }, n) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hxs : ((l.map fun s => ({ kind := s.kind, dirs := s.dirs, align := s.align } : UnitPiece)).zipIdx (n + 1)).mapM g with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok ys' =>
        simp only [hx, hxs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hy := hg _ _ _ hx
        have ih := zipIdx_pieces hg l (n + 1) ys' hxs
        simp only [List.map_cons, List.zip_cons_cons, secPiece]
        rw [hy] at ⊢
        exact congrArg _ ih

/-- `place`'s component of a compiled object: its pieces are the
object's sections, each at its anchor's address, and its other fields the
object's, but for the volatile-access table, which `place` leaves empty. -/
theorem place_unitOf {secs : List Elf.Section} {syms : List Elf.Symbol} {name : String} {o : Object}
    {c : Component} (h : place secs syms (unitOf name o) = .ok c) :
    c.pieces = (o.sections.zip (c.pieces.map (·.base))).map (fun x => secPiece x.1 x.2) ∧
      c.pieces.length = o.sections.length ∧
      c.defs = o.defs ∧ c.writable = o.writable ∧ c.vols = [] ∧ c.relro = [] ∧ c.foreign = false := by
  unfold place at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ys hys
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨?_, by simpa [unitOf] using (mapM_getElem hys).1, rfl, rfl, rfl, rfl, rfl⟩
    refine zipIdx_pieces ?_ o.sections 0 ys hys
    intro p i y hy
    simp only [pure, Except.pure] at hy
    repeat' (first | (cases hy; done) | (cases hy; rfl) | (split at hy) | (simp only [throw, throwThe, MonadExceptOf.throw] at hy))

/-- **The adapter equality** (#293's twelfth review, P3 10): `place`'s
component of a compiled object is the object's own link component
(`Object.component`) at the bases it placed, given that the object has no
volatile accesses, as every compiled one has (`compileObj_vols`); `place`
keeps no volatile-access table. -/
theorem place_component {secs : List Elf.Section} {syms : List Elf.Symbol} {name : String} {o : Object}
    {c : Component} (h : place secs syms (unitOf name o) = .ok c) (hv : o.vols = []) :
    c = o.component (c.pieces.map (·.base)) := by
  obtain ⟨hp, -, hd, hw, hvl, hr, hf⟩ := place_unitOf h
  cases c
  simp only at hp hd hw hvl hr hf ⊢
  subst hd hw hvl hr hf
  simp only [Object.component, hv]
  simpa [secPiece] using hp

/-- A compiled object lists no volatile access (`Proof.Emit.emit_vols`:
until volatile part (c)). -/
theorem compileObj_vols {o : Compile.Opts} {p : LeanCFrontend.Ast.Program} {obj : Object}
    (h : Compile.compileObj o p = .ok obj) : obj.vols = [] := by
  unfold Compile.compileObj at h
  cases hc : Compile.compileUnit o p with
  | error e => simp [hc, Except.map] at h
  | ok u =>
    simp only [hc, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨lc, -, -, -, -, -, -, obj₀, he, rfl⟩ := Compile.compileUnit_ok.mp hc
    have hv := Proof.Emit.emit_vols he
    exact hv

/-- The checker's units of the compiled objects `objs`, named `names`
(`List.zip`: give as many names as objects, or the extra ones are dropped). -/
def unitsOf (names : List String) (objs : List Object) : List CompiledUnit :=
  (names.zip objs).map fun x => unitOf x.1 x.2

/-- **Components as `LinkedFrom`**: the common part of
`linkedFrom_of_placed` and the biased half of `linkedFrom_of_check`
(docs/design/IMAGE-CHECK.md, section 7): when the objects `objs` are those
the statements' compiler gives (`compileObj`), there are as many names and
components as objects, each component is its object's at that
component's bases, each base meets its section's alignment, the foreign
components are foreign, and the components followed by the foreign ones
link to `L`, then `L` is a `Main.LinkedFrom compileObj` link of those
units, at the components' bases, with those foreign components. -/
theorem linkedFrom_of_components
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : names.length = objs.length) {ours : List Component}
    (hlu : ours.length = objs.length)
    (hcomp : ∀ (i : Nat) (h1 : i < ours.length) (h2 : i < objs.length),
      ours[i] = objs[i].component (ours[i].pieces.map (·.base)))
    (hpln : ∀ (i : Nat) (h1 : i < ours.length) (h2 : i < objs.length),
      ours[i].pieces.length = objs[i].sections.length)
    (hok : ∀ x ∈ placements (unitsOf names objs) ours, x.2 % x.1 = 0)
    {fcs : List Component} (hfc : ∀ c ∈ fcs, c.foreign = true) {envRet : Label} {L : Linked}
    (hl : link (ours ++ fcs) envRet = .ok L) :
    Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) fcs envRet L := by
  obtain ⟨hlo, -⟩ := mapM_getElem hobjs
  have hcl : (unitsOf names objs).length = objs.length := by simp [unitsOf, hn]
  have hcu : ∀ (i : Nat) (h1 : i < (unitsOf names objs).length) (h2 : i < objs.length),
      (unitsOf names objs)[i] = unitOf names[i] objs[i] := by
    intro i h1 h2
    simp [unitsOf]
  have heq : (objs.zip (ours.map fun c => c.pieces.map (·.base))).map (fun x => x.1.component x.2) = ours := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_zip]
      exact (hcomp i h2 (by simp at h1; omega)).symm
  refine ⟨objs, hobjs, by simp; omega, ?_, hfc, ?_⟩
  · intro i o b ho hb
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp ho
    simp only [List.getElem?_map] at hb
    obtain ⟨h1, hb'⟩ : ∃ h1 : i < ours.length, ours[i].pieces.map (·.base) = b := by
      cases hi : ours[i]? with
      | none => simp [hi] at hb
      | some c =>
        obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
        simp only [hi, Option.map_some, Option.some.injEq] at hb
        exact ⟨h1, hb⟩
    subst hb'
    refine ⟨by simpa using hpln i h1 h2, ?_⟩
    intro k s base hs hbk
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨hk', hbase⟩ := List.getElem?_eq_some_iff.mp hbk
    have hpln := hpln i h1 h2
    simp only [List.length_map] at hk'
    have hmem : (objs[i].sections[k].align, base) ∈ placements (unitsOf names objs) ours := by
      simp only [placements, List.mem_flatMap]
      refine ⟨((unitsOf names objs)[i]'(by omega), ours[i]), ?_, ?_⟩
      · have := List.getElem_mem (l := (unitsOf names objs).zip ours) (n := i) (by simp; omega)
        simpa [List.getElem_zip] using this
      · rw [hcu i (by omega) h2]
        simp only [List.mem_map]
        refine ⟨(((unitOf names[i] objs[i]).pieces)[k]'(by simp [unitOf]; omega), ours[i].pieces[k]'hk'), ?_, ?_⟩
        · have := List.getElem_mem (l := (unitOf names[i] objs[i]).pieces.zip ours[i].pieces) (n := k)
            (by simp [unitOf]; omega)
          simpa [List.getElem_zip] using this
        · simp only [List.getElem_map] at hbase
          simp [unitOf, hbase]
    exact hok _ hmem
  · show Link.link ((objs.zip _).map (fun x => x.1.component x.2) ++ fcs) envRet = .ok L
    rw [heq]; exact hl

/-- **The checker's placement as `LinkedFrom`** (docs/design/IMAGE-CHECK.md,
section 7): when the units the check placed are those of the objects the
statements' compiler gives (`compileObj`), `place` placed each
(`ImageCheck.model`'s `units.mapM (place …)`), the placed pieces are
aligned (`alignErrors`, which `model` checks), and the placed components
followed by a foreign one link to `L` (`model_link`), then `L` is a
`Main.LinkedFrom compileObj` link of those units, at the placed bases,
with that foreign component. -/
theorem linkedFrom_of_placed
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : names.length = objs.length)
    {secs : List Elf.Section} {syms : List Elf.Symbol} {ours : List Component}
    (hu : (unitsOf names objs).mapM (place secs syms) = .ok ours)
    (hal : alignErrors (placements (unitsOf names objs) ours) = [])
    {fc : Component} (hfc : fc.foreign = true) {envRet : Label} {L : Linked}
    (hl : link (ours ++ [fc]) envRet = .ok L) :
    Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) [fc] envRet L := by
  obtain ⟨hlo, hco⟩ := mapM_getElem hobjs
  obtain ⟨hlu, hpu⟩ := mapM_getElem hu
  have hcl : (unitsOf names objs).length = objs.length := by simp [unitsOf, hn]
  have hplace : ∀ (i : Nat) (h1 : i < ours.length) (h2 : i < objs.length),
      place secs syms (unitOf (names[i]'(by omega)) objs[i]) = .ok ours[i] := by
    intro i h1 h2
    have := hpu i (by omega) h1
    simpa [unitsOf] using this
  refine linkedFrom_of_components hobjs hn (by omega)
    (fun i h1 h2 => place_component (hplace i h1 h2) (compileObj_vols (hco i (by omega) h2)))
    (fun i h1 h2 => (place_unitOf (hplace i h1 h2)).2.1)
    (fun x hx => by simpa using LinkCheck.filterMap_nil hal x hx) (by simpa using hfc) hl

/-- An object's component moved by `β` is its component at the bases
moved by `β`. -/
theorem component_rebase (o : Object) (b : List Nat) (β : Nat) :
    (o.component b).rebase β = o.component (b.map (· + β)) := by
  simp only [Component.rebase, Object.component, List.map_map, List.map_nil]
  congr 1
  rw [List.zip_map_right, List.map_map]
  rfl

theorem bases_rebase (cs : List Component) (β : Nat) :
    (cs.map (·.rebase β)).map (fun c => c.pieces.map (·.base)) =
      (cs.map fun c => c.pieces.map (·.base)).map (·.map (· + β)) := by
  simp [Component.rebase, Piece.rebase, Function.comp_def]

/-- **A passing check as `LinkedFrom`, at the link addresses and at every
admissible load bias** (#293's eighth review, P3 28: the nonzero-bias
handoff). A passing `checkFile` of the objects `objs` that `compileObj`
gives for `units` (`unitsOf`, the checker's units of them) gives the
model `L` of the file, with the components it placed (`ours`) and its
foreign component `fc`, such that `L` is a `Main.LinkedFrom compileObj`
link of `units` at the placed bases with `fc`; and, for an `ET_DYN` image
(a PIE or a supported shared object), at every
bias `β` that `Elf.File.BiasOk` admits, the model moved by `β`
(`L.rebase β`, which `PieTransfer.AtBias` relates to the image after the
loader's relocation, under docs/TRUST.md's loader premises) is one at the
bases moved by `β`, with `fc` moved by `β`.  It also returns the placement
(`ours` is `place`'s components of the units) and the foreign link. -/
theorem linkedFrom_of_check {b : ByteArray} {listing : String}
    {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {objs : List Object}
    (hobjs : units.mapM (fun u => Compile.compileObj u.1 u.2) = .ok objs)
    {names : List String} (hn : names.length = objs.length)
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List (Label × Nat)} (h : checkFile b listing (unitsOf names objs) foreign envRet start iface protos = []) :
    ∃ f R L ours fc, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      model f R (unitsOf names objs) foreign envRet = .ok ([], L) ∧
      (unitsOf names objs).mapM (place f.sections f.definedSymbols) = .ok ours ∧
      fc.foreign = true ∧ link (ours ++ [fc]) envRet = .ok L ∧
      Main.LinkedFrom Compile.compileObj units (ours.map fun c => c.pieces.map (·.base)) [fc] envRet L ∧
      (f.isPie = true → ∀ β, f.BiasOk β →
        PieTransfer.AtBias f R L (unitsOf names objs) ours fc envRet start iface β ∧
        Main.LinkedFrom Compile.compileObj units ((ours.map fun c => c.pieces.map (·.base)).map (·.map (· + β)))
          [fc.rebase β] envRet (L.rebase β)) := by
  obtain ⟨f, R, L, ours, fc, hp, hr, hm, hu, hfc, hl, hat⟩ := PieTransfer.checkFile_nil_at h
  have hal := PieTransfer.model_alignErrors hm hu
  refine ⟨f, R, L, ours, fc, hp, hr, hm, hu, hfc, hl, linkedFrom_of_placed hobjs hn hu hal hfc hl, fun hpi β hβ => ⟨hat hpi β hβ, ?_⟩⟩
  have A := hat hpi β hβ
  obtain ⟨hlo, hco⟩ := mapM_getElem hobjs
  obtain ⟨hlu, hpu⟩ := mapM_getElem hu
  have hcl : (unitsOf names objs).length = objs.length := by simp [unitsOf, hn]
  have hplace : ∀ (i : Nat) (h1 : i < ours.length) (h2 : i < objs.length),
      place f.sections f.definedSymbols (unitOf (names[i]'(by omega)) objs[i]) = .ok ours[i] := by
    intro i h1 h2
    have := hpu i (by omega) h1
    simpa [unitsOf] using this
  rw [← bases_rebase]
  refine linkedFrom_of_components hobjs hn (by simp; omega) ?_ ?_ A.aligned ?_ ?_
  · intro i h1 h2
    simp only [List.getElem_map]
    have h1' : i < ours.length := by simpa using h1
    have hc := place_component (hplace i h1' h2) (compileObj_vols (hco i (by omega) h2))
    have hb : (ours[i].rebase β).pieces.map (·.base) = (ours[i].pieces.map (·.base)).map (· + β) := by
      simp [Component.rebase, Piece.rebase, Function.comp_def]
    rw [hb, ← component_rebase, ← hc]
  · intro i h1 h2
    have h1' : i < ours.length := by simpa using h1
    simpa [Component.rebase] using (place_unitOf (hplace i h1' h2)).2.1
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    simpa [Component.rebase] using hfc
  · have := A.link
    simp only [List.map_append, List.map_cons, List.map_nil] at this
    exact this

/-- **`LinkedFrom` moved by a load bias**: a `LinkedFrom` link each of
whose pieces, moved by `β`, ends (exclusive) at most at `2 ^ 47`
(`PieTransfer.Rebase.Fits`), with `β` a multiple of every compiled
section's alignment, is one at the bases moved by `β`, with the foreign components
moved by `β`, of the model moved by `β` (`Linked.rebase`; a statement
about models only, with no ELF file). -/
theorem linkedFrom_rebase {compile : Main.Compiler} {units : List (Compile.Opts × LeanCFrontend.Ast.Program)}
    {bases : List (List Nat)} {fcs : List Component} {envRet : Label} {L : Linked} {β : Nat}
    (h : Main.LinkedFrom compile units bases fcs envRet L) (hfits : PieTransfer.Rebase.Fits β L)
    (hal : ∀ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs → ∀ o ∈ objs, ∀ s ∈ o.sections, β % s.align = 0) :
    Main.LinkedFrom compile units (bases.map (·.map (· + β))) (fcs.map (·.rebase β)) envRet (L.rebase β) := by
  obtain ⟨objs, hobjs, hlen, hb, hf, hl⟩ := h
  refine ⟨objs, hobjs, by simpa using hlen, ?_, ?_, ?_⟩
  · intro i o b ho hb'
    simp only [List.getElem?_map] at hb'
    cases hbi : bases[i]? with
    | none => simp [hbi] at hb'
    | some b0 =>
      simp only [hbi, Option.map_some, Option.some.injEq] at hb'
      subst hb'
      obtain ⟨hl0, hk⟩ := hb i o b0 ho hbi
      refine ⟨by simpa using hl0, fun k s base hs hbk => ?_⟩
      simp only [List.getElem?_map] at hbk
      cases hbk0 : b0[k]? with
      | none => simp [hbk0] at hbk
      | some base0 =>
        simp only [hbk0, Option.map_some, Option.some.injEq] at hbk
        subst hbk
        have h1 := hk k s base0 hs hbk0
        have h2 := hal objs hobjs o (List.mem_of_getElem? ho) s (List.mem_of_getElem? hs)
        rw [Nat.add_mod, h1, h2]
        simp
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    simpa [Component.rebase] using hf c0 hc0
  · have := PieTransfer.Rebase.link_rebase hl hfits
    simp only [List.map_append, List.map_map] at this
    have e : ((objs.zip bases).map (fun x => x.1.component x.2)).map (Component.rebase β) =
        (objs.zip (bases.map (·.map (· + β)))).map (fun x => x.1.component x.2) := by
      rw [List.zip_map_right, List.map_map, List.map_map]
      congr 1
      funext x
      exact component_rebase x.1 x.2 β
    show Link.link ((objs.zip _).map (fun x => x.1.component x.2) ++ _) envRet = .ok _
    rw [← e]
    simpa [Function.comp_def] using this

end VerifiedCC.Main.Handoff
