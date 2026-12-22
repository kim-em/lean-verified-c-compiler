/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Target.LinkTests
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCCSpec.Correctness

/-!
# Theorem 2D's premises on a two-image program (draft evidence)

The executable `int x = 5; int f(void) { return 1; } int main(void) {
return f() + x; }` and a one-unit stand-in library `int y = 7; int f(void)
{ return 2; } int g(void) { return f() + y; }`, each compiled by
`compileObj` (the statement's compiler). Each image has a `.text` and a
`.data` section: the executable's at `0x401000` and `0x402000`, the
library's at `0x7f0000000000` and `0x7f0000001000`. The joint link has
three components: the executable's object, a foreign startup component
of the executable (the environment's return label, `.text` at
`0x400800`), and the library's object.

Checked by evaluation (`run_tac`), as `LinkPipelineTests.id_unit_premises`
does, since the kernel cannot evaluate the compiler:

* **`Main.DynLinkedFrom`**, the premise itself: `dynLink` computes each of
  its clauses on the statement's own expressions (`jointComps` is its
  link expression, `jointComps_eq` ties the two by `Iff.rfl`), and
  `dynLink_sound` proves in the kernel that `dynLink … = some P` implies
  `DynLinkedFrom compileObj exe lib envRetL P`. The evaluation matches
  `some P` and keeps `P`; `dyn_premises` also checks each clause on its
  own.
* `P.wfErrors = []` and `P.imageErrors = []`; `Open.objsFit` and
  `Open.declsFit` of `P` for `ifaceOf T (dynUnits exe lib)`.
* The `(h)` premise on both halves, the statement's proposition decided
  (`HPremise`, copied from `RefinesDynAt`), reading `Link.preHandoffData`.
* `ImagesOK`, clause by clause (`imagesOKOn`), each clause's universal
  over names evaluated over the names the units declare or refer to and
  the foreign components define (a name outside them defines nothing and
  is referred to by nothing, so it satisfies every clause vacuously; that
  step is not proved here).
* The resolution (`ResolvesIn`'s second half with the choice `noInl`,
  the units having no inline function): one definition of `f`, the
  executable's, and of `g`, the library's; and two of `WF`'s fields on it
  (`oneDef`, `oneKind`) evaluated over its symbols.

What is not checked: `ResolveOK` (no clause but `env`, over the same
names), `WF`'s other fields (type compatibility and the rest; there is
no evaluable `WF` checker), and anything about the real ELF images: the
stand-in library is our compiled unit, not musl's `libc.so`.

`per_image_*`: the per-image checks fire on a two-image layout. With
each image's pieces marked as of its loaded object (`Link.inImage`),
the layout above links, where the global view (every piece of object
`0`) refuses the executable's `.data` before the library's `.text`; and
a layout whose images interleave (the executable's text, the library's
text, the executable's data), which the global view accepts, fails
`imageErrors`.

`VerifiedCC.Compile.DynLoadedTests` is the kernel side: a hand-built
two-image linked program inhabiting `Open.LinkLoaded`, with a call into
the library's code that returns.
-/

namespace VerifiedCC.Compile.DynLinkTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests

def opts (tag : String) : Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := tag, profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

/-- The executable's foreign startup component: the environment's return
label, in `.text` below the executable's code. -/
def startC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x400800 16 [(envRetL, 0)]]
  defs := [{ name := envRetL }]

/-! ## The statement's expressions -/

/-- **The joint link's components**, `Main.DynLinkedFrom`'s expression. -/
def jointComps (exe lib : Main.DynImage) (objsE objsL : List Backend.X64.Object) : List Component :=
  demoteLosers (Main.dynCompImage exe)
    (inImage 0 (Main.placedComps objsE exe.bases ++ exe.foreign) ++
      inImage 1 (Main.placedComps objsL lib.bases ++ lib.foreign))

/-- `DynLinkedFrom` is written with `jointComps`'s expression. -/
theorem jointComps_eq (compile : Main.Compiler) (exe lib : Main.DynImage) (envRet : Label) (P : Linked) :
    Main.DynLinkedFrom compile exe lib envRet P ↔
      ∃ objsE objsL, exe.units.mapM (fun u => compile u.1 u.2) = .ok objsE ∧
        lib.units.mapM (fun u => compile u.1 u.2) = .ok objsL ∧
        Main.BasesFit objsE exe.bases ∧ Main.BasesFit objsL lib.bases ∧
        (∀ c ∈ exe.foreign ++ lib.foreign, c.foreign = true) ∧
        imageOwnOK (Main.placedComps objsE exe.bases ++ exe.foreign) = true ∧
        imageOwnOK (Main.placedComps objsL lib.bases ++ lib.foreign) = true ∧
        noCommonAcross (Main.placedComps objsE exe.bases ++ exe.foreign)
          (Main.placedComps objsL lib.bases ++ lib.foreign) = true ∧
        link (jointComps exe lib objsE objsL) envRet .exe = .ok P :=
  Iff.rfl

/-- The same components with every piece left in object `0`: the global
view, one loaded object. -/
def globalComps (exe lib : Main.DynImage) (objsE objsL : List Backend.X64.Object) : List Component :=
  demoteLosers (Main.dynCompImage exe)
    ((Main.placedComps objsE exe.bases ++ exe.foreign) ++ (Main.placedComps objsL lib.bases ++ lib.foreign))

/-- `Main.BasesFit`, computed. -/
def basesFitB (objs : List Backend.X64.Object) (bases : List (List Nat)) : Bool :=
  bases.length == objs.length && (objs.zip bases).all fun (o, b) =>
    b.length == o.sections.length && (o.sections.zip b).all fun (s, base) => base % s.align == 0

theorem basesFit_of {objs : List Backend.X64.Object} {bases : List (List Nat)}
    (h : basesFitB objs bases = true) : Main.BasesFit objs bases := by
  simp only [basesFitB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i o b ho hb => ?_⟩
  have hz : (o, b) ∈ objs.zip bases :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨ho, hb⟩)
  have h2 := h.2 _ hz
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h2
  refine ⟨h2.1, fun k s base hs hbase => ?_⟩
  have hz' : (s, base) ∈ o.sections.zip b :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hs, hbase⟩)
  have := h2.2 _ hz'
  simpa using this

/-- **`Main.DynLinkedFrom`, computed**: each clause on the statement's
expressions, and the link's result. -/
def dynLink (exe lib : Main.DynImage) (envRet : Label) : Option Linked :=
  match exe.units.mapM (fun u => compileObj u.1 u.2), lib.units.mapM (fun u => compileObj u.1 u.2) with
  | .ok oE, .ok oL =>
    if basesFitB oE exe.bases = true ∧ basesFitB oL lib.bases = true ∧
        (∀ c ∈ exe.foreign ++ lib.foreign, c.foreign = true) ∧
        imageOwnOK (Main.placedComps oE exe.bases ++ exe.foreign) = true ∧
        imageOwnOK (Main.placedComps oL lib.bases ++ lib.foreign) = true ∧
        noCommonAcross (Main.placedComps oE exe.bases ++ exe.foreign)
          (Main.placedComps oL lib.bases ++ lib.foreign) = true then
      match link (jointComps exe lib oE oL) envRet .exe with
      | .ok P => some P
      | .error _ => none
    else none
  | _, _ => none

/-- **`dynLink` decides the premise**: a link it computes is one
`DynLinkedFrom` admits. -/
theorem dynLink_sound {exe lib : Main.DynImage} {envRet : Label} {P : Linked}
    (h : dynLink exe lib envRet = some P) : Main.DynLinkedFrom compileObj exe lib envRet P := by
  unfold dynLink at h
  split at h
  · rename_i oE oL hE hL
    split at h
    · rename_i hc
      split at h
      · rename_i P' hP
        cases h
        exact ⟨oE, oL, hE, hL, basesFit_of hc.1, basesFit_of hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
          hc.2.2.2.2.2, hP⟩
      · cases h
    · cases h
  · cases h

/-- **The `(h)` premise of `Main.RefinesDynAt`**, as the statement writes
it: no name the loader reaches before the handoff is defined by the
executable's units or its foreign components. -/
def HPremise (exe : Main.DynImage) : Prop :=
  ∀ s ∈ preHandoffData, (exe.units.any fun u => C.definesExt u.2 s) = false ∧
    ∀ c ∈ exe.foreign, ∀ d ∈ c.defs, d.name ≠ s

instance (exe : Main.DynImage) : Decidable (HPremise exe) := by unfold HPremise; infer_instance

/-! ## `ImagesOK`, clause by clause -/

/-- The names the units declare or refer to, and the foreign components
define. -/
def names (L : C.Linked) (fs : List Component) : List String :=
  (L.units.flatMap fun P =>
    P.functions.toList.map (·.symbol) ++ P.globals.toList.map (·.symbol) ++ C.unitRefs P) ++
    fs.flatMap fun c => c.defs.map (·.name)

/-- `C.Linked.ImagesOK`'s clauses, each over the names `N` where it
quantifies over names: `(sorted, shared, crossRef, loserOne, aliasLoser,
envOne, foreignOne)`. -/
def imagesOKOn (D : C.Images) (LE : C.LinkEnv) (L : C.Linked) (N : List String) (imgs : List Nat) :
    List Bool :=
  let us := L.units.zipIdx
  [ us.all (fun (_, u) => us.all fun (_, v) => !(u ≤ v) || D.image u ≤ D.image v),
    us.all (fun (P, u) => us.all fun (Q, v) => N.all fun s =>
      !(C.definesExt P s && C.definesExt Q s && D.image u != D.image v) ||
        (D.exports (D.image u) s && L.units.all fun R => C.plainVis R s)),
    us.all (fun (P, u) => (C.unitRefs P).all fun s => us.all fun (Q, v) =>
      !(C.definesExt Q s && us.all fun (R, w) => !C.definesExt R s || D.image w != D.image u) ||
        (C.plainVis P s && D.exports (D.image v) s)),
    us.all (fun (P, u) => us.all fun (Q, v) => N.all fun s =>
      !(u != v && D.image u == D.image v && L.loses D u s && C.defsExt P s false && C.defsExt Q s false)),
    us.all (fun (P, u) =>
      P.globals.toList.all (fun g => g.attrs.aliasOf.all fun t => !L.loses D u t) &&
      P.functions.toList.all (fun f => f.attrs.aliasOf.all fun t => !L.loses D u t)),
    N.all (fun s => !LE.overrides s || us.all fun (P, u) => us.all fun (Q, v) =>
      !(C.definesExt P s && C.definesExt Q s) || D.image u == D.image v),
    imgs.all (fun i => N.all fun s => !D.foreign i s || us.all fun (P, u) => !C.definesExt P s || D.image u == i) ]

/-! ## The program -/

def parse (src : String) : IO LeanCFrontend.Ast.Program :=
  match IR.Lc.LowerTests.parse src with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"parse: {e}")

def compile (tag : String) (p : LeanCFrontend.Ast.Program) : IO Backend.X64.Object :=
  match compileObj (opts tag) p with
  | .ok o => pure o
  | .error e => throw (IO.userError s!"compileObj fails: {reprStr e}")

/-- Bases for an object's sections from `base`, a page apart. -/
def basesFrom (o : Backend.X64.Object) (base : Nat) : List Nat :=
  (List.range o.sections.length).map fun k => base + 0x1000 * k

def exeSrc : String := "int x = 5; int f(void) { return 1; } int main(void) { return f() + x; }"
def libSrc : String := "int y = 7; int f(void) { return 2; } int g(void) { return f() + y; }"

/-- The two images, the library's sections from `libBase`. -/
def images (libBase : Nat) : IO (Main.DynImage × Main.DynImage × Backend.X64.Object × Backend.X64.Object) := do
  let pe ← parse exeSrc
  let pl ← parse libSrc
  let oe ← compile "e1" pe
  let ol ← compile "l1" pl
  let exe : Main.DynImage := { units := [(opts "e1", pe)], bases := [basesFrom oe 0x401000], foreign := [startC] }
  let lib : Main.DynImage := { units := [(opts "l1", pl)], bases := [basesFrom ol libBase], foreign := [] }
  return (exe, lib, oe, ol)

def T : LeanCFrontend.Target := LeanCFrontend.Target.x86_64_linux

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The kinds and bases of a link's pieces, with their loaded objects. -/
def layout (P : Linked) : List (SecKind × Nat × Nat) := P.pieces.map fun p => (p.kind, p.base, p.image)

/-- **Theorem 2D's premises on the two-image program.** -/
theorem dyn_premises : True := by
  run_tac do
    let (exe, lib, oe, ol) ← images 0x7f0000000000
    -- the sections: `.text` and `.data` in each object
    expectEq (oe.sections.map (·.kind), ol.sections.map (·.kind)) ([.text, .data], [.text, .data])
    -- `DynLinkedFrom`, its clauses one by one
    expectEq (basesFitB [oe] exe.bases, basesFitB [ol] lib.bases) (true, true)
    expectEq (decide (∀ c ∈ exe.foreign ++ lib.foreign, c.foreign = true)) true
    expectEq (imageOwnOK (Main.placedComps [oe] exe.bases ++ exe.foreign),
      imageOwnOK (Main.placedComps [ol] lib.bases ++ lib.foreign),
      noCommonAcross (Main.placedComps [oe] exe.bases ++ exe.foreign) (Main.placedComps [ol] lib.bases))
      (true, true, true)
    -- and as a whole, matching `some P` (`dynLink_sound`)
    let some P := dynLink exe lib envRetL | throwError "dynLink: none"
    expectEq (layout P)
      [(.text, 0x400800, 0), (.text, 0x401000, 0), (.data, 0x402000, 0),
       (.text, 0x7f0000000000, 1), (.data, 0x7f0000001000, 1)]
    expectEq (P.wfErrors, P.imageErrors) ([], [])
    expectEq ((P.toImage ldSt).code.length) 2
    -- the library's `f` demoted, the executable's strong
    let dem := jointComps exe lib [oe] [ol]
    expectEq (dem.zipIdx.flatMap fun (c, j) => (c.defs.filter (·.name == "f")).map fun d => (j, d.weak))
      [(0, false), (2, true)]
    -- the load premise's decidable parts, for the units as written
    let F := Main.ifaceOf T (Main.dynUnits exe lib)
    expectEq (Open.objsFit P F, Open.declsFit P F) (true, true)
    -- `(h)`, both halves, from `preHandoffData`
    expectEq (decide (HPremise exe)) true
    expectEq preHandoffData ["__environ"]
    -- `ImagesOK`, clause by clause
    let src := Main.srcOf T (Main.dynUnits exe lib)
    let D := Main.dynImages exe lib
    let LE := Main.dynEnv exe lib
    expectEq (imagesOKOn D LE src (names src (exe.foreign ++ lib.foreign)) [0, 1]) (List.replicate 7 true)
    -- the resolution with no inline choice, and `WF`'s `oneDef` and `oneKind` on it
    let L' := (src.demoteLosers D).resolveWith LE VerifiedCC.C.SemTestsLinkAttrs.noInl
    expectEq (((L'.funDefs ⟨none, "f"⟩).map (·.1)), ((L'.funDefs ⟨none, "g"⟩).map (·.1))) ([0], [1])
    expectEq (L'.syms.all fun s => (L'.objDefs s).length + (L'.funDefs s).length ≤ 1) true
    expectEq (L'.syms.all fun s => (L'.objDecls s).isEmpty || (L'.funDecls s).isEmpty) true
    -- `ResolveOK.env` over the names
    expectEq ((names src (exe.foreign ++ lib.foreign)).all fun s => !(LE.undefined s && LE.overrides s)) true
  trivial

/-- **The per-image checks fire.** (a) The layout above, linked with
every piece of object `0` (the global view), is refused: the
executable's `.data` (rank 1) comes before the library's `.text` (rank
0); with `Link.inImage` it links. (b) The library's `.text` at
`0x401800`, between the executable's `.text` and `.data`, and its
`.data` at `0x403000`: in rank order throughout, so the global view
links it with no image error; with `Link.inImage` it links too, and
`imageErrors` refuses it at the executable's `.data` and at the
library's, each resuming its object's run after the other's. -/
theorem per_image_checks : True := by
  run_tac do
    let (exe, lib, oe, ol) ← images 0x7f0000000000
    let ga := link (globalComps exe lib [oe] [ol]) envRetL .exe
    expectEq (errors ga) [.layout 0x7f0000000000]
    let .ok Pa := link (jointComps exe lib [oe] [ol]) envRetL .exe | throwError "(a): link fails"
    expectEq (Pa.wfErrors, Pa.imageErrors) ([], [])
    let (exe, lib, oe, ol) ← images 0x401800
    let lib := { lib with bases := [[0x401800, 0x403000]] }
    expectEq (basesFitB [ol] lib.bases) true
    let .ok Gb := link (globalComps exe lib [oe] [ol]) envRetL .exe | throwError "(b): global link fails"
    expectEq (Gb.wfErrors, Gb.imageErrors) ([], [])
    let .ok Pb := link (jointComps exe lib [oe] [ol]) envRetL .exe | throwError "(b): link fails"
    expectEq (layout Pb)
      [(.text, 0x400800, 0), (.text, 0x401000, 0), (.text, 0x401800, 1), (.data, 0x402000, 0), (.data, 0x403000, 1)]
    expectEq (Pb.wfErrors, Pb.imageErrors) ([], [.layout 0x402000, .layout 0x403000])
    expectEq ((dynLink exe lib envRetL).isSome) true
  trivial

end VerifiedCC.Compile.DynLinkTests
