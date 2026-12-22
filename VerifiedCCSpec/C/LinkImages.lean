/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkAttrs

/-!
# Binding across images: interposition in a dynamically linked program

A dynamically linked program is several *images*: the executable and the
shared objects the dynamic loader maps at startup, in its lookup order
(the executable first, then its `DT_NEEDED` closure, breadth first). Each
image is a static link of its own units; symbol resolution
(`Linked.Resolves`, `LinkAttrs.lean`) gives the meaning of the attributes
inside one. Between images the binding is the dynamic loader's
(docs/design/MUSL-SHARED.md, section 5.4, T-S1; ledger 195, SQ3 (a)):

* An image *exports* a symbol when its dynamic symbol table defines it
  (`Images.exports`). The loader's global lookup finds the first image in
  lookup order that exports a definition (`Images.winner`); an image of
  the environment ahead of every unit's image can be first
  (`Images.envFirst`, a library link's executable, say).
* A reference of an image is either *dynamic*, resolved by that lookup
  through a slot (`Images.dynamic`: a `GLOB_DAT` or `JUMP_SLOT`, which
  musl's `--dynamic-list` keeps for the listed names), or bound inside the
  image when the image defines the symbol (every other name of a library
  linked with `--dynamic-list` or `-Bsymbolic-functions`, and every name
  of an executable).
* So one name can denote several entities: the program's (the winner's),
  and each other image's own definition, which the references bound
  inside that image reach. Resolution across images (`Linked.bindImages`)
  makes that explicit by renaming: each image's definition of a symbol
  that is not the program's is renamed to a fresh name of its own
  (`Images.localName`), and so are the image's references bound to it;
  its dynamic references keep the name, and so reach the program's
  definition, or the environment's when no unit's image wins. The units
  then have one entity per name, and `Linked.Resolves` does the rest.

A strong definition in one image and another in a later image is
therefore no link error, and the earlier one prevails for every dynamic
reference: an executable's `calloc` serves `libc.so`'s own calls of it,
while `libc.so`'s `calloc` stays in the program under its own fresh name.
That is more defined than C17, which allows one external definition of an
identifier in a program (6.9p5) and reserves the library's names
(7.1.3p1–p2): docs/C-SEMANTICS.md, *Linking*, *Binding across images*.

A link of one image whose symbols no environment image ahead of it
defines has nothing to bind (`Linked.imagesPlain`), and its resolutions
are `Linked.Resolves`'s (`resolvesIn_single`).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem

/-! ### The images -/

/-- **The images of a dynamically linked program**, as far as binding
between them sees them. Images are numbered in the loader's lookup
order, the executable's `0`.

* `image u`: the image unit `u` belongs to.
* `exports i s`: image `i`'s dynamic symbol table defines `s`, so the
  loader's global lookup sees image `i`'s definition of `s`.
* `dynamic i s`: image `i`'s references to `s` are resolved by the
  loader's global lookup (a dynamic relocation names `s`), not bound
  inside image `i`.
* `envFirst s`: an image of the environment ahead of every image of the
  units in lookup order exports `s` (for a library linked on its own,
  the executable).
* `localName i s`: the fresh name of image `i`'s own entity `s` when it
  is not the program's (`ImagesOK.fresh`, `ImagesOK.inj`). -/
structure Images where
  image : Nat → Nat
  exports : Nat → String → Bool
  dynamic : Nat → String → Bool
  envFirst : String → Bool
  localName : Nat → String → String

/-- One image, ahead of which the environment defines nothing: the
program a static link describes. -/
def Images.single : Images where
  image _ := 0
  exports _ _ := true
  dynamic _ _ := false
  envFirst _ := false
  localName _ s := s

/-- Unit `P` defines the external symbol `s`: weakly, strongly, or by an
alias. -/
def definesExt (P : Program) (s : String) : Bool :=
  defsExt P s true || defsExt P s false ||
    P.globals.toList.any (fun g => g.linkage == .external && g.symbol == s && g.attrs.aliasOf.isSome) ||
    P.functions.toList.any (fun f => f.linkage == .external && f.symbol == s && f.attrs.aliasOf.isSome)

/-- The external symbols unit `P` defines. -/
def definedExt (P : Program) : List String :=
  (P.globals.toList.filter (·.linkage == .external)).map (·.symbol) ++
    (P.functions.toList.filter (·.linkage == .external)).map (·.symbol) |>.filter (definesExt P)

/-- Some unit of image `i` defines the external symbol `s`. -/
def Linked.imageDefines (D : Images) (L : Linked) (i : Nat) (s : String) : Bool :=
  L.units.zipIdx.any fun (P, u) => D.image u == i && definesExt P s

/-- **The program's definition of `s`**: the image whose definition the
loader's global lookup finds, the first in lookup order that exports a
definition of `s`; `none` when an image of the environment comes first
(`envFirst`) or no unit's image exports one. -/
def Images.winner (D : Images) (L : Linked) (s : String) : Option Nat :=
  if D.envFirst s then none else
    (L.units.zipIdx.filterMap fun (P, u) =>
      if definesExt P s && D.exports (D.image u) s then some (D.image u) else none).min?

/-- Image `i`'s definition of `s` is not the program's: it is renamed
(`Images.localName`). -/
def Linked.ownLoses (D : Images) (L : Linked) (i : Nat) (s : String) : Bool :=
  L.imageDefines D i s && D.winner L s != some i

/-- The symbol a definition of `s` in unit `u` takes. -/
def Linked.defName (D : Images) (L : Linked) (u : Nat) (s : String) : String :=
  if L.ownLoses D (D.image u) s then D.localName (D.image u) s else s

/-- The symbol a reference of unit `u` to its external `s` takes: the
image's own entity's when the image binds it inside (it defines `s` and
the reference is not dynamic), else `s`, which is the program's or the
environment's. -/
def Linked.refName (D : Images) (L : Linked) (u : Nat) (s : String) : String :=
  if !D.dynamic (D.image u) s then L.defName D u s else s

/-- The rewriting of unit `u`'s references (`refName`, for the symbols it
declares external). -/
def Linked.imageRefMap (D : Images) (L : Linked) (u : Nat) (P : Program) : RefMap where
  ren s := if declLinkage P s == some .external then L.refName D u s else s
  null _ := false
  callee _ _ := none

/-- An entry of unit `u` that defines its symbol, renamed as a definition
(`defName`), with its alias target too (an alias binds to its target in
the unit); its references rewritten. -/
def Linked.bindGlobal (D : Images) (L : Linked) (u : Nat) (P : Program) (g : GlobalVar) : GlobalVar :=
  let r := L.imageRefMap D u P
  let sym := if g.linkage == .external && g.status != .declaration then L.defName D u g.symbol else r.ren g.symbol
  { g with symbol := sym, attrs := { g.attrs with aliasOf := g.attrs.aliasOf.map (L.defName D u) },
           init := g.init.map (mapInit r) }

/-- The function entries of unit `u`, renamed as `bindGlobal` does. -/
def Linked.bindFun (D : Images) (L : Linked) (u : Nat) (P : Program) (f : FunctionDecl) : FunctionDecl :=
  let r := L.imageRefMap D u P
  let isDef := f.linkage == .external && (f.definition != .none || f.attrs.aliasOf.isSome)
  let sym := if isDef then L.defName D u f.symbol else r.ren f.symbol
  { f with symbol := sym, attrs := { f.attrs with aliasOf := f.attrs.aliasOf.map (L.defName D u) },
           body := f.body.map fun b => { b with body := mapStmt r b.body } }

/-- A definition whose symbol is renamed while the unit's references keep
it (they are dynamic) leaves a declaration of the original symbol, which
those references name. -/
def Linked.keptGlobalDecl (D : Images) (L : Linked) (u : Nat) (P : Program) (g : GlobalVar) : Option GlobalVar :=
  if g.linkage == .external && g.status != .declaration &&
      L.defName D u g.symbol != g.symbol && (L.imageRefMap D u P).ren g.symbol == g.symbol then
    some { g with status := .declaration, init := none, attrs := {}, common := false }
  else none

/-- The same for functions. -/
def Linked.keptFunDecl (D : Images) (L : Linked) (u : Nat) (P : Program) (f : FunctionDecl) : Option FunctionDecl :=
  if f.linkage == .external && (f.definition != .none || f.attrs.aliasOf.isSome) &&
      L.defName D u f.symbol != f.symbol && (L.imageRefMap D u P).ren f.symbol == f.symbol then
    some { f with definition := .none, body := none, attrs := {} }
  else none

/-- Unit `u`, bound across images. -/
def Linked.bindUnit (D : Images) (L : Linked) (u : Nat) (P : Program) : Program :=
  let r := L.imageRefMap D u P
  { P with
    globals := ⟨P.globals.toList.map (L.bindGlobal D u P) ++ P.globals.toList.filterMap (L.keptGlobalDecl D u P)⟩,
    functions := ⟨P.functions.toList.map (L.bindFun D u P) ++ P.functions.toList.filterMap (L.keptFunDecl D u P)⟩,
    sharedGlobals := ⟨P.sharedGlobals.toList.map fun g => { g with symbol := r.ren g.symbol }⟩,
    sharedFunctions := ⟨P.sharedFunctions.toList.map fun f => { f with symbol := r.ren f.symbol }⟩ }

/-- Nothing to bind: one image, ahead of which the environment defines
none of the units' symbols. -/
def Linked.imagesPlain (D : Images) (L : Linked) : Bool :=
  L.units.zipIdx.all fun (P, u) => D.image u == 0 && !(definedExt P).any D.envFirst

/-- **The units bound across images**: unchanged when there is nothing to
bind. -/
def Linked.bindImages (D : Images) (L : Linked) : Linked :=
  if L.imagesPlain D then L else { L with units := L.units.zipIdx.map fun (P, u) => L.bindUnit D u P }

/-! ### What binding requires -/

/-- The symbol names of a unit's entries and string literals. -/
def entryNames (P : Program) : List String :=
  P.globals.toList.map (·.symbol) ++ P.functions.toList.map (·.symbol) ++ P.strings.toList.map (·.symbol) ++
    P.sharedGlobals.toList.map (·.symbol) ++ P.sharedFunctions.toList.map (·.symbol)

/-- **The images' facts that binding relies on**, for units with
something to bind. -/
structure Linked.ImagesOK (D : Images) (L : Linked) : Prop where
  /-- The renamed entities' names are fresh: no unit's entry or literal
  has one. -/
  fresh : ∀ (u : Nat) P, L.units[u]? = some P → ∀ s ∈ definedExt P, L.ownLoses D (D.image u) s = true →
    ∀ Q ∈ L.units, D.localName (D.image u) s ∉ entryNames Q
  /-- Distinct renamed entities have distinct names. -/
  inj : ∀ i j s t, L.ownLoses D i s = true → L.ownLoses D j t = true →
    D.localName i s = D.localName j t → i = j ∧ s = t
  /-- An image exports only a symbol it defines with default visibility
  (a hidden definition is not in the dynamic symbol table). -/
  exportsVis : ∀ (u : Nat) P, L.units[u]? = some P → ∀ s, D.exports (D.image u) s = true →
    (∀ g ∈ P.globals.toList, g.symbol = s → g.linkage = .external → g.attrs.visibility ≠ some .hidden) ∧
    (∀ f ∈ P.functions.toList, f.symbol = s → f.linkage = .external → f.attrs.visibility ≠ some .hidden)
  /-- A dynamic reference to a symbol its own image defines is to one the
  image exports (the loader can bind it to that definition). -/
  dynamicExported : ∀ i s, D.dynamic i s = true → L.imageDefines D i s = true → D.exports i s = true
  /-- No common symbol in a link of several images (a model restriction:
  the common rule is a static linker's). -/
  noCommon : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.common = false

/-- **Resolution across images**: `L'` is a resolution of the units bound
across the images `D` (`bindImages`) in the link environment `LE`. -/
def Linked.ResolvesIn (D : Images) (LE : LinkEnv) (L L' : Linked) : Prop :=
  (L.imagesPlain D = true ∨ L.ImagesOK D) ∧ (L.bindImages D).Resolves LE L'

/-- The open semantics' initial states of units linked across images:
those of a resolution, which the state carries (`openLTSA`). -/
def openInitIn (D : Images) (LE : LinkEnv) (L : Linked) (c : Linked × (State × List Event)) : Prop :=
  L.ResolvesIn D LE c.1 ∧ openInit c.1 c.2

/-- One image, with nothing ahead of it: the units as they are. -/
theorem imagesPlain_single (L : Linked) : L.imagesPlain Images.single = true := by
  simp [Linked.imagesPlain, Images.single]

/-- **One image has the resolutions of a static link.** -/
theorem resolvesIn_single {LE : LinkEnv} {L L' : Linked} :
    L.ResolvesIn Images.single LE L' ↔ L.Resolves LE L' := by
  simp [Linked.ResolvesIn, Linked.bindImages, imagesPlain_single]

/-- The open semantics' initial states for one image are `openInitA`'s. -/
theorem openInitIn_single {LE : LinkEnv} {L : Linked} (c : Linked × (State × List Event)) :
    openInitIn Images.single LE L c ↔ openInitA LE L c := by
  simp [openInitIn, openInitA, resolvesIn_single]

end VerifiedCC.C
