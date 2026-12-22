/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkAttrs

/-!
# Binding across images: interposition in a dynamically linked program

A dynamically linked program is several *images*: the executable and the
shared objects the dynamic loader maps at startup. Each image is a static
link of its own units, and symbol resolution (`Linked.Resolves`,
`LinkAttrs.lean`) gives the meaning of the attributes inside one. Between
images the binding is the dynamic loader's (docs/design/MUSL-SHARED.md,
section 5.4, T-S1; ledger 195, SQ3 (a)). This module states the
source side of that binding. Its predicates are of three sorts: facts
about the units, which `ImagesOK` checks; facts about the images, which
the descriptor `Images` records and which the real images' check is to
establish; and facts about the machine code and the run, which the
future joint theorem is to take as its premises or prove (a PIE
executable, references bound by relocation, the run's lookups). The
units it admits are these:

* The images are numbered in the loader's lookup order for the startup
  scope with no preloaded object, the executable's `0` (`Images.image`),
  and the units come in that order (`ImagesOK.sorted`).
* A name that the units of two images define is exported by every image
  that defines it, as an eligible definition for the loader's global
  lookup (`Images.exports`; T-L1 lists what musl excludes); every entry
  of it has default visibility, and none is a common symbol
  (`ImagesOK.shared`). The first image that defines it is the winner.
  In every other image that definition *loses*: no reference bound by
  the startup lookup scope reaches it, because, as the real images'
  check is to establish, that image binds none of its references to the
  name inside itself. Each such reference is to go through a dynamic
  relocation (in the musl profile a `GLOB_DAT`, a `JUMP_SLOT` or a
  symbolic `R_X86_64_64`); that is a fact about the machine code, not
  about the units. Only relocations bind to the winner: a lookup that is
  not a relocation (`dlsym` with `RTLD_NEXT`, say, which can return a
  loser) is excluded by a premise of the joint theorem on the run.
  The binding is the one after the loader's final relocations. Before
  them musl's loader runs on its own state with `libc.so` relocated
  against itself: its calls then go to `libc.so`'s private functions
  (`__libc_calloc`, for the initial TLS block). The state that
  bootstrap leaves is T-S3's (docs/design/MUSL-SHARED.md, section 5.4).
* A reference to a name that some unit defines, but no unit of the
  reference's own image, is from a declaration of default visibility
  and goes to images that export it (`ImagesOK.crossRef`). A name that
  only foreign objects define is not covered.
* A losing image has at most one strong definition of a losing name
  (`ImagesOK.loserOne`), as its own static link asks.
* No alias in a losing image has a losing target (`ImagesOK.aliasLoser`),
  since an alias is bound inside its image.
* A name the link environment overrides is defined by the units of at
  most one image (`ImagesOK.envOne`), and a unit's definition of a name
  that a foreign object of image `i` defines is in image `i`
  (`ImagesOK.foreignOne`). These compare foreign definitions with the
  units' only: a name that only foreign objects define is the
  environment's, and how it binds is the machine premises' concern.

For such a program, binding across images is a demotion: each losing
definition becomes weak (`Linked.demoteLosers`), and the ordinary
resolution of the units in lookup order drops it, because an earlier
image defines the name. Every reference then reaches the winner's
definition. The machine side of the joint theorem is to demote the same
definitions, so that the two sides are one operation.

A strong definition in one image and another in a later image is
therefore, by itself, no reason for refusal. The earlier one prevails: an executable's
`calloc` serves `libc.so`'s calls of `calloc`. That is more defined than
C17, which allows at most one external definition of an identifier with
external linkage in a program (6.9p5; two definitions of an identifier
with internal linkage in different units denote different entities,
6.2.2p2–p3):
docs/C-SEMANTICS.md, *Linking*, *Binding across images*.

The static descriptor (`Images.single`, every unit in one image) demotes
nothing and admits every link, and its resolutions are
`Linked.Resolves`'s (`resolvesIn_single`).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem

/-! ### The images -/

/-- **The images of a dynamically linked program**, as far as binding
between them sees them. Images are numbered in the loader's lookup
order, the executable's `0`.

* `image u`: the image unit `u` belongs to.
* `exports i s`: image `i`'s dynamic symbol table has a definition of
  `s` that the loader's global lookup accepts: defined, of a type and
  binding that musl's `find_sym2` accepts (its `OK_TYPES` and
  `OK_BINDS`), with T-L1 listing what the profile excludes.
* `foreign i s`: an object of image `i` that is not one of the units
  (the environment's, linked into that image) defines `s`. -/
structure Images where
  image : Nat → Nat
  exports : Nat → String → Bool
  foreign : Nat → String → Bool

/-- The static descriptor: every unit in image `0`, which exports all it
defines, with no foreign definition. -/
def Images.single : Images where
  image _ := 0
  exports _ _ := true
  foreign _ _ := false

/-- Unit `P` defines the external symbol `s`, weakly or strongly (an
alias is a definition, `defsExt`). -/
def definesExt (P : Program) (s : String) : Bool :=
  defsExt P s true || defsExt P s false

/-- **A definition of `s` in unit `u` would lose**: a unit of an earlier
image defines `s` (whether `u` itself defines `s` is not asked). -/
def Linked.loses (D : Images) (L : Linked) (u : Nat) (s : String) : Bool :=
  L.units.zipIdx.any fun (P, v) => decide (D.image v < D.image u) && definesExt P s

/-- An object entry of unit `u` that defines its symbol (an alias
included) and loses there: it becomes weak. -/
def Linked.demoteGlobal (D : Images) (L : Linked) (u : Nat) (g : GlobalVar) : GlobalVar :=
  if g.linkage == .external && g.status != .declaration && L.loses D u g.symbol then
    { g with attrs := { g.attrs with weak := true } }
  else g

/-- The same for functions. -/
def Linked.demoteFun (D : Images) (L : Linked) (u : Nat) (f : FunctionDecl) : FunctionDecl :=
  if f.linkage == .external && f.definition == .external && L.loses D u f.symbol then
    { f with attrs := { f.attrs with weak := true } }
  else f

/-- Some unit has an external entry whose symbol loses there. -/
def Linked.anyLoser (D : Images) (L : Linked) : Bool :=
  L.units.zipIdx.any fun (P, u) =>
    P.globals.toList.any (fun g => g.linkage == .external && L.loses D u g.symbol) ||
      P.functions.toList.any (fun f => f.linkage == .external && L.loses D u f.symbol)

/-- **The units bound across images**: every losing definition demoted to
weak. A link without a losing entry is returned as it is, which is what
the demotion would give. -/
def Linked.demoteLosers (D : Images) (L : Linked) : Linked :=
  if L.anyLoser D then
    { L with units := L.units.zipIdx.map fun (P, u) =>
        { P with globals := ⟨P.globals.toList.map (L.demoteGlobal D u)⟩,
                 functions := ⟨P.functions.toList.map (L.demoteFun D u)⟩ } }
  else L

/-! ### What binding requires -/

/-- The external references of unit `P`: those of its function bodies and
of its static initialisers (both forms), and its alias targets. -/
def unitRefs (P : Program) : List String :=
  (P.functions.toList.flatMap fnRefs ++ P.globals.toList.flatMap initRefs ++
    P.globals.toList.filterMap (·.attrs.aliasOf) ++ P.functions.toList.filterMap (·.attrs.aliasOf)).filter
    fun s => declLinkage P s == some .external

/-- Every entry of the symbol `s` in unit `P`, its primary entries and
the entries of its other C spellings (`sharedGlobals`,
`sharedFunctions`), has default visibility, and no object entry of `s`
is a common symbol. -/
def plainVis (P : Program) (s : String) : Bool :=
  let gOK (g : GlobalVar) := g.symbol != s ||
    ((g.attrs.visibility == none || g.attrs.visibility == some .default) && !g.common)
  let fOK (f : FunctionDecl) := f.symbol != s || f.attrs.visibility == none || f.attrs.visibility == some .default
  P.globals.toList.all gOK && P.sharedGlobals.toList.all gOK &&
    P.functions.toList.all fOK && P.sharedFunctions.toList.all fOK

/-- **The admission of a link across images**: the facts that binding by
demotion relies on. A program that lacks one is refused, a completeness
limit. -/
structure Linked.ImagesOK (D : Images) (LE : LinkEnv) (L : Linked) : Prop where
  /-- (a) The units come in lookup order. -/
  sorted : ∀ u v, u ≤ v → v < L.units.length → D.image u ≤ D.image v
  /-- (b) A name that two images define is exported by each image that
  defines it, and every entry of it has default visibility and none is
  common. -/
  shared : ∀ u v P Q s, L.units[u]? = some P → L.units[v]? = some Q → definesExt P s = true →
    definesExt Q s = true → D.image u ≠ D.image v →
    D.exports (D.image u) s = true ∧ ∀ R ∈ L.units, plainVis R s = true
  /-- (c) A reference to a name that some unit defines, but no unit of the
  reference's own image, is from a declaration of default visibility and
  goes to images that export the name. -/
  crossRef : ∀ u P s v Q, L.units[u]? = some P → s ∈ unitRefs P → L.units[v]? = some Q →
    definesExt Q s = true →
    (∀ w R, L.units[w]? = some R → definesExt R s = true → D.image w ≠ D.image u) →
    plainVis P s = true ∧ D.exports (D.image v) s = true
  /-- (c') A losing image has at most one strong definition of a name
that loses there (an alias included), as its own static link asks
(C17 6.9p5 within the image): the demotion would otherwise hide a
duplicate. -/
  loserOne : ∀ u v P Q s, L.units[u]? = some P → L.units[v]? = some Q → u ≠ v → D.image u = D.image v →
    L.loses D u s = true → defsExt P s false = true → defsExt Q s false = true → False
  /-- (d) No alias's target loses in the alias's unit. -/
  aliasLoser : ∀ u P, L.units[u]? = some P →
    (∀ g ∈ P.globals.toList, ∀ t, g.attrs.aliasOf = some t → L.loses D u t = false) ∧
    (∀ f ∈ P.functions.toList, ∀ t, f.attrs.aliasOf = some t → L.loses D u t = false)
  /-- (e) A name whose definition the link environment overrides
  (`LinkEnv.overrides`) is defined by the units of one image only. -/
  envOne : ∀ s, LE.overrides s = true → ∀ u v P Q, L.units[u]? = some P → L.units[v]? = some Q →
    definesExt P s = true → definesExt Q s = true → D.image u = D.image v
  /-- (f) A name that a foreign object of image `i` defines is defined by
  no unit of another image. -/
  foreignOne : ∀ i s, D.foreign i s = true → ∀ u P, L.units[u]? = some P → definesExt P s = true →
    D.image u = i

/-- **Resolution across images**: the link is admitted (`ImagesOK`), and
`L'` is a resolution of its units with the losing definitions demoted
(`demoteLosers`) in the link environment `LE`. -/
def Linked.ResolvesIn (D : Images) (LE : LinkEnv) (L L' : Linked) : Prop :=
  L.ImagesOK D LE ∧ (L.demoteLosers D).Resolves LE L'

/-- The open semantics' initial states of units linked across images:
those of a resolution, which the state carries (`openLTSA`). -/
def openInitIn (D : Images) (LE : LinkEnv) (L : Linked) (c : Linked × (State × List Event)) : Prop :=
  L.ResolvesIn D LE c.1 ∧ openInit c.1 c.2

/-- No definition loses under the static descriptor. -/
theorem loses_single (L : Linked) (u : Nat) (s : String) : L.loses Images.single u s = false := by
  simp [Linked.loses, Images.single]

/-- The static descriptor demotes nothing. -/
theorem demoteLosers_single (L : Linked) : L.demoteLosers Images.single = L := by
  simp [Linked.demoteLosers, Linked.anyLoser, loses_single]

/-- The static descriptor admits every link. -/
theorem imagesOK_single (LE : LinkEnv) (L : Linked) : L.ImagesOK Images.single LE where
  sorted _ _ _ _ := Nat.le_refl _
  shared _ _ _ _ _ _ _ _ _ h := absurd rfl h
  crossRef _ _ _ v Q _ _ hv hd h := absurd rfl (h v Q hv hd)
  aliasLoser _ _ _ := by simp [loses_single]
  loserOne _ _ _ _ _ _ _ _ _ h := by simp [loses_single] at h
  envOne _ _ _ _ _ _ _ _ _ _ := rfl
  foreignOne _ _ h := by simp [Images.single] at h

/-- **One image has the resolutions of a static link.** -/
theorem resolvesIn_single {LE : LinkEnv} {L L' : Linked} :
    L.ResolvesIn Images.single LE L' ↔ L.Resolves LE L' := by
  simp [Linked.ResolvesIn, demoteLosers_single, imagesOK_single]

/-- The open semantics' initial states for one image are `openInitA`'s. -/
theorem openInitIn_single {LE : LinkEnv} {L : Linked} (c : Linked × (State × List Event)) :
    openInitIn Images.single LE L c ↔ openInitA LE L c := by
  simp [openInitIn, openInitA, resolvesIn_single]

end VerifiedCC.C
