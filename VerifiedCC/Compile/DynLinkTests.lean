/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Target.LinkTests
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCC.Compile.DynPremiseChecks
import VerifiedCCSpec.Correctness

/-!
# Theorem 2D's premises on a two-image program (draft evidence)

The executable `int x = 5; int f(void) { return 1; } int main(void) {
return f() + x; }` and a one-unit stand-in library `int y = 7; int f(void)
{ return 2; } int g(void) { return f() + y; }`, each compiled by
`compileObj` (the statement's compiler). Each image has a `.text` and a
`.data` section: the executable's at `0x401000` and `0x402000`, the
library's at `0x7f0000000000` and `0x7f0000001000`. The joint link has
three components: the executable's object, a foreign component of the
executable (`startC`: an opaque `.text` piece at `0x400800` holding the
environment's return label, with no startup code and no transfer to
`main`), and the library's object.

The kernel cannot evaluate the frontend or the compiler, so each premise
is computed by a function with a kernel proof that its result implies the
statement's proposition, generic over the units and objects, and the
function is evaluated on the program in `run_tac`, as
`LinkPipelineTests.id_unit_premises` does. What is proved is the
implication; what is evaluated is that the function returns `true` (or
`some P`) here.

* **`Main.DynLinkedFrom`**: `dynLink_sound` proves that `dynLink … = some
  P` implies `DynLinkedFrom compileObj exe lib envRetL P`, on the
  statement's own expressions (`jointComps` is `Main.dynComps`); the
  evaluation matches `some P` and keeps `P`. `dyn_premises` also
  evaluates each clause on its own, with the same lists as `dynLink`.
* **`C.Linked.ImagesOK`**: `DynPremiseChecks.imagesOKB_iff` proves that
  `imagesOKB` decides it (both directions, so a refusal is one too,
  `not_imagesOK`), including that its clauses over names need range only
  over the names the units give an entry.
* **The well-formed resolution** (`∃ L', ResolvesIn … L' ∧ L'.WF`):
  `DynPremiseChecks.dynSrcOK_sound` proves that `dynSrcOK` gives it, with
  `ImagesOK`, for the resolution calling no inline copy
  (`Main.extChoice`): `ResolveOK` (every field; `env` and the overridden
  names proved of every `dynEnv`) and `WF` (every field). The type
  compatibility fields are checked with the empty relation of structure
  tables (sound; these programs name no structure). These checks are
  sound, not complete: a `false` from `resolveOKB` or `wfB` is not a
  proof of refusal.
* `Main.PreHandoffFree`, the statement's proposition decided.
* `P.wfErrors = []` and `P.imageErrors = []`; `Open.objsFit` and
  `Open.declsFit` of `P` for the statement's load interface
  `Main.dynIface T exe lib`: two decidable parts of the load premise, not
  `Open.LinkLoaded`.

Not checked here: `OnlyLoaderNames` (pending the `lean-cc`-built
`libc.so`), the rest of `Open.LinkLoaded`, `DynImageStart`, any trace,
and anything about the real ELF images: the stand-in library is our
compiled unit, not musl's `libc.so`.

`per_image_*`: the per-image checks fire on a two-image layout. With
each image's pieces marked as of its loaded object (`Link.inImage`),
the layout above links, where the global view (every piece of object
`0`) refuses the executable's `.data` before the library's `.text`; and
a layout whose images interleave (the executable's text, the library's
text, the executable's data), which the global view accepts, fails
`imageErrors`.

`iface_*`: the load interface after resolution (`Main.dynIface`). A
bodyless alias that another unit calls is not asked of foreign code, as
the raw interface (`Open.ifaceOf` of the units' source, `Main.srcOf`) asks; and a checked
weak object a foreign strong one overrides is asked with its declared
size, so the fit checks refuse a foreign object too small for it, which
the raw interface admits. The intake refuses `alias` and `weak`
(`slice.attribute`), so these units are parsed, not compiled: the
interface reads the units only. For the weak object, the linked process
the fit checks read is the link of the units' resolution (the overridden
definition dropped), which the intake accepts. For the alias it is the
link of a separate C surrogate of the resolution (the call written to
the target `t`): the resolved library unit keeps a bodyless entry `t`
beside the definition, which the intake refuses as a duplicate.

`refused_*`: negative controls, of three kinds.

* Aggregate checks. `refused_imagesOK_shared` evaluates `imagesOKB`
  itself to `false` (a protected `f`, failing `shared`).
  `refused_loser_duplicate` and `refused_common` evaluate
  `imageOwnOK` and `dynLink` to a refusal on compiled objects (a
  duplicate strong definition in the losing image, which the joint link
  alone accepts since demotion makes both weak; a common request, which
  `Link.link` gives no storage). `refused_prehandoff` decides
  `PreHandoffFree` to `false` for an executable C definition of
  `__environ` and for a foreign executable definition of it, on parsed
  units.
* Clause-level checks. `refused_imagesOK` and `refused_loser_duplicate`
  inspect the vector of `ImagesOK`'s clauses (`clauses`) and show one
  program failing each of `crossRef`, `loserOne`, `aliasLoser`, `envOne`
  and `foreignOne`; `refused_imagesOK_shared` shows `shared` the same
  way. Together with the aggregate check that is every clause but
  `sorted`, which `dynImages` meets by construction. A `false` clause is
  a refusal of `ImagesOK` (`DynPremiseChecks.imagesOKB_iff`).
* Parsed-only controls. `refused_prehandoff`, `refused_imagesOK` and
  `refused_imagesOK_shared` read units that are parsed and not compiled
  (`unitsOnly`); `refused_loser_duplicate` and `refused_common` compile
  theirs (`build`).
`checks_refuse` shows `wfB` and `resolveOKB` refusing a type mismatch
across the images and a foreign strong definition of a checked strong
one.

`VerifiedCC.Compile.DynLoadedTests` is the kernel side: a hand-built
two-image linked program inhabiting `Open.LinkLoaded`, with a call into
the library's code that returns. The two fixtures share no program.
-/

namespace VerifiedCC.Compile.DynLinkTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests

def opts (tag : String) : Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := tag, profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

/-- A foreign component of the executable: an opaque `.text` piece below
the executable's code holding the environment's return label. It stands
in for the executable's startup objects by place only: it has no code,
and nothing transfers through it to `main`. -/
def startC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x400800 16 [(envRetL, 0)]]
  defs := [{ name := envRetL }]

/-! ## The statement's expressions -/

/-- **The joint link's components**, the statement's (`Main.dynComps`). -/
abbrev jointComps (exe lib : Main.DynImage) (objsE objsL : List Backend.X64.Object) : List Component :=
  Main.dynComps exe lib objsE objsL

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
        imageOwnOK (Main.placedComps oL lib.bases ++ lib.foreign) = true then
      match link (jointComps exe lib oE oL) envRet .exe with
      | .ok P => some P
      | .error _ => none
    else none
  | _, _ => none

/-- **`dynLink` is sound for the premise**: a link it computes is one
`DynLinkedFrom` admits (the converse is not proved, and the tests do not
need it). -/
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
        exact ⟨oE, oL, hE, hL, basesFit_of hc.1, basesFit_of hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
          hP⟩
      · cases h
    · cases h
  · cases h

/-- **The `(h)` premise of `Main.RefinesDynAt`**, the statement's
(`Main.PreHandoffFree`). -/
abbrev HPremise (exe : Main.DynImage) : Prop := Main.PreHandoffFree exe

instance (exe : Main.DynImage) : Decidable (HPremise exe) := by
  unfold HPremise Main.PreHandoffFree; infer_instance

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

/-- **Image `img` exporting every name it has** (`DynImage.names`), so
that no name is qualified: the fixtures here test binding across the
images, and `DynLocalTests` tests the image-local names. -/
def exportAll (img : Main.DynImage) : Main.DynImage := { img with exports := img.names }

/-- The two images, the library's sections from `libBase`. -/
def images (libBase : Nat) : IO (Main.DynImage × Main.DynImage × Backend.X64.Object × Backend.X64.Object) := do
  let pe ← parse exeSrc
  let pl ← parse libSrc
  let oe ← compile "e1" pe
  let ol ← compile "l1" pl
  let exe := exportAll { units := [(opts "e1", pe)], bases := [basesFrom oe 0x401000], foreign := [startC], exports := [] }
  let lib := exportAll { units := [(opts "l1", pl)], bases := [basesFrom ol libBase], foreign := [], exports := [] }
  return (exe, lib, oe, ol)

def T : LeanCFrontend.Target := LeanCFrontend.Target.x86_64_linux

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The kinds and bases of a link's pieces, with their loaded objects. -/
def layout (P : Linked) : List (SecKind × Nat × Nat) := P.pieces.map fun p => (p.kind, p.base, p.image)

/-- **Theorem 2D's premises on the two-image program**, each a function
evaluated here whose soundness is proved: `DynLinkedFrom` (`dynLink`,
`dynLink_sound`), `ImagesOK` and the well-formed resolution (`dynSrcOK`,
`DynPremiseChecks.dynSrcOK_sound`), and `PreHandoffFree` (decided). The
link's `wfErrors`, `imageErrors`, `objsFit` and `declsFit` are evaluated
too. -/
theorem dyn_premises : True := by
  run_tac do
    let (exe, lib, oe, ol) ← images 0x7f0000000000
    -- the sections: `.text` and `.data` in each object
    expectEq (oe.sections.map (·.kind), ol.sections.map (·.kind)) ([.text, .data], [.text, .data])
    -- `DynLinkedFrom`, its clauses one by one, on `dynLink`'s lists
    expectEq (basesFitB [oe] exe.bases, basesFitB [ol] lib.bases) (true, true)
    expectEq (decide (∀ c ∈ exe.foreign ++ lib.foreign, c.foreign = true)) true
    expectEq (imageOwnOK (Main.placedComps [oe] exe.bases ++ exe.foreign),
      imageOwnOK (Main.placedComps [ol] lib.bases ++ lib.foreign))
      (true, true)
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
    -- the load premise's decidable parts, for the statement's interface
    let F := Main.dynIface T exe lib
    expectEq (Open.objsFit P F, Open.declsFit P F) (true, true)
    -- `(h)`, both halves, from `preHandoffData`
    expectEq (decide (HPremise exe)) true
    expectEq preHandoffData ["__environ"]
    -- `ImagesOK`, `ResolveOK` and `WF`: every check passes (`dynSrcOK_sound`)
    expectEq (DynPremiseChecks.failing (DynPremiseChecks.dynSrcChecks T exe lib)) []
    expectEq (DynPremiseChecks.dynSrcOK T exe lib) true
    -- the resolution keeps one definition of `f`, the executable's, and of `g`, the library's
    let src := Main.srcOf T (Main.dynUnits exe lib)
    let L' := (src.demoteLosers (Main.dynImages exe lib)).resolveWith (Main.dynEnv exe lib) Main.extChoice
    expectEq (((L'.funDefs ⟨none, "f"⟩).map (·.1)), ((L'.funDefs ⟨none, "g"⟩).map (·.1))) ([0], [1])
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

/-! ## More programs -/

/-- The storage-class specifier that `kE` spells (C17 6.7.1p1), written so that
the keyword does not appear in Lean source. It does not always give
external linkage: a declaration with it of an identifier that a prior
visible declaration gives internal linkage, such as a file-scope
`static int x;`, has internal linkage (6.2.2p4). -/
def kE : String := "ext" ++ "ern"

/-- Images of units parsed, with their options, and not compiled: what
the source premises and the interface read. -/
def unitsOnly (es ls : List String) (exeF libF : List Component) : IO (Main.DynImage × Main.DynImage) := do
  let eu ← es.zipIdx.mapM fun (s, k) => do pure (opts s!"e{k}", ← parse s)
  let lu ← ls.zipIdx.mapM fun (s, k) => do pure (opts s!"l{k}", ← parse s)
  return (exportAll { units := eu, bases := [], foreign := startC :: exeF, exports := [] },
    exportAll { units := lu, bases := [], foreign := libF, exports := [] })

/-- Images of units compiled, each object's sections from its base. -/
def build (es ls : List (String × Nat)) (exeF libF : List Component) :
    IO (Main.DynImage × Main.DynImage × List Backend.X64.Object × List Backend.X64.Object) := do
  let comp (pre : String) (us : List (String × Nat)) : IO (List (Opts × LeanCFrontend.Ast.Program) ×
      List Backend.X64.Object × List (List Nat)) :=
    us.zipIdx.foldlM (fun (acc : List (Opts × LeanCFrontend.Ast.Program) × List Backend.X64.Object ×
        List (List Nat)) ((src, b), k) => do
      let tag := s!"{pre}{k}"
      let p ← parse src
      let o ← compile tag p
      return (acc.1 ++ [(opts tag, p)], acc.2.1 ++ [o], acc.2.2 ++ [basesFrom o b])) ([], [], [])
  let (eu, eo, eb) ← comp "e" es
  let (lu, lo, lb) ← comp "l" ls
  return (exportAll { units := eu, bases := eb, foreign := startC :: exeF, exports := [] },
    exportAll { units := lu, bases := lb, foreign := libF, exports := [] }, eo, lo)

/-- **The units resolved** as the statement resolves them for the load
interface (`Main.extChoice`), compiled, at the bases above. -/
def resolvedImages (exe lib : Main.DynImage) : IO (Main.DynImage × Main.DynImage) := do
  let L := Main.srcOf T (Main.dynUnits exe lib)
  let R := Main.resUnits (Main.dynUnits exe lib)
    ((L.demoteLosers (Main.dynImages exe lib)).resolveWith (Main.dynEnv exe lib) Main.extChoice)
  let rE := R.take exe.units.length
  let rL := R.drop exe.units.length
  let oe ← rE.mapM fun u => compile u.1.unitTag u.2
  let ol ← rL.mapM fun u => compile u.1.unitTag u.2
  return ({ exe with units := rE, bases := oe.map (basesFrom · 0x401000) },
    { lib with units := rL, bases := ol.map (basesFrom · 0x7f0000000000) })

/-- A foreign component with definitions and no pieces. -/
def fc (defs : List SymDef) : Component := { relro := [], foreign := true, pieces := [], defs }

/-- `ImagesOK`'s clauses on the statement's expressions. -/
def clauses (exe lib : Main.DynImage) : List Bool :=
  DynPremiseChecks.imagesOKClauses (Main.dynImages exe lib) (Main.dynEnv exe lib)
    (Main.srcOf T (Main.dynUnits exe lib)) [0, 1]

/-- **A called alias is not asked of foreign code** (review P1.3). The
library defines `t` and its alias `a` (`int a(void)
__attribute__((alias("t")))`, a definition with no body), and the
executable calls `a`. The raw interface (`Open.ifaceOf` of the units' source, `Main.srcOf`)
lists `a` as a foreign function, since no unit gives it a body, and its
`declsFit` asks for `a` in a foreign `.text` piece; the statement's
interface after resolution (`Main.dynIface`) does not list it. The
source premises hold (`dynSrcOK`). The intake refuses the alias, so the
linked process the fit checks read is that of the units as resolution
writes them, the call renamed to `t`, spelt as C (the resolved library
unit keeps a bodyless entry `t` beside the definition, which the intake
refuses as a duplicate). -/
theorem iface_alias : True := by
  run_tac do
    let (exe, lib) ← unitsOnly [kE ++ " int a(void); int main(void) { return a(); }"]
      ["int t(void) { return 2; } int a(void) __attribute__((alias(\"t\")));"] [] []
    expectEq (DynPremiseChecks.dynSrcOK T exe lib) true
    expectEq ((Open.ifaceOf (Main.srcOf T (Main.dynUnits exe lib)) ((Main.dynUnits exe lib).map (·.1.unitTag))).extNames, (Main.dynIface T exe lib).extNames) (["a"], [])
    let (e', l') ← unitsOnly [kE ++ " int t(void); int main(void) { return t(); }"] ["int t(void) { return 2; }"] [] []
    let (e', l') ← resolvedImages e' l'
    let some P := dynLink e' l' envRetL | throwError "dynLink: none"
    expectEq (Open.declsFit P (Main.dynIface T exe lib), Open.declsFit P (Open.ifaceOf (Main.srcOf T (Main.dynUnits exe lib)) ((Main.dynUnits exe lib).map (·.1.unitTag))))
      (true, false)
  trivial

/-- A foreign definition of the object `x` of `n` bytes, in `.data` after
the executable's. -/
def xC (n : Nat) : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .data 0x403000 n [("x", 0)]]
  defs := [{ name := "x", func := false, size := n }]

/-- **An overridden weak object is asked with its declared size** (review
P1.4). The executable defines a weak `int x` (`int x
__attribute__((weak)) = 3;`) and reads it; a foreign strong `x` of `n`
bytes overrides it. The raw interface has no object (a unit defines
`x`); the statement's interface after resolution has `x` with its
declared size and alignment, `4`. So for a foreign `x` of one byte,
`Open.objsFit` and `Open.declsFit` refuse the process, which the raw
interface admits, and for one of four bytes they accept it. The intake
refuses `weak`; the process is the link of the resolved units (the weak
definition dropped), which the intake accepts. -/
theorem iface_weak_override : True := by
  run_tac do
    for (n, fits) in [(1, false), (4, true)] do
      let (exe, lib) ← unitsOnly ["int x __attribute__((weak)) = 3; int main(void) { return x; }"]
        ["int g(void) { return 0; }"] [xC n] []
      expectEq (DynPremiseChecks.dynSrcOK T exe lib) true
      expectEq ((Open.ifaceOf (Main.srcOf T (Main.dynUnits exe lib)) ((Main.dynUnits exe lib).map (·.1.unitTag))).objs, (Main.dynIface T exe lib).objs) ([], [("x", 4, 4)])
      let (e', l') ← resolvedImages exe lib
      let some P := dynLink e' l' envRetL | throwError "dynLink: none"
      let F := Main.dynIface T exe lib
      let F₀ := Open.ifaceOf (Main.srcOf T (Main.dynUnits exe lib)) ((Main.dynUnits exe lib).map (·.1.unitTag))
      expectEq (Open.objsFit P F, Open.declsFit P F, Open.objsFit P F₀, Open.declsFit P F₀) (fits, fits, true, true)
  trivial

/-- **`PreHandoffFree` refuses** an executable C definition of
`__environ` (`char **__environ = 0;`) and a foreign executable
definition of it. -/
theorem refused_prehandoff : True := by
  run_tac do
    let (exe, _) ← unitsOnly ["char **__environ = 0; int main(void) { return 0; }"] [] [] []
    expectEq (decide (HPremise exe)) false
    let (exe, _) ← unitsOnly ["int main(void) { return 0; }"] [] [fc [{ name := "__environ", func := false, size := 8 }]] []
    expectEq (decide (HPremise exe)) false
  trivial

/-- **A duplicate strong definition in the losing image is refused**
(`Link.imageOwnOK`): the library has two units defining `f` strongly,
and the executable defines `f`. The joint link alone accepts it, since
demotion makes both of the library's `f` weak; `imageOwnOK` of the
library's components refuses it, so `dynLink` does; and `ImagesOK`
refuses it too (`loserOne`, clause 3). -/
theorem refused_loser_duplicate : True := by
  run_tac do
    let (exe, lib, oE, oL) ← build [(exeSrc, 0x401000)]
      [(libSrc, 0x7f0000000000), ("int f(void) { return 3; }", 0x7f0000000800)] [] []
    expectEq (errors (link (jointComps exe lib oE oL) envRetL .exe)) []
    expectEq (imageOwnOK (Main.placedComps oE exe.bases ++ exe.foreign),
      imageOwnOK (Main.placedComps oL lib.bases ++ lib.foreign)) (true, false)
    expectEq (dynLink exe lib envRetL).isSome false
    expectEq (clauses exe lib) [true, true, true, false, true, true, true]
  trivial

/-- **A common request is refused** (`Link.imageOwnOK`): a foreign
component of the library with a common `c` (`-fcommon`'s `int c;`,
form `.common`) and no other definition of `c`. The joint link would
refuse it too, giving it no storage (`defNotLabel`). -/
theorem refused_common : True := by
  run_tac do
    let (exe, lib, oE, oL) ← build [(exeSrc, 0x401000)] [(libSrc, 0x7f0000000000)] [] [fc [Commons.comm "c" 4 4]]
    expectEq (imageOwnOK (Main.placedComps oL lib.bases ++ lib.foreign)) false
    expectEq (dynLink exe lib envRetL).isSome false
    expectEq (errors (link (jointComps exe lib oE oL) envRetL .exe)) [.defNotLabel 3 "c"]
  trivial

/-- **`ImagesOK` refuses**, for the clauses `crossRef`, `loserOne`,
`aliasLoser`, `envOne` and `foreignOne` (clauses in the order `(sorted,
shared, crossRef, loserOne, aliasLoser, envOne, foreignOne)`; a refusal
of `imagesOKB` is one of `ImagesOK`, `DynPremiseChecks.not_imagesOK`).
`refused_imagesOK_shared` covers `shared`.
A hidden `f` in the library that the executable also defines is no
refusal: the library's `f` is local to it (`f$1`, `DynImage.ren`), so
`shared` holds. `crossRef`, a hidden declaration in the executable of the
library's `g`; `loserOne`, two strong `f` in the losing library;
`aliasLoser`, an alias in the library of its losing `f`; `envOne` and
`foreignOne`, a foreign strong `f` of the library with `f` defined in
both images; `foreignOne`, the same foreign `f` with `f` defined in the
executable only. `sorted` cannot fail for `dynImages`, which numbers the
units in order. -/
theorem refused_imagesOK : True := by
  run_tac do
    let hid := "__attribute__((visibility(\"hidden\")))"
    let (exe, lib) ← unitsOnly [exeSrc] [hid ++ " int f(void) { return 2; } int g(void) { return f(); }"] [] []
    expectEq (clauses exe lib) [true, true, true, true, true, true, true]
    let (exe, lib) ← unitsOnly [kE ++ " " ++ hid ++ " int g(void); int main(void) { return g(); }"]
      ["int g(void) { return 2; }"] [] []
    expectEq (clauses exe lib) [true, true, false, true, true, true, true]
    let (exe, lib) ← unitsOnly [exeSrc] [libSrc, "int f(void) { return 3; }"] [] []
    expectEq (clauses exe lib) [true, true, true, false, true, true, true]
    let (exe, lib) ← unitsOnly [exeSrc] ["int f(void) { return 2; } int h(void) __attribute__((alias(\"f\")));"] [] []
    expectEq (clauses exe lib) [true, true, true, true, false, true, true]
    let (exe, lib) ← unitsOnly [exeSrc] [libSrc] [] [fc [{ name := "f" }]]
    expectEq (clauses exe lib) [true, true, true, true, true, false, false]
    let (exe, lib) ← unitsOnly [exeSrc] ["int g(void) { return 2; }"] [] [fc [{ name := "f" }]]
    expectEq (clauses exe lib) [true, true, true, true, true, true, false]
  trivial

/-- **`ImagesOK.shared` refuses a protected definition** of a name both
images define and export: the library's `f` is protected
(`visibility("protected")`), so it is exported (`DynImage.exported`) and
keeps its spelling, and both images define `f`; `shared` asks every
entry of `f` to have default visibility (`C.plainVis`), which the
protected one does not. The units are parsed, not compiled. -/
theorem refused_imagesOK_shared : True := by
  run_tac do
    let prot := "__attribute__((visibility(\"protected\")))"
    let (exe, lib) ← unitsOnly [exeSrc] [prot ++ " int f(void) { return 2; } int g(void) { return f(); }"] [] []
    expectEq (lib.exported "f", lib.ren 1 "f", exe.ren 0 "f") (true, "f", "f")
    expectEq (clauses exe lib) [true, false, true, true, true, true, true]
    expectEq (DynPremiseChecks.imagesOKB (Main.dynImages exe lib) (Main.dynEnv exe lib)
      (Main.srcOf T (Main.dynUnits exe lib)) [0, 1]) false
  trivial

/-- **`wfB` and `resolveOKB` refuse**: an executable declaration `long
g(void)` of the library's `int g(void)` fails `WF.sameFunType`; a
foreign strong definition of the library's strong `g` fails
`ResolveOK.envStrong`. (These checks are sound, not complete; here the
refusals are the propositions' too, C17 6.2.7p2 and two strong
definitions.) -/
theorem checks_refuse : True := by
  run_tac do
    let (exe, lib) ← unitsOnly [kE ++ " long g(void); int main(void) { return g(); }"] ["int g(void) { return 2; }"] [] []
    expectEq (DynPremiseChecks.failing (DynPremiseChecks.dynSrcChecks T exe lib)) ["WF.sameFunType"]
    let (exe, lib) ← unitsOnly [exeSrc] [libSrc] [] [fc [{ name := "g" }]]
    expectEq (DynPremiseChecks.failing (DynPremiseChecks.dynSrcChecks T exe lib)) ["ResolveOK.envStrong"]
  trivial

end VerifiedCC.Compile.DynLinkTests
