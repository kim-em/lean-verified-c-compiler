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
# Theorem 2D: each image's non-exported names are its own (draft evidence)

The joint link qualifies each image's names that it defines and does not
export (`Link.qualName`, `Main.DynImage.ren`) on both sides: the units
(`Main.dynUnits`) and the components (`Main.dynComps`). Four two-image
programs, checked by evaluation (`run_tac`), as `DynLinkTests` does,
since the kernel cannot evaluate the compiler. Three are compiled by
`compileObj` (the statement's compiler): `local_crt_names`,
`exported_interposes` and `hidden_listed_is_local`. One,
`exported_init_refused`, is parsed and not compiled, and checks
`ImagesOK`'s clause vector only:

* `local_crt_names`: musl's names, with stand-ins. The executable links
  a foreign `crti` component defining `_init` and `_fini`; the library
  has its own `_init` and `_fini` as strong plain definitions, standing
  in for musl's weak `weak_alias(dummy, _init)` (the intake refuses
  `weak`, `slice.attribute`, and resolution an alias of a `static`
  target, `C.Linked.AliasOK`). The export lists are synthetic: neither
  image exports the names, whereas the pinned `libc.so` exports both
  (`exported_init_refused`). As written, the admission refuses the pair
  (`ImagesOK.foreignOne`), and resolution too (`ResolveOK.envStrong`,
  which relies on the library's stand-ins being strong); with the joint
  names the admission holds, the joint link succeeds with the four
  entries at their own addresses, and resolution keeps the library's
  definitions.
* `exported_init_refused`: with `_init` exported by both images, as the
  pinned `libc.so`'s `.dynsym` has it, the admission refuses the program
  (`ImagesOK.foreignOne`).
* `exported_interposes`: an exported name both images define still
  interposes: the library's definition is demoted, the executable's wins,
  and the names are as written.
* `hidden_listed_is_local`: a definition the library makes hidden is
  qualified though its export list has it, so it does not meet the
  executable's exported definition of the same name.

`loader_objects_own` checks which loader data objects are listed
(`local_crt_names` checks the empty list), and `refused_fresh`,
`refused_fresh_extSyms` and `refused_inline` that `DynNamesFresh` and
`DynNoInlineOnly` each fail on their own parsed fixture.

`DynLinkTests` checks the rest of the premises on its program. The
helpers here are defined here: `dynLink` mirrors `DynLinkTests.dynLink`,
and `imagesOKOn` evaluates `ImagesOK`'s clauses over a given list of
names, written out again with no proof that it agrees with `ImagesOK`.
The admissions of the joint names (in `local_crt_names`,
`exported_interposes` and `hidden_listed_is_local`) and
`exported_init_refused` use `DynPremiseChecks.imagesOKClauses`, which
`DynPremiseChecks.imagesOKB_iff` ties to `ImagesOK`. The raw controls
(the names as written, every name exported, `rawImages` and `rawEnv`)
use `imagesOKOn`: they are a synthetic check of the clauses on a
descriptor the statement does not read, not the admission.
-/

namespace VerifiedCC.Compile.DynLocalTests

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

/-- The executable's foreign `crti`: `_init` and `_fini`, strong. -/
def crtiC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x400900 16 [("_init", 0), ("_fini", 8)]]
  defs := [{ name := "_init" }, { name := "_fini" }]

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
expressions (`Main.dynComps`), and the link's result. -/
def dynLink (exe lib : Main.DynImage) (envRet : Label) : Option Linked :=
  match exe.units.mapM (fun u => compileObj u.1 u.2), lib.units.mapM (fun u => compileObj u.1 u.2) with
  | .ok oE, .ok oL =>
    if basesFitB oE exe.bases = true ∧ basesFitB oL lib.bases = true ∧
        (∀ c ∈ exe.foreign ++ lib.foreign, c.foreign = true) ∧
        imageOwnOK (Main.placedComps oE exe.bases ++ exe.foreign) = true ∧
        imageOwnOK (Main.placedComps oL lib.bases ++ lib.foreign) = true then
      match link (Main.dynComps exe lib oE oL) envRet .exe with
      | .ok P => some P
      | .error _ => none
    else none
  | _, _ => none

/-- **`dynLink` is sound for the premise**: a link it computes is one
`Main.DynLinkedFrom` describes. A `none` is not a proof that the
premise fails. -/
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

/-- The names the units declare or refer to, and the foreign components
define. -/
def names (L : C.Linked) (fs : List Component) : List String :=
  (L.units.flatMap fun P =>
    P.functions.toList.map (·.symbol) ++ P.globals.toList.map (·.symbol) ++ C.unitRefs P) ++
    fs.flatMap fun c => c.defs.map (·.name)

/-- `C.Linked.ImagesOK`'s clauses, each over the names `N` where it
quantifies over names: `(sorted, shared, crossRef, loserOne, aliasLoser,
envOne, foreignOne)`. The clauses are written out here; the canonical ones
are `DynPremiseChecks.imagesOKClauses`. -/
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

/-- **The images as written**: the descriptor and the environment the
statement would read with no qualification, every name exported. -/
def rawImages (exe lib : Main.DynImage) : C.Images where
  image u := if u < exe.units.length then 0 else 1
  exports _ _ := true
  foreign i s := ((if i = 0 then exe.foreign else if i = 1 then lib.foreign else []).any
    fun c => c.defs.any (·.name == s))

def rawEnv (exe lib : Main.DynImage) : C.LinkEnv where
  undefined s := !(exe.units ++ lib.units).any (fun u => C.definesExt u.2 s) &&
    !(exe.foreign ++ lib.foreign).any fun c => c.defs.any (·.name == s)
  overrides s := (exe.foreign ++ lib.foreign).any fun c => c.defs.any fun d => d.name == s && !d.weak
  bounds _ := false

instance (exe lib : Main.DynImage) : Decidable (Main.DynNamesFresh exe lib) := by
  unfold Main.DynNamesFresh; infer_instance

/-! ## The programs -/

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

def libBase : Nat := 0x7f0000000000

/-- The two images of `exeSrc` and `libSrc`, with their foreign
components and export lists. -/
def images (exeSrc libSrc : String) (exeForeign : List Component) (exeExports libExports : List String) :
    IO (Main.DynImage × Main.DynImage) := do
  let pe ← parse exeSrc
  let pl ← parse libSrc
  let oe ← compile "e1" pe
  let ol ← compile "l1" pl
  return ({ units := [(opts "e1", pe)], bases := [basesFrom oe 0x401000], foreign := exeForeign,
            exports := exeExports },
          { units := [(opts "l1", pl)], bases := [basesFrom ol libBase], foreign := [], exports := libExports })

def T : LeanCFrontend.Target := LeanCFrontend.Target.x86_64_linux

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The definitions of the joint components whose names satisfy `p`, with
their component index and binding. -/
def defsWhere (cs : List Component) (p : String → Bool) : List (Nat × String × Bool) :=
  cs.zipIdx.flatMap fun (c, j) => (c.defs.filter (p ·.name)).map fun d => (j, d.name, d.weak)

/-- The units defining the external function `s` after resolution, by index. -/
def funDefUnits (L : C.Linked) (s : String) : List Nat := (L.funDefs ⟨none, s⟩).map (·.1)

/-- The statement's resolution with no inline choice. -/
def resolved (src : C.Linked) (D : C.Images) (LE : C.LinkEnv) : C.Linked :=
  (src.demoteLosers D).resolveWith LE VerifiedCC.C.SemTestsLinkAttrs.noInl

/-- The compiled objects of both images. -/
def objs (exe lib : Main.DynImage) : IO (List Backend.X64.Object × List Backend.X64.Object) :=
  match exe.units.mapM (fun u => compileObj u.1 u.2), lib.units.mapM (fun u => compileObj u.1 u.2) with
  | .ok oE, .ok oL => pure (oE, oL)
  | _, _ => throw (IO.userError "compile")

/-! ## musl's `_init` and `_fini` -/

def crtExe : String := "int main(void) { return 0; }"
def crtLib : String :=
  "void _init(void) {} void _fini(void) {} int g(void) { return 3; }"

/-- **Two images' non-exported `_init` and `_fini` are four names.** -/
theorem local_crt_names : True := by
  run_tac do
    let (exe, lib) ← images crtExe crtLib [startC, crtiC] [] ["g"]
    expectEq (decide (Main.DynNamesFresh exe lib)) true
    -- the joint spellings: the executable exports nothing (`main` and the
    -- environment's return label are its own), the library `g`
    expectEq (["_init", "_fini", "main", envRetL].map (exe.ren 0), ["_init", "_fini", "g"].map (lib.ren 1))
      (["_init$0", "_fini$0", "main$0", "__vcc_env_ret$0"], ["_init$1", "_fini$1", "g"])
    -- why `$`: resolution's spelling check (`ResolveOK.symSpell`) accepts it, not `@`
    expectEq (C.symLinkOK .external (qualName 1 "_init"), C.symLinkOK .external "_init@1") (true, false)
    let N (src : C.Linked) (fs : List Component) := names src fs
    -- as written, a synthetic check (`imagesOKOn` on `rawImages`, not the admission):
    -- `foreignOne` refuses, and so does resolution: `crti`'s strong
    -- `_init` meets the library's strong stand-in (`ResolveOK.envStrong`;
    -- musl's own `_init` is a weak alias)
    let raw := Main.srcOf T (exe.units ++ lib.units)
    expectEq (imagesOKOn (rawImages exe lib) (rawEnv exe lib) raw (N raw (exe.foreign ++ lib.foreign)) [0, 1])
      [true, true, true, true, true, true, false]
    expectEq ((rawEnv exe lib).overrides "_init", raw.strongDef "_init") (true, true)
    -- jointly: admitted, and the library's definitions kept
    let src := Main.srcOf T (Main.dynUnits exe lib)
    let D := Main.dynImages exe lib
    let LE := Main.dynEnv exe lib
    expectEq (DynPremiseChecks.imagesOKClauses D LE src [0, 1]) (List.replicate 7 true)
    expectEq ((N src (Main.dynForeign exe lib)).all fun s => !(LE.undefined s && LE.overrides s)) true
    expectEq (src.units.all fun P => P.functions.toList.all fun f => C.symLinkOK f.linkage f.symbol) true
    let L' := resolved src D LE
    expectEq (["_init$1", "_fini$1", "g", "main$0"].map (funDefUnits L')) [[1], [1], [1], [0]]
    expectEq (funDefUnits L' "_init$0", LE.overrides "_init$0", LE.overrides "_init$1") ([], true, false)
    expectEq (["_init$0", "_init$1", "_fini$0", "_fini$1"].all fun s => !(LE.overrides s && src.strongDef s)) true
    -- the joint link, with the environment's return label as the executable's
    let some P := dynLink exe lib (exe.ren 0 envRetL) | throwError "dynLink: none"
    expectEq (P.wfErrors, P.imageErrors) ([], [])
    let (oE, oL) ← objs exe lib
    expectEq (defsWhere (Main.dynComps exe lib oE oL) fun n => n.startsWith "_init" || n.startsWith "_fini")
      [(2, "_init$0", false), (2, "_fini$0", false), (3, "_init$1", false), (3, "_fini$1", false)]
    -- each entry at its own address: `crti`'s in the executable, the library's in its code
    expectEq (Open.addrNat P "_init$0", Open.addrNat P "_fini$0") (some 0x400900, some 0x400908)
    let inLib (l : String) := (Open.addrNat P l).map fun a => decide (libBase ≤ a)
    expectEq (inLib "_init$1", inLib "_fini$1", inLib "g") (some true, some true, some true)
    expectEq (Open.addrNat P "_init$1" != Open.addrNat P "_fini$1") true
    expectEq (Open.addrNat P "_init", Open.addrNat P "_fini") (none, none)
    -- the library defines none of the loader's data objects, so none is listed
    expectEq (Main.dynLoaderObjs lib) []
  trivial

/-! ## The loader's data objects are the library's own -/

/-- **Only the library's own hidden definitions are listed**, qualified:
`__hwcap`, which a library unit defines and the library does not export,
is listed as `__hwcap$1`. `__malloc_replaced`, which only the executable
defines and exports, is not listed, so no loader write reaches the
executable's object; nor is `__sysinfo`, which the library defines and
exports. -/
theorem loader_objects_own : True := by
  run_tac do
    let (_, lib) ← images "int __malloc_replaced; int main(void) { return __malloc_replaced; }"
      "int __hwcap; int __sysinfo; int g(void) { return __hwcap + __sysinfo; }" [startC]
      ["main", "__malloc_replaced"] ["g", "__sysinfo"]
    expectEq (Main.dynLoaderObjs lib) ["__hwcap$1"]
  trivial

/-! ## Exported `_init` is refused -/

/-- The two images of `exeSrc` and `libSrc`, parsed and not compiled,
with their foreign components and export lists. -/
def srcImages (exeSrc libSrc : String) (exeForeign libForeign : List Component)
    (exeExports libExports : List String) : IO (Main.DynImage × Main.DynImage) := do
  let pe ← parse exeSrc
  let pl ← parse libSrc
  return ({ units := [(opts "e1", pe)], bases := [], foreign := exeForeign, exports := exeExports },
          { units := [(opts "l1", pl)], bases := [], foreign := libForeign, exports := libExports })

/-- A foreign `crti` defining `_init` only. -/
def crtiInitC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x400900 8 [("_init", 0)]]
  defs := [{ name := "_init" }]

/-- **An exported `_init` of both images is refused** (the ruling on
review P1.1): an exported init or fini name of both images is
refused by `ImagesOK.foreignOne`, a completeness limit. The executable's
foreign `crti`-like component defines `_init` and the executable exports
it; a checked unit of the library defines `_init` (a plain strong
definition) and the library exports it, as the pinned `libc.so`'s
`.dynsym` does. Both keep the spelling `_init`, so a foreign definition
of image `0` meets a unit definition of image `1`. The units are parsed,
not compiled. -/
theorem exported_init_refused : True := by
  run_tac do
    let (exe, lib) ← srcImages crtExe "void _init(void) {} int g(void) { return 3; }" [startC, crtiInitC] []
      ["main", "_init"] ["g", "_init"]
    expectEq (exe.ren 0 "_init", lib.ren 1 "_init") ("_init", "_init")
    let cl := DynPremiseChecks.imagesOKClauses (Main.dynImages exe lib) (Main.dynEnv exe lib)
      (Main.srcOf T (Main.dynUnits exe lib)) [0, 1]
    expectEq cl[6]? (some false)
    expectEq cl [true, true, true, true, true, true, false]
  trivial

/-! ## The domain restrictions refuse -/

/-- The storage-class specifier that `kE` spells (C17 6.7.1p1), written so that
the keyword does not appear in Lean source. It does not always give
external linkage: a declaration with it of an identifier that a prior
visible declaration gives internal linkage, such as a file-scope
`static int x;`, has internal linkage (6.2.2p4). -/
def kE : String := "ext" ++ "ern"

/-- A foreign component with definitions and no pieces. -/
def fc (defs : List SymDef) : Component := { relro := [], foreign := true, pieces := [], defs }

instance (exe lib : Main.DynImage) : Decidable (Main.DynNoInlineOnly exe lib) := by
  unfold Main.DynNoInlineOnly; infer_instance

/-- **`DynNamesFresh` fails for a name containing `$`**, on its own: an
object whose assembler name is `a$b` (`__asm__("a$b")`), and,
separately, a foreign component of the library defining `a$b`. Both
images are parsed, not compiled or linked, and every other name of them
is free of `$`. -/
theorem refused_fresh : True := by
  run_tac do
    let (exe, lib) ← srcImages crtExe "int x __asm__(\"a$b\") = 1; int g(void) { return x; }" [startC] []
      ["main"] ["g"]
    expectEq (decide (Main.DynNamesFresh exe lib)) false
    expectEq ((exe.names ++ lib.names).filter fun s => '$' ∈ s.toList).eraseDups ["a$b"]
    let (exe, lib) ← srcImages crtExe "int g(void) { return 3; }" [startC] [fc [{ name := "a$b" }]]
      ["main"] ["g"]
    expectEq (decide (Main.DynNamesFresh exe lib)) false
    -- the control: the same images without the foreign definition are fresh
    let (exe, lib) ← srcImages crtExe "int g(void) { return 3; }" [startC] [] ["main"] ["g"]
    expectEq (decide (Main.DynNamesFresh exe lib)) true
  trivial

/-- **`DynNamesFresh` fails for a `$` only in a foreign component's
external names**: the library's foreign component references `a$b`
(`extSyms := ["a$b"]`) and defines nothing, and no definition of either
image holds a `$`. So `DynImage.names` reads `extSyms`. The images are
parsed, not compiled or linked. -/
theorem refused_fresh_extSyms : True := by
  run_tac do
    let extC : Component := { relro := [], foreign := true, pieces := [], defs := [], extSyms := ["a$b"] }
    let (exe, lib) ← srcImages crtExe "int g(void) { return 3; }" [startC] [extC] ["main"] ["g"]
    expectEq ((exe.foreign ++ lib.foreign).all fun c => c.defs.all fun d => '$' ∉ d.name.toList) true
    expectEq (decide (Main.DynNamesFresh exe lib)) false
    expectEq ((exe.names ++ lib.names).filter fun s => '$' ∈ s.toList).eraseDups ["a$b"]
  trivial

/-- **`DynNoInlineOnly` fails for an inline-only definition** (C17
6.7.4p7): the library's `inline int f(void) { return 1; }`, whose every
file-scope declaration has `inline` and no storage-class specifier, is
an inline definition, which provides no external definition of `f`. The
images are parsed, not compiled or linked. The control, the same unit
with a declaration of `f` with the storage-class specifier `kE`
added, makes the definition external, and the premise holds. -/
theorem refused_inline : True := by
  run_tac do
    let (exe, lib) ← srcImages crtExe "inline int f(void) { return 1; } int g(void) { return f(); }" [startC] []
      ["main"] ["g"]
    expectEq (decide (Main.DynNoInlineOnly exe lib)) false
    let (exe, lib) ← srcImages crtExe
      (kE ++ " int f(void); inline int f(void) { return 1; } int g(void) { return f(); }") [startC] [] ["main"] ["g"]
    expectEq (decide (Main.DynNoInlineOnly exe lib)) true
  trivial

/-! ## An exported name interposes -/

def ipExe : String := "int f(void) { return 1; } int main(void) { return f(); }"
def ipLib : String := "int f(void) { return 2; } int g(void) { return f(); }"

/-- **An exported name both images define binds to the executable's.** -/
theorem exported_interposes : True := by
  run_tac do
    let (exe, lib) ← images ipExe ipLib [startC] ["f"] ["f", "g"]
    expectEq (decide (Main.DynNamesFresh exe lib)) true
    expectEq (exe.ren 0 "f", lib.ren 1 "f", lib.ren 1 "g") ("f", "f", "g")
    let src := Main.srcOf T (Main.dynUnits exe lib)
    let D := Main.dynImages exe lib
    let LE := Main.dynEnv exe lib
    expectEq (DynPremiseChecks.imagesOKClauses D LE src [0, 1]) (List.replicate 7 true)
    let L' := resolved src D LE
    expectEq (funDefUnits L' "f", funDefUnits L' "g") ([0], [1])
    let some P := dynLink exe lib (exe.ren 0 envRetL) | throwError "dynLink: none"
    expectEq (P.wfErrors, P.imageErrors) ([], [])
    let (oE, oL) ← objs exe lib
    -- the library's `f` demoted, the executable's strong
    expectEq (defsWhere (Main.dynComps exe lib oE oL) (· == "f")) [(0, "f", false), (2, "f", true)]
    expectEq ((Open.addrNat P "f").map fun a => decide (a < libBase)) (some true)
  trivial

/-! ## A hidden name is the image's, whatever the list says -/

def hidExe : String := "int h(void) { return 1; } int main(void) { return h(); }"
def hidLib : String :=
  "__attribute__((visibility(\"hidden\"))) int h(void) { return 4; } int g(void) { return h(); }"

/-- **A hidden definition the list claims is exported is qualified.** -/
theorem hidden_listed_is_local : True := by
  run_tac do
    let (exe, lib) ← images hidExe hidLib [startC] ["h"] ["g", "h"]
    expectEq (decide (Main.DynNamesFresh exe lib)) true
    expectEq (lib.hidden "h", lib.exported "h", lib.ren 1 "h", exe.ren 0 "h") (true, false, "h$1", "h")
    -- as written (every name exported), a synthetic check (`imagesOKOn` on `rawImages`,
    -- not the admission): the shared hidden `h` fails the `shared` clause
    let raw := Main.srcOf T (exe.units ++ lib.units)
    expectEq ((imagesOKOn (rawImages exe lib) (rawEnv exe lib) raw (names raw []) [0, 1])[1]?) (some false)
    let src := Main.srcOf T (Main.dynUnits exe lib)
    let D := Main.dynImages exe lib
    let LE := Main.dynEnv exe lib
    expectEq (DynPremiseChecks.imagesOKClauses D LE src [0, 1]) (List.replicate 7 true)
    let L' := resolved src D LE
    expectEq (funDefUnits L' "h", funDefUnits L' "h$1", funDefUnits L' "g") ([0], [1], [1])
    let some P := dynLink exe lib (exe.ren 0 envRetL) | throwError "dynLink: none"
    expectEq (P.wfErrors, P.imageErrors) ([], [])
    let (oE, oL) ← objs exe lib
    -- no demotion: two names
    expectEq (defsWhere (Main.dynComps exe lib oE oL) (·.startsWith "h")) [(0, "h", false), (2, "h$1", false)]
    expectEq ((Open.addrNat P "h$1").map fun a => decide (libBase ≤ a)) (some true)
  trivial

end VerifiedCC.Compile.DynLocalTests
