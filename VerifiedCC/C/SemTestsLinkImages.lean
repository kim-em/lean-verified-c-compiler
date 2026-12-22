/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkImages
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# Regression tests of the C semantics: binding across images

Tests of `Linked.demoteLosers` and `Linked.ImagesOK`
(`VerifiedCCSpec/C/LinkImages.lean`; docs/C-SEMANTICS.md, *Binding
across images*), on an executable (image 0) and a library (image 1). The
interposition tests resolve the demoted units (`Linked.resolveWith`),
check which unit's definition survives, and look the called name up in
the resolved link (not the callee in the resolved body); the
refusal tests show that a link lacking one admission fact has no
`ImagesOK`.

* `interpose_strong`: the executable's strong `f` serves the library's
  call of `f`, and the library's own strong `f` is dropped; without the
  demotion both definitions would stay (`no_demotion_two_defs`);
* `interpose_weak_first`: an earlier image's weak `f` prevails over a
  later image's strong one, which a strong-first rule would not give;
* `winner_in_library`: with three images, the first library's strong `f`
  wins over its own weak one and over the second library's;
* `alias_loser_demoted`, `alias_loser_binding`: a losing object alias
  becomes weak, its spelling reaches the executable's object, and its
  target keeps the library's; `fun_alias_demoted`,
  `fun_alias_target_kept`: a losing function alias becomes weak and is
  dropped, and its target's definition survives;
* `address_init_winner`: a library's `int *p = &x;` names `x` in both
  forms of the initialiser, and `x` resolves to the executable's;
* refusals of `ImagesOK`: an unexported shared name
  (`unexported_refused`), a hidden or common entry of a shared name
  (`shared_hidden_refused`, `shared_common_refused`), a reference to
  another image's unexported name (`cross_unexported_refused`), a hidden
  reference across images (`cross_hidden_refused`), a duplicate strong
  definition inside the losing image (`loser_duplicate_refused`), an
  object or function alias whose target loses
  (`alias_target_loses_refused`, `fun_alias_target_loses_refused`), an
  environment override of a name two images define
  (`env_override_refused`), a foreign definition competing across images
  (`foreign_refused`), and units out of lookup order (`unsorted_refused`);
* the static descriptor: `single_unchanged`, and `single_resolves`, a
  valid one-image link resolved through `resolvesIn_single`.

No test yet resolves a multi-image link through `Linked.ResolvesIn` to
the end (a `ResolveOK` witness) or checks startup bytes; the positive
tests inspect `resolveWith` of the demoted units.
-/

namespace VerifiedCC.C.SemTestsLinkImages

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs

/-! ### Fixtures -/

/-- The direct call `f()`, with `f` of type `int (void)` decaying to a
pointer. -/
def callFn (s : String) : Ast.Expr :=
  ex (.call (.mk (.conv .functionDecay (.mk (.var (.global s)) fnTy .lvalue default) false false []) fnPtrTy .rvalue
    default) #[] mainTy false)

/-- `int g(void) { return f(); }` -/
def gCallsF : FunctionDecl :=
  { fd "g" .external .external (some { mainRet0 with body := .ret (some (callFn "f")) }) with type := mainTy }

/-- `int f(void);` -/
def fDecl : FunctionDecl := { fd "f" .external .none none with type := mainTy }

/-- The executable: `int f(void) { return 1; }`, weak or not, and
`int main(void) { return f(); }`. -/
def exeUnit (weak : Bool) : Program :=
  unitOf #[] #[fDef 1 weak, mainFd { mainRet0 with body := .ret (some (callFn "f")) }]

/-- The library: `int f(void) { return 2; }`, weak or not, and a second
unit of `g`, which calls `f`. -/
def libDef (weak : Bool) : Program := unitOf #[] #[fDef 2 weak]

def libCall : Program := unitOf #[] #[fDecl, gCallsF]

/-- Executable (unit 0), library (units 1 and 2). -/
def LExeLib (exeWeak libWeak : Bool) : Linked := LOf [exeUnit exeWeak, libDef libWeak, libCall]

/-- Unit 0 is image 0, the others image 1; every image exports every
name; no foreign definition. -/
def imgs : Images where
  image u := if u == 0 then 0 else 1
  exports _ _ := true
  foreign _ _ := false

/-- The units of the definitions of `f` after demotion and resolution. -/
def fDefUnits (D : Images) (L : Linked) : List Nat :=
  defUnits LinkEnv.plain noInl (L.demoteLosers D) ⟨none, "f"⟩

/-- The demoted and resolved units. -/
def res (D : Images) (L : Linked) : Linked := (L.demoteLosers D).resolveWith LinkEnv.plain noInl

/-! ### Interposition -/

/-- **The executable's strong `f` serves the library's call**: only unit
0's definition survives, and `g`'s `f` in unit 2 is the block of `main`'s
`f` in unit 0. -/
theorem interpose_strong :
    fDefUnits imgs (LExeLib false false) = [0] ∧
      (res imgs (LExeLib false false)).resolve 2 "f" = (res imgs (LExeLib false false)).resolve 0 "f" ∧
      ((res imgs (LExeLib false false)).resolve 0 "f").isSome := by
  decide

/-- Control: resolution of the same units without the demotion keeps both
strong definitions (a static link refuses them). -/
theorem no_demotion_two_defs :
    defUnits LinkEnv.plain noInl (LExeLib false false) ⟨none, "f"⟩ = [0, 1] := by
  decide

/-- **The earlier image prevails, weak or not**: the executable's weak
`f` serves the library, whose strong `f` is dropped; a rule that the
strong definition prevails would keep unit 1's. -/
theorem interpose_weak_first :
    fDefUnits imgs (LExeLib true false) = [0] ∧
      (res imgs (LExeLib true false)).resolve 2 "f" = (res imgs (LExeLib true false)).resolve 0 "f" := by
  decide

/-! ### Aliases -/

/-- `int __environ = 0;` and its alias `_environ`. -/
def envObj (s : String) : GlobalVar := { gv s .external .definition with
  init := some { typed := .scalar (ex (.intConst 0)), flat := #[.int 4 0] } }

def envAlias : GlobalVar := { gv "_environ" .external .definition with attrs := { aliasOf := some "__environ" } }

/-- The executable defines `_environ`; the library `__environ` and the
alias `_environ` of it. -/
def LEnv : Linked := LOf [unitOf #[envObj "_environ"] #[], unitOf #[envObj "__environ", envAlias] #[]]

/-- The weak flags of unit `u`'s objects after demotion. -/
def weakObjs (D : Images) (L : Linked) (u : Nat) : List (String × Bool) :=
  (((L.demoteLosers D).units[u]?).map fun P => P.globals.toList.map fun g => (g.symbol, g.attrs.weak)).getD []

/-- **A losing alias is demoted**: the library's `_environ` loses to the
executable's and becomes weak, while `__environ`, which only the library
defines, stays strong and keeps its definition (`alias_loser_binding`
checks what each spelling reaches). -/
theorem alias_loser_demoted :
    weakObjs imgs LEnv 0 = [("_environ", false)] ∧
      weakObjs imgs LEnv 1 = [("__environ", false), ("_environ", true)] ∧
      ((res imgs LEnv).objDefs ⟨none, "__environ"⟩).map (·.1) = [1] := by
  decide

/-- `int malloc(void)` in the executable; the library's `__libc_malloc`
and its alias `malloc`. -/
def mallocExe : FunctionDecl := { fDef 1 false with name := "malloc", symbol := "malloc" }

def libcMalloc : FunctionDecl := { fDef 2 false with name := "__libc_malloc", symbol := "__libc_malloc" }

def mallocAlias : FunctionDecl :=
  { fd "malloc" .external .external none with type := mainTy, attrs := { aliasOf := some "__libc_malloc" } }

def LMalloc : Linked := LOf [unitOf #[] #[mallocExe], unitOf #[] #[libcMalloc, mallocAlias]]

/-- **A losing function alias is demoted**: the library's `malloc` alias
becomes weak, its target `__libc_malloc` does not, and the executable's
`malloc` is the one definition of `malloc`. -/
theorem fun_alias_demoted :
    (((LMalloc.demoteLosers imgs).units[1]?).map fun P => P.functions.toList.map fun f => (f.symbol, f.attrs.weak)) =
      some [("__libc_malloc", false), ("malloc", true)] ∧
      defUnits LinkEnv.plain noInl (LMalloc.demoteLosers imgs) ⟨none, "malloc"⟩ = [0] := by
  decide

/-! ### Address initialisers -/

/-- `int *p = &x;` -/
def addrX : Ast.Expr := .mk (.addrOf (.mk (.var (.global "x")) intTy .lvalue default)) ptrTy .rvalue default

def pXInit : GlobalInit := { typed := .scalar addrX, flat := #[.addr "x" 0] }

def pX : GlobalVar := { gv "p" .external .definition with type := ptrTy, align := 8, init := some pXInit }

/-- The executable and the library each define `x`; the library's `p`
points to `x`. -/
def LAddr : Linked := LOf [unitOf #[envObj "x"] #[], unitOf #[envObj "x", pX] #[]]

/-- **An address constant names the winner**: the library's `p` names `x`
in its flattened and typed initialiser, the one surviving definition of
`x` is the executable's, and the library's `x` resolves to the
executable's block. -/
theorem address_init_winner :
    ((res imgs LAddr).units[1]?.bind fun P => (P.globals.toList.find? (·.symbol == "p")).bind fun g =>
        g.init.map fun i => (i.flat.toList, (staticScalars i.typed).flatMap exprRefs)) = some ([.addr "x" 0], ["x"]) ∧
      ((res imgs LAddr).objDefs ⟨none, "x"⟩).map (·.1) = [0] ∧
      (res imgs LAddr).resolve 1 "x" = (res imgs LAddr).resolve 0 "x" := by
  decide

/-! ### Refusals -/

/-- The executable does not export `f`. -/
def hiddenExe : Images := { imgs with exports i s := !(i == 0 && s == "f") }

/-- **A name two images define must be exported by both**. -/
theorem unexported_refused : ¬ (LExeLib false false).ImagesOK hiddenExe LinkEnv.plain := by
  intro h
  exact absurd (h.shared 0 1 _ _ "f" rfl rfl (by decide) (by decide) (by decide)).1 (by decide)

/-- The executable defines `f`, the library only calls it. -/
def LCross (vis : Option Visibility) : Linked :=
  LOf [exeUnit false, unitOf #[] #[{ fDecl with attrs := { visibility := vis } }, gCallsF]]

/-- **A reference to another image's name needs its export**. -/
theorem cross_unexported_refused : ¬ (LCross none).ImagesOK hiddenExe LinkEnv.plain := by
  intro h
  refine absurd (h.crossRef 1 _ "f" 0 _ rfl (by decide) rfl (by decide) ?_).2 (by decide)
  intro w R hw hd
  rcases w with _ | _ | w <;> simp only [LCross, LOf, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hw <;> subst hw
  · decide
  · exact absurd hd (by decide)

/-- **A hidden reference cannot bind to another image**: the library's
declaration of `f` is hidden. -/
theorem cross_hidden_refused : ¬ (LCross (some .hidden)).ImagesOK imgs LinkEnv.plain := by
  intro h
  refine absurd (h.crossRef 1 _ "f" 0 _ rfl (by decide) rfl (by decide) ?_).1 (by decide)
  intro w R hw hd
  rcases w with _ | _ | w <;> simp only [LCross, LOf, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hw <;> subst hw
  · decide
  · exact absurd hd (by decide)

/-- The executable defines `__environ`, which the library's alias
`_environ` targets. -/
def LAliasLoser : Linked := LOf [unitOf #[envObj "__environ"] #[], unitOf #[envObj "__environ", envAlias] #[]]

/-- **No alias may target a losing definition**: the library's
`_environ` would stay at the library's `__environ` while the name
`__environ` reaches the executable's. -/
theorem alias_target_loses_refused : ¬ LAliasLoser.ImagesOK imgs LinkEnv.plain := by
  intro h
  exact absurd ((h.aliasLoser 1 _ rfl).1 envAlias (by simp [unitOf]) "__environ" rfl) (by decide)

/-- A foreign object of the library defines `f`. -/
def foreignLib : Images := { imgs with foreign i s := i == 1 && s == "f" }

/-- **A foreign definition does not compete across images**: the
executable's `f` and the library's foreign one. -/
theorem foreign_refused : ¬ (LCross none).ImagesOK foreignLib LinkEnv.plain := by
  intro h
  exact absurd (h.foreignOne 1 "f" rfl 0 _ rfl (by decide)) (by decide)

/-- The library's unit listed before the executable's. -/
def swapped : Images := { imgs with image u := if u == 0 then 1 else 0 }

/-- **The units come in lookup order**. -/
theorem unsorted_refused : ¬ (LExeLib false false).ImagesOK swapped LinkEnv.plain := by
  intro h
  exact absurd (h.sorted 0 1 (by decide) (by decide)) (by decide)

/-- The library's two units each define `f` strongly. -/
def LLoserDup : Linked := LOf [exeUnit false, libDef false, unitOf #[] #[fDef 3 false]]

/-- **A duplicate inside a losing image is refused**: both of the
library's strong `f` would be demoted and dropped, hiding the duplicate
its own static link rejects. -/
theorem loser_duplicate_refused : ¬ LLoserDup.ImagesOK imgs LinkEnv.plain := by
  intro h
  exact h.loserOne 1 2 _ _ "f" rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A hidden definition of `f` in the library. -/
def hidUnit : Program := unitOf #[] #[{ fDef 2 false with attrs := { visibility := some .hidden } }]

def LHiddenDef : Linked := LOf [exeUnit false, hidUnit, libCall]

/-- **A name two images define has default visibility everywhere**, even
when both export it. -/
theorem shared_hidden_refused : ¬ LHiddenDef.ImagesOK imgs LinkEnv.plain := by
  intro h
  exact absurd ((h.shared 0 1 _ _ "f" rfl rfl (by decide) (by decide) (by decide)).2 hidUnit
    (by simp [LHiddenDef, LOf])) (by decide)

/-- A common `x` in the library, which the executable also defines. -/
def comUnit : Program := unitOf #[{ envObj "x" with common := true }] #[]

def LCommon : Linked := LOf [unitOf #[envObj "x"] #[], comUnit]

/-- **A name two images define is not a common symbol**. -/
theorem shared_common_refused : ¬ LCommon.ImagesOK imgs LinkEnv.plain := by
  intro h
  exact absurd ((h.shared 0 1 _ _ "x" rfl rfl (by decide) (by decide) (by decide)).2 comUnit
    (by simp [LCommon, LOf])) (by decide)

/-- The library's function alias `h` of its `f`, which loses to the
executable's. -/
def hAliasF : FunctionDecl :=
  { fd "h" .external .external none with type := mainTy, attrs := { aliasOf := some "f" } }

def LFunAliasLoser : Linked := LOf [exeUnit false, unitOf #[] #[fDef 2 false, hAliasF]]

/-- **No function alias may target a losing definition**. -/
theorem fun_alias_target_loses_refused : ¬ LFunAliasLoser.ImagesOK imgs LinkEnv.plain := by
  intro h
  exact absurd ((h.aliasLoser 1 _ rfl).2 hAliasF (by simp [unitOf]) "f" rfl) (by decide)

/-- Weak `f` in both images. -/
def LWeakBoth : Linked := LOf [exeUnit true, libDef true, libCall]

/-- **A name the environment overrides is defined in one image only**. -/
theorem env_override_refused : ¬ LWeakBoth.ImagesOK imgs (overEnv "f") := by
  intro h
  exact absurd (h.envOne "f" rfl 0 1 _ _ rfl rfl (by decide) (by decide)) (by decide)

/-! ### A winner in a library -/

/-- Three images: the executable only calls `f`; the first library has a
weak `f` and a strong `f` in two units; the second library a strong `f`. -/
def three : Images where
  image u := if u == 0 then 0 else if u ≤ 2 then 1 else 2
  exports _ _ := true
  foreign _ _ := false

def LThree : Linked :=
  LOf [unitOf #[] #[fDecl, mainFd { mainRet0 with body := .ret (some (callFn "f")) }],
    libDef true, unitOf #[] #[fDef 3 false], unitOf #[] #[fDef 4 false]]

/-- **Inside the winning image the static rule holds**: the first
library's strong `f` (unit 2) is the program's, over its own weak one and
the second library's strong one, and `main`'s call reaches it. -/
theorem winner_in_library :
    fDefUnits three LThree = [2] ∧ (res three LThree).resolve 0 "f" = (res three LThree).resolve 2 "f" := by
  decide

/-- **The losing alias's spelling reaches the executable's object**: the
library's `_environ` resolves to the executable's `_environ`, and its
`__environ` to its own object. -/
theorem alias_loser_binding :
    (res imgs LEnv).resolve 1 "_environ" = (res imgs LEnv).resolve 0 "_environ" ∧
      ((res imgs LEnv).resolve 1 "__environ").isSome ∧
      (res imgs LEnv).resolve 1 "__environ" ≠ (res imgs LEnv).resolve 0 "_environ" := by
  decide

/-- **A losing function alias leaves its target**: `__libc_malloc` keeps
its body in the library. -/
theorem fun_alias_target_kept :
    defUnits LinkEnv.plain noInl (LMalloc.demoteLosers imgs) ⟨none, "__libc_malloc"⟩ = [1] := by
  decide

/-! ### The static descriptor -/

/-- The static descriptor demotes nothing. -/
theorem single_unchanged : (LExeLib false false).demoteLosers Images.single = LExeLib false false :=
  demoteLosers_single _

/-- **A valid one-image link resolves across images as it does
statically**: the alias link of `SemTestsLinkAttrs.alias_resolves`. -/
theorem single_resolves : LAl.ResolvesIn Images.single LinkEnv.plain LAl' :=
  resolvesIn_single.2 alias_resolves

end VerifiedCC.C.SemTestsLinkImages
