/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkImages
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# Regression tests of the C semantics: binding across images

Definitions-only tests of `Linked.bindImages` and `Linked.ResolvesIn`
(`VerifiedCCSpec/C/LinkImages.lean`; docs/C-SEMANTICS.md, *Binding
across images*), on an executable (image 0) and a library (image 1):

* `interpose_strong`: the executable's strong `f` serves the library's
  dynamic call of `f`; the library's own strong `f` stays, renamed;
* `interpose_weak`: the same with the library's `f` weak;
* `bound_inside`: an unlisted name (no dynamic reference) is bound inside
  the library, definition and call renamed together;
* `env_first`: a library linked on its own, whose environment's
  executable defines `f` first: the library's dynamic call names `f`,
  which no unit defines any more;
* `unexported_skipped`: an executable definition the executable does not
  export is not the program's;
* `alias_follows_own`: an alias binds to its own image's target, so
  after interposition a listed spelling and an unlisted alias of one
  library object name two objects (the split I4 refuses on the image);
* `single_unchanged`, `single_resolves`: one image binds nothing;
* `fresh_refused`: a renamed entity's name must be fresh.
-/

namespace VerifiedCC.C.SemTestsLinkImages

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs

/-! ### Fixtures -/

/-- `f();` with `f` of type `int (void)`. -/
def callF : Stmt := .ret (some (ex (.call (ex (.var (.global "f"))) #[] mainTy false)))

/-- `int f(void);` -/
def fDecl : FunctionDecl := { fd "f" .external .none none with type := mainTy }

/-- `int g(void) { return f(); }` -/
def gCallsF : FunctionDecl := { fd "g" .external .external (some { mainRet0 with body := callF }) with type := mainTy }

/-- The executable: `int f(void) { return 1; } int main(void) { return f(); }`. -/
def exeUnit : Program := unitOf #[] #[fDef 1 false, mainFd { mainRet0 with body := callF }]

/-- The library: its own `f` (returning 2), weak or strong, and `g`, which calls `f`. -/
def libUnit (weak : Bool) : Program := unitOf #[] #[fDef 2 weak, gCallsF]

def LExeLib (weak : Bool) : Linked := LOf [exeUnit, libUnit weak]

/-- Unit 0 is the executable, unit 1 the library; every image exports
what it defines; `f` is dynamic in the library iff `dyn`. -/
def imgs (dyn : Bool) : Images where
  image u := u
  exports _ _ := true
  dynamic i s := dyn && i == 1 && s == "f"
  envFirst _ := false
  localName i s := s ++ "@" ++ toString i

/-- The symbols of the definitions of unit `u`, after binding. -/
def defSyms (D : Images) (L : Linked) (u : Nat) : List String :=
  (((L.bindImages D).units[u]?).map fun P =>
    (P.functions.toList.filter (·.definition != .none)).map (·.symbol)).getD []

/-- The globals the body of `g` refers to in unit `u`, after binding. -/
def gRefs (D : Images) (L : Linked) (u : Nat) : List String :=
  (((L.bindImages D).units[u]?).bind fun P =>
    (P.functions.toList.find? (fun f => f.symbol == "g")).bind fun f => f.body.map fun b => stmtRefs b.body).getD []

/-! ### Interposition -/

/-- **The executable's strong `f` serves the library's dynamic call**:
the library's own strong `f` is renamed `f@1`, and `g` still calls `f`,
which is the executable's definition. -/
theorem interpose_strong :
    defSyms (imgs true) (LExeLib false) 0 = ["f", "main"] ∧
      defSyms (imgs true) (LExeLib false) 1 = ["f@1", "g"] ∧
      gRefs (imgs true) (LExeLib false) 1 = ["f"] := by
  decide

/-- The same for a weak library definition. -/
theorem interpose_weak :
    defSyms (imgs true) (LExeLib true) 1 = ["f@1", "g"] ∧ gRefs (imgs true) (LExeLib true) 1 = ["f"] := by
  decide

/-- **A name the library binds inside**: with no dynamic reference to
`f`, the library's definition and its call are renamed together, so
`g` calls the library's own `f`. -/
theorem bound_inside :
    defSyms (imgs false) (LExeLib false) 1 = ["f@1", "g"] ∧ gRefs (imgs false) (LExeLib false) 1 = ["f@1"] := by
  decide

/-- The library on its own, whose environment's executable defines `f`
ahead of it. -/
def envImgs : Images := { imgs true with image _ := 1, envFirst s := s == "f" }

/-- **The environment's definition comes first**: the library's `f` is
renamed and its dynamic call names `f`, which no unit defines any more,
so it is a call out. -/
theorem env_first :
    defSyms envImgs (LOf [libUnit false]) 0 = ["f@1", "g"] ∧ gRefs envImgs (LOf [libUnit false]) 0 = ["f"] := by
  decide

/-- The executable does not export `f`. -/
def hiddenExe : Images := { imgs true with exports i s := !(i == 0 && s == "f") }

/-- **An unexported definition is not the program's**: the library's own
`f` is the program's, and the executable's is renamed `f@0` (its own
call of it, bound inside, too). -/
theorem unexported_skipped :
    defSyms hiddenExe (LExeLib false) 0 = ["f@0", "main"] ∧ defSyms hiddenExe (LExeLib false) 1 = ["f", "g"] := by
  decide

/-! ### Aliases -/

/-- `int __environ = 0;` and its unlisted alias `_environ`. -/
def envObj : GlobalVar := { gv "__environ" .external .definition with
  init := some { typed := .scalar (ex (.intConst 0)), flat := #[.int 4 0] } }

def envAlias : GlobalVar := { gv "_environ" .external .definition with attrs := { aliasOf := some "__environ" } }

def LEnv : Linked := LOf [unitOf #[envObj] #[], unitOf #[envObj, envAlias] #[]]

/-- `__environ` is dynamic in the library, `_environ` is not. -/
def envListed : Images := { imgs false with dynamic i s := i == 1 && s == "__environ" }

/-- The symbols and alias targets of unit `u`'s objects, after binding. -/
def objsOf (D : Images) (L : Linked) (u : Nat) : List (String × Option String) :=
  (((L.bindImages D).units[u]?).map fun P => P.globals.toList.map fun g => (g.symbol, g.attrs.aliasOf)).getD []

/-- **An alias binds to its own image's target**: when the executable's
`__environ` is the program's, the library's `__environ` is renamed and
its unlisted alias `_environ` follows it, so `__environ` and `_environ`
name two objects. The linked-image check refuses such a split (I4,
docs/design/MUSL-SHARED.md); the semantics states what the loader does. -/
theorem alias_follows_own :
    objsOf envListed LEnv 1 =
      [("__environ@1", none), ("_environ", some "__environ@1"), ("__environ", none)] := by
  decide

/-! ### One image -/

/-- One image binds nothing. -/
theorem single_unchanged : (LExeLib false).bindImages Images.single = LExeLib false := by
  simp [Linked.bindImages, imagesPlain_single]

/-- Its resolutions are a static link's. -/
theorem single_resolves (L' : Linked) :
    (LExeLib false).ResolvesIn Images.single LinkEnv.plain L' ↔ (LExeLib false).Resolves LinkEnv.plain L' :=
  resolvesIn_single

/-! ### Freshness -/

/-- The library already has an entry named `f@1`. -/
def LClash : Linked := LOf [exeUnit, unitOf #[gv "f@1" .external .definition] #[fDef 2 false, gCallsF]]

/-- **A renamed entity's name must be fresh**: the binding's facts fail
when the library already names `f@1`. -/
theorem fresh_refused : ¬ LClash.ImagesOK (imgs true) := by
  intro h
  have := h.fresh 1 _ rfl "f" (by decide) (by decide)
    (unitOf #[gv "f@1" .external .definition] #[fDef 2 false, gCallsF]) (by simp [LClash, LOf])
  exact this (by decide)

end VerifiedCC.C.SemTestsLinkImages
