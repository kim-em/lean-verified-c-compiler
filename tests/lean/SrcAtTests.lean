/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.C.SemTestsCommonRewrite
import Driver.CLinkCheck

/-!
# The statements' linked source `srcAt`, over AST units (issue #1076)

Tests of `Main.srcAt` (docs/design/COMMONS.md, section 3) over source
units and foreign components, the intake still refusing commons (the
checked C replays are PR 4's):

* **the retained entity with no direct use**: unit A defines the common
  `x` and never names it, declares `extern int *p;` and reads `*p`;
  foreign code has `int x = 7;` (and `int *p = &x;`). The foreign
  regular `x` overrides A's common (`retained_overridden`), and `x`
  survives as a symbol of `srcAt` (`retained_syms`) and as an object of
  the interface `Open.ifaceOf (srcAt …)` (`retained_objs`). Without the
  foreign `x`, the common is A's own definition, still an interface
  object (`retained_own_objs`). The read of `*p` giving 7 is not tested
  here: it needs the loaded image's startup memory of a foreign
  initialiser, which the checked replay of PR 4 provides;
* **`(srcAt …).WF`, by the link check `wfCheck`, on the rewritten
  AST**: unit A has the common `x`; unit B declares `x` hidden and uses
  it; foreign code defines `int x = 7;`. Under `srcJ` A defines `x`, so
  the check passes (a `#guard`; `hidden_srcJ_def`); under `srcAt` the
  foreign `x` overrides A's common, which becomes a declaration, so B's
  used hidden declaration has no definition among the units
  (`Linked.WF.visDef`): the check fails (a `#guard`) and the units do
  not link (`hidden_srcAt_not_WF`). The default-visibility
  control passes (`default_srcAt_wf`). `wfCheck` is sound
  (`Driver.CLinkCheck.wfCheck_sound`), so `default_srcAt_WF` is the
  statements' premise itself.
-/

namespace VerifiedCC.Main.SrcAtTests

open VerifiedCC.Target LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsCommonRewrite

/-- The options of a test unit with tag `t`. -/
def o (t : String) : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := t, profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

/-- `int *` -/
def ptrTy : QualType := .mk (.pointer intTy) {} none

/-- `int g(void) { return *p; }` -/
def readP : FunctionDecl :=
  { fd "g" .external .external (some { mainRet0 with
      body := .ret (some (.mk (.deref (.mk (.var (.global "p")) ptrTy .rvalue default) false) intTy .lvalue default)) })
    with type := mainTy }

/-- `extern int *p;` -/
def gpDecl : GlobalVar := { gv "p" .external .declaration with type := ptrTy, align := 8 }

/-- Unit A: the common `int x;`, never named, and `extern int *p;`, read through. -/
def uR : List (Compile.Opts × Ast.Program) := [(o "u1", unitOf #[gx, gpDecl] #[readP])]

/-- Foreign `int x = 7;` and `int *p = &x;`, in one `.data` piece. -/
def fXP : Link.Component where
  relro := []
  foreign := true
  pieces := [Link.opaquePiece .data 0x2000 16 [("x", 0), ("p", 8)]]
  defs := [{ name := "x", func := false, size := 4 }, { name := "p", func := false, size := 8 }]

theorem retained_overridden : overriddenCommons uR [fXP] = ["x"] := by decide +kernel

theorem retained_syms : ⟨none, "x"⟩ ∈ (srcAt Target.x86_64_linux uR [fXP]).syms :=
  List.elem_iff.mp (by decide +kernel)

theorem retained_objs : ("x", 4, 4) ∈ (Open.ifaceOf (srcAt Target.x86_64_linux uR [fXP]) ["u1"]).objs :=
  List.elem_iff.mp (by decide +kernel)

/-- The control: with no foreign `x`, nothing is overridden, and the
common is A's definition: a symbol, but no object of the environment in
the interface. -/
theorem retained_own_overridden : overriddenCommons uR [] = [] := by decide +kernel

theorem retained_own_syms : ⟨none, "x"⟩ ∈ (srcAt Target.x86_64_linux uR []).syms :=
  List.elem_iff.mp (by decide +kernel)

theorem retained_own_objs : (Open.ifaceOf (srcAt Target.x86_64_linux uR []) ["u1"]).objs.any (·.1 == "x") = false := by
  decide +kernel

/-! ## `wfCheck` on the rewritten AST -/

/-- `int h(void) { return x; }` -/
def readX : FunctionDecl :=
  { fd "h" .external .external (some { mainRet0 with body := .ret (some (ex (.var (.global "x")))) }) with
    type := mainTy }

/-- Unit A: `int x;` (common); unit B: `extern int x;` with the
visibility `vis`, read by `h`. -/
def uH (vis : Option Visibility) : List (Compile.Opts × Ast.Program) :=
  [(o "u1", unitOf #[gx] #[]),
   (o "u2", unitOf #[{ gv "x" .external .declaration with attrs := { visibility := vis } }] #[readX])]

/-- Foreign `int x = 7;`. -/
def fX7 : Link.Component where
  relro := []
  foreign := true
  pieces := [Link.opaquePiece .data 0x2000 4 [("x", 0)]]
  defs := [{ name := "x", func := false, size := 4 }]

theorem hidden_overridden : overriddenCommons (uH (some .hidden)) [fX7] = ["x"] := by decide +kernel

/- Under `srcJ`, A's common defines `x`: B's hidden use links. (The
checker's verdicts on the hidden cases are evaluated, `#guard`; the kernel
does not reduce its hidden-visibility path, so the refusal is also
proved of the proposition, `hidden_srcAt_not_WF`.) -/
#guard Driver.CLinkCheck.wfCheck (srcJ Target.x86_64_linux (uH (some .hidden)))

/- **Under `srcAt` the foreign `x` wins**: A's common is a declaration,
and B's used hidden declaration has no definition among the units. -/
#guard !Driver.CLinkCheck.wfCheck (srcAt Target.x86_64_linux (uH (some .hidden)) [fX7])

theorem hidden_srcAt_not_WF : ¬ (srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).WF := fun h => by
  have hm : (⟨none, "x"⟩ : C.Sym) ∈ (srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).syms :=
    List.elem_iff.mp (by decide +kernel)
  have h1 : ((srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).objDefs ⟨none, "x"⟩).isEmpty = true := by
    decide +kernel
  have h2 : ((srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).funDefs ⟨none, "x"⟩).isEmpty = true := by
    decide +kernel
  rcases h.visDef _ hm rfl (by decide +kernel) with hv | hv
  · exact hv (List.isEmpty_iff.mp h1)
  · exact hv (List.isEmpty_iff.mp h2)

/-- The same units under `srcJ` meet `visDef` at `x`: A defines it. -/
theorem hidden_srcJ_def : ((srcJ Target.x86_64_linux (uH (some .hidden))).objDefs ⟨none, "x"⟩).isEmpty = false := by
  decide +kernel

/-- The control: B's declaration of default visibility binds to the
foreign definition. -/
theorem default_srcAt_wf : Driver.CLinkCheck.wfCheck (srcAt Target.x86_64_linux (uH none) [fX7]) = true := by
  decide +kernel

theorem default_srcAt_WF : (srcAt Target.x86_64_linux (uH none) [fX7]).WF :=
  Driver.CLinkCheck.wfCheck_sound default_srcAt_wf

end VerifiedCC.Main.SrcAtTests
