/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Iface.MxAt
import VerifiedCC.C.SemTestsCommonRewrite

/-!
# Tests of the interface facts at the source the link resolves

`VerifiedCC.Proof.Iface.MxAt` proves `IfaceMx` and `CommEnv` at
`ifaceOf (srcAt ..)`. The tests check, on small fixtures, the facts of
`srcAt` its `CommEnv` proof reads:

* **a foreign strong regular `x`** beside our common `int x;`: `x` is
  overridden (`fx_overridden`), so `srcAt` defines no object `x`
  (`fx_objDefs`) and the interface lists our `x` with its own size and
  alignment (`fx_objs`, `CommEnv.env`). The contributions have one strong
  `x` (`fx_oneStrong`, the premise `OneStrong`);
* **a foreign weak `x`**: the common wins (C17 6.9.2p2 as GNU links
  commons; docs/design/COMMONS.md), nothing is overridden
  (`fxw_overridden`), `x` stays our definition (`fxw_objDefs`) and is no
  object of the environment (`fxw_objs`);
* **our own `int x = 7;`** beside the foreign strong `x`: two strong
  contributions (`dup_strong`), which `OneStrong` excludes and a
  successful link refuses; the common is not overridden either way
  (`dup_overridden`);
* **two commons of different alignments** and no strong row: neither is
  rewritten (`two_decls`, `srcAtRw_keep`), `objDefs` keeps the first
  (`two_objDefs`), and the storage is the commons', of the largest
  alignment (`two_resolution`). Such a link is not well formed
  (`C.Linked.WF.commons` asks the commons of a symbol for one alignment),
  which is why `commEnv_at` reads `WF` for `CommEnv.storageAlign`;
* without foreign components, `srcAt` is `srcJ` (`srcAt_nil`), and the
  common our `int x = 7;` shadows is a declaration of `srcJ`
  (`nil_shadowed`).
-/

namespace VerifiedCC.Proof.Iface.MxAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Compile
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsCommonRewrite

def o : Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- Unit A: the common `int x;`. -/
def uA : Ast.Program := unitOf #[gx] #[]

/-- Unit B: `int x = 7;`. -/
def uB : Ast.Program := unitOf #[gx7] #[]

/-- Unit C: the common `_Alignas(16) int x;`. -/
def uC : Ast.Program := unitOf #[{ gx with align := 16 }] #[]

/-- A foreign component defining the object `x`, strong or weak. -/
def fx (weak : Bool) : VerifiedCC.Target.Link.Component :=
  { foreign := true, pieces := [], relro := [], defs := [{ name := "x", weak, func := false, size := 4 }] }

abbrev srcAt (us : List (Opts × Ast.Program)) (fs : List VerifiedCC.Target.Link.Component) : C.Linked :=
  Main.srcAt LeanCFrontend.Target.x86_64_linux us fs

def strongX (us : List (Opts × Ast.Program)) (fs : List VerifiedCC.Target.Link.Component) : Nat :=
  ((Main.inputContributions us fs).filter fun x => x.2.name == "x" && x.2.form == .strong).length

theorem fx_overridden : Main.overriddenCommons [(o, uA)] [fx false] = ["x"] := by decide +kernel
theorem fx_objDefs : (srcAt [(o, uA)] [fx false]).objDefs ⟨none, "x"⟩ = [] := by decide +kernel
theorem fx_objs : ("x", 4, 4) ∈ VerifiedCC.Target.Open.objsOf (srcAt [(o, uA)] [fx false]) := by decide +kernel
theorem fx_oneStrong : strongX [(o, uA)] [fx false] = 1 := by decide +kernel

theorem fxw_overridden : Main.overriddenCommons [(o, uA)] [fx true] = [] := by decide +kernel
theorem fxw_objDefs : ((srcAt [(o, uA)] [fx true]).objDefs ⟨none, "x"⟩).map (·.2.common) = [true] := by decide +kernel
theorem fxw_objs : ("x", 4, 4) ∉ VerifiedCC.Target.Open.objsOf (srcAt [(o, uA)] [fx true]) := by decide +kernel

theorem dup_strong : strongX [(o, uA), (o, uB)] [fx false] = 2 := by decide +kernel
theorem dup_overridden : Main.overriddenCommons [(o, uA), (o, uB)] [fx false] = [] := by decide +kernel

theorem two_objDefs :
    ((srcAt [(o, uA), (o, uC)] []).objDefs ⟨none, "x"⟩).map (fun d => (d.1, d.2.common, d.2.align)) = [(0, true, 4)] := by
  decide +kernel
theorem two_decls :
    ((srcAt [(o, uA), (o, uC)] []).objDecls ⟨none, "x"⟩).map (fun d => (d.1, d.2.common, d.2.align)) =
      [(0, true, 4), (1, true, 16)] := by
  decide +kernel
theorem two_resolution :
    VerifiedCC.Target.Link.expectedResolution (Main.inputContributions [(o, uA), (o, uC)] []) "x" =
      some (.commonStorage 4 16) := by
  decide +kernel

example (us : List (Opts × Ast.Program)) : Main.srcAt LeanCFrontend.Target.x86_64_linux us [] =
    Main.srcJ LeanCFrontend.Target.x86_64_linux us := srcAt_nil _

theorem nil_shadowed :
    ((srcAt [(o, uA), (o, uB)] []).objDecls ⟨none, "x"⟩).map (fun d => (d.1, d.2.status, d.2.common)) =
      [(0, .declaration, false), (1, .definition, false)] := by
  decide +kernel

end VerifiedCC.Proof.Iface.MxAtTests
