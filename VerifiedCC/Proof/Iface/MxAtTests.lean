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
  `x` (`fx_oneStrong`) and the fixture meets `OneStrong` (`fx_OneStrong`).
  With a common of alignment 16 and an unused declaration `int x` (external linkage, no definition) of
  alignment 4, both are rows of the environment (`fx_objs_both`);
* **a foreign weak `x`**: the common wins (GNU/ELF symbol resolution: a
  common takes precedence over a weak definition; the common rule is the
  extension of C17 J.5.11 beside 6.9p5), nothing is overridden
  (`fxw_overridden`), `x` stays our definition (`fxw_objDefs`) and no row
  of the environment is named `x` (`fxw_objs`);
* **our own `int x = 7;`** beside the foreign strong `x`: two strong
  contributions (`dup_strong`), a conflict with no resolution
  (`dup_resolution`), which `OneStrong` excludes (`dup_not_OneStrong`);
  the common is not overridden (`dup_overridden`);
* **two commons of different alignments** and no strong row: neither is
  rewritten (`two_decls`, `srcAtRw_keep`), `objDefs` keeps the first
  (`two_objDefs`), and the storage is the commons', of the largest
  alignment (`two_resolution`). The resolved source fails
  `C.Linked.WF.commons` (one alignment for the commons of a symbol),
  which is why `commEnv_at` reads `WF` for `CommEnv.storageAlign`;
* **the well-formed storage case**: two commons of alignment 16 and an
  declaration `int x` (external linkage, no definition) of alignment 4: the kept definition has alignment 16,
  which the declaration's divides (`wf_objDefs`, `wf_decls`,
  `wf_resolution`);
* **both rewrites at once**: commons `x` and `y`, our `int x = 7;`
  elsewhere and a foreign strong `y`: both commons are declarations,
  retained in their unit, and only `y` is an object of the environment
  (`both_decls`, `both_retained`, `both_objs`);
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

/-- Unit C: a synthetic common `int x;` of effective alignment 16 (the
alignment an `_Alignas(16)` gives; the fixture sets only `align`). -/
def uC : Ast.Program := unitOf #[{ gx with align := 16 }] #[]

/-- Unit D: declaration `int x` (external linkage, no definition), of alignment 4. -/
def uD : Ast.Program := unitOf #[gv "x" .external .declaration] #[]

/-- The common `int y;`. -/
def gyc : GlobalVar := { gv "y" .external .tentative with common := true }

/-- Unit E: the commons `int x;` and `int y;`. -/
def uE : Ast.Program := unitOf #[gx, gyc] #[]

/-- A foreign component defining the object `n`, strong or weak. -/
def fn (n : String) (weak : Bool) : VerifiedCC.Target.Link.Component :=
  { foreign := true, pieces := [], relro := [], defs := [{ name := n, weak, func := false, size := 4 }] }

/-- A foreign component defining the object `x`, strong or weak. -/
def fx (weak : Bool) : VerifiedCC.Target.Link.Component := fn "x" weak

abbrev srcAt (us : List (Opts × Ast.Program)) (fs : List VerifiedCC.Target.Link.Component) : C.Linked :=
  Main.srcAt LeanCFrontend.Target.x86_64_linux us fs

def strongX (us : List (Opts × Ast.Program)) (fs : List VerifiedCC.Target.Link.Component) : Nat :=
  ((Main.inputContributions us fs).filter fun x => x.2.name == "x" && x.2.form == .strong).length

theorem fx_overridden : Main.overriddenCommons [(o, uA)] [fx false] = ["x"] := by decide +kernel
theorem fx_objDefs : (srcAt [(o, uA)] [fx false]).objDefs ⟨none, "x"⟩ = [] := by decide +kernel
theorem fx_objs : ("x", 4, 4) ∈ VerifiedCC.Target.Open.objsOf (srcAt [(o, uA)] [fx false]) := by decide +kernel
theorem fx_oneStrong : strongX [(o, uA)] [fx false] = 1 := by decide +kernel

/-- `OneStrong` holds for the fixture: its only strong contribution is
the foreign row. -/
theorem fx_OneStrong : OneStrong [(o, uA)] [fx false] := by
  intro n
  have e : ((Main.inputContributions [(o, uA)] [fx false]).filter fun x => x.2.name == n && x.2.form == .strong) =
      ((Main.inputContributions [(o, uA)] [fx false]).filter (·.2.form == .strong)).filter (·.2.name == n) := by
    rw [List.filter_filter]
  have h1 : ((Main.inputContributions [(o, uA)] [fx false]).filter (·.2.form == .strong)).length = 1 := by
    decide +kernel
  rw [e]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq h1)

/-- **Both declarations** of an overridden name are objects of the
environment, each with its own alignment: the common of alignment 16,
rewritten, and the unused declaration `int x` (external linkage, no definition) of alignment 4. -/
theorem fx_objs_both :
    ("x", 4, 16) ∈ VerifiedCC.Target.Open.objsOf (srcAt [(o, uC), (o, uD)] [fx false]) ∧
      ("x", 4, 4) ∈ VerifiedCC.Target.Open.objsOf (srcAt [(o, uC), (o, uD)] [fx false]) := by
  decide +kernel

theorem fxw_overridden : Main.overriddenCommons [(o, uA)] [fx true] = [] := by decide +kernel
theorem fxw_objDefs : ((srcAt [(o, uA)] [fx true]).objDefs ⟨none, "x"⟩).map (·.2.common) = [true] := by decide +kernel
theorem fxw_objs : (VerifiedCC.Target.Open.objsOf (srcAt [(o, uA)] [fx true])).any (·.1 == "x") = false := by
  decide +kernel

theorem dup_strong : strongX [(o, uA), (o, uB)] [fx false] = 2 := by decide +kernel
theorem dup_overridden : Main.overriddenCommons [(o, uA), (o, uB)] [fx false] = [] := by decide +kernel

/-- The two strong rows conflict: no resolution, not a win of ours. -/
theorem dup_resolution :
    VerifiedCC.Target.Link.expectedResolution (Main.inputContributions [(o, uA), (o, uB)] [fx false]) "x" = none := by
  decide +kernel

/-- `OneStrong` excludes the fixture. -/
theorem dup_not_OneStrong : ¬ OneStrong [(o, uA), (o, uB)] [fx false] := by
  intro h
  have := h "x"
  revert this
  decide +kernel

theorem two_objDefs :
    ((srcAt [(o, uA), (o, uC)] []).objDefs ⟨none, "x"⟩).map (fun d => (d.1, d.2.status, d.2.common, d.2.align)) =
      [(0, .tentative, true, 4)] := by
  decide +kernel
theorem two_decls :
    ((srcAt [(o, uA), (o, uC)] []).objDecls ⟨none, "x"⟩).map (fun d => (d.1, d.2.status, d.2.common, d.2.align)) =
      [(0, .tentative, true, 4), (1, .tentative, true, 16)] := by
  decide +kernel
theorem two_resolution :
    VerifiedCC.Target.Link.expectedResolution (Main.inputContributions [(o, uA), (o, uC)] []) "x" =
      some (.commonStorage 4 16) := by
  decide +kernel

/-- **The well-formed storage case**: two commons of alignment 16 and
declaration `int x` (external linkage, no definition) of alignment 4, no foreign row. The commons are kept, the
definition `objDefs` keeps has alignment 16, the declaration's 4 divides
it, and the storage is the commons' (`CommEnv.storageAlign`). -/
theorem wf_objDefs :
    ((srcAt [(o, uC), (o, uC), (o, uD)] []).objDefs ⟨none, "x"⟩).map (fun d => (d.1, d.2.status, d.2.align)) =
      [(0, .tentative, 16)] := by
  decide +kernel
theorem wf_decls :
    ((srcAt [(o, uC), (o, uC), (o, uD)] []).objDecls ⟨none, "x"⟩).map (fun d => (d.1, d.2.status, d.2.align)) =
      [(0, .tentative, 16), (1, .tentative, 16), (2, .declaration, 4)] := by
  decide +kernel
theorem wf_resolution :
    VerifiedCC.Target.Link.expectedResolution (Main.inputContributions [(o, uC), (o, uC), (o, uD)] []) "x" =
      some (.commonStorage 4 16) := by
  decide +kernel

/-- **Both rewrites at once**: unit E has the commons `x` and `y`, unit B
defines `x`, and a foreign strong row provides `y`. E's `x` is shadowed
and its `y` overridden: both are declarations, both retained in E, none
in B; `y` is an object of the environment, `x` is not (B defines it). -/
theorem both_decls :
    ((srcAt [(o, uE), (o, uB)] [fn "y" false]).units.map fun P => P.globals.toList.map fun g => (g.symbol, g.status)) =
      [[("x", .declaration), ("y", .declaration)], [("x", .definition)]] := by
  decide +kernel
theorem both_retained :
    ((srcAt [(o, uE), (o, uB)] [fn "y" false]).retained 0, (srcAt [(o, uE), (o, uB)] [fn "y" false]).retained 1) =
      (["x", "y"], []) := by
  decide +kernel
theorem both_objs :
    (VerifiedCC.Target.Open.objsOf (srcAt [(o, uE), (o, uB)] [fn "y" false])).map (·.1) = ["y"] := by
  decide +kernel

example (us : List (Opts × Ast.Program)) : Main.srcAt LeanCFrontend.Target.x86_64_linux us [] =
    Main.srcJ LeanCFrontend.Target.x86_64_linux us := srcAt_nil _

theorem nil_shadowed :
    ((srcAt [(o, uA), (o, uB)] []).objDecls ⟨none, "x"⟩).map (fun d => (d.1, d.2.status, d.2.common)) =
      [(0, .declaration, false), (1, .definition, false)] := by
  decide +kernel

end VerifiedCC.Proof.Iface.MxAtTests
