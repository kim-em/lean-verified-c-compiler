/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCCSpec.C.Commons
import VerifiedCCSpec.Target.X64.Open

/-!
# The rewrites of the linked source under the common rule

Tests of `GlobalVar.isCommonDef`, `Linked.dropShadowedCommons` and
`Linked.overrideCommons` (docs/design/COMMONS.md, section 3; issue
#1076), over ASTs (the intake still refuses commons):

* `isCommonDef` on each of its conditions (`isCommonDef_*`);
* **the block-numbering fixture**: unit A has an unreferenced common
  `x`, then `int y;` and `int *p = &y;`; unit B has `int x = 7;`.
  `dropShadowedCommons` makes A's `x` a retained declaration, so the
  symbols and the static objects keep the order `x, y, p`
  (`drop_syms`, `drop_statics`) and `&y` names block 1 (`drop_resolve_y`).
  Without the retention, `x` would move after `p` and `&y` would name
  block 0 (`drop_unretained_syms`, `drop_unretained_resolve_y`);
* `x`'s definition is B's alone after the rewrite (`drop_objDefs`), and
  A's entry is a declaration with `common` cleared, its type and
  alignment kept (`drop_decl`);
* a `static int x = 7;` elsewhere shadows nothing (`static_no_shadow`);
* **the overridden common stays an entity**: unit A defines the common
  `x` and never names it; `overrideCommons ["x"]` makes it a retained
  declaration, so `x` is still a symbol (`override_syms`), has no
  definition (`override_objDefs`), and is an object of the environment
  in the interface (`override_objsOf`), and a volatile one keeps its
  volatile range (`override_vols`); the unretained controls drop both
  (`override_unretained_syms`, `override_unretained_objsOf`,
  `override_unretained_vols`). The retained list is the declaring
  unit's: another unit's unused volatile `z` (`override_vols_second`)
  or same-named `x` (`override_vols_same_name`) adds no row.
-/

namespace VerifiedCC.C.SemTestsCommonRewrite

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsLinkAttrs

/-- `int x;`, a common definition. -/
def gx : GlobalVar := { gv "x" .external .tentative with common := true }

/-- `int y;`, a tentative definition that is not common. -/
def gy : GlobalVar := gv "y" .external .tentative

/-- `int *`. -/
def intPtrTy : QualType := .mk (.pointer intTy) {} none

/-- `&y`, as the frontend gives it: the address of the lvalue `y`. -/
def addrY : Ast.Expr := .mk (.addrOf (.mk (.var (.global "y")) intTy .lvalue default)) intPtrTy .rvalue default

/-- The initialiser of `int *p = &y;`: typed `&y`, flattened the address of `y`. -/
def pInitY : GlobalInit := { typed := .scalar addrY, flat := #[.addr "y" 0] }

/-- `int *p = &y;`: a pointer, 8-byte aligned, its typed initialiser
`&y` and its flattened one the address of `y` (C17 6.6p9, 6.7.9p11). -/
def gp : GlobalVar :=
  { gv "p" .external .definition with type := intPtrTy, align := 8, init := some pInitY }

/-- `int x = 7;` -/
def gx7 : GlobalVar :=
  { gv "x" .external .definition with init := some { typed := .scalar (ex (.intConst 7)), flat := #[.int 4 7] } }

theorem isCommonDef_yes : gx.isCommonDef = true := by decide +kernel
theorem isCommonDef_not_common : gy.isCommonDef = false := by decide +kernel
theorem isCommonDef_init : ({ gx with init := gx7.init } : GlobalVar).isCommonDef = false := by decide +kernel
theorem isCommonDef_decl : ({ gx with status := .declaration } : GlobalVar).isCommonDef = false := by decide +kernel
theorem isCommonDef_definition : ({ gx with status := .definition } : GlobalVar).isCommonDef = false := by decide +kernel
theorem isCommonDef_internal : ({ gx with linkage := .internal } : GlobalVar).isCommonDef = false := by decide +kernel

/-- Unit A: an unreferenced common `x`, then `y` and `int *p = &y;`;
unit B: `int x = 7;`. -/
def LAB : Linked := LOf [unitOf #[gx, gy, gp] #[], unitOf #[gx7] #[]]

theorem shadowed : LAB.shadowedCommons = ["x"] := by decide +kernel

theorem src_syms : LAB.syms = [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨none, "p"⟩] := by decide +kernel

theorem drop_syms : LAB.dropShadowedCommons.syms = [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨none, "p"⟩] := by decide +kernel

theorem drop_statics : LAB.dropShadowedCommons.statics = [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨none, "p"⟩] := by decide +kernel

theorem drop_resolve_y : LAB.dropShadowedCommons.resolve 0 "y" = some 1 := by decide +kernel

/-- `p`'s initialiser is kept by the rewrite, so its address word, the
address of `y`, names `y`'s block, block 1 (`drop_resolve_y`). -/
theorem drop_p_init :
    (LAB.dropShadowedCommons.objDefs ⟨none, "p"⟩).map (fun (u, g) => (u, g.align, g.init.map (·.flat.toList))) =
      [(0, 8, some [.addr "y" 0])] := by
  decide +kernel

/-- The control: the same rewrite without the retention moves `x` after
`p`, and `&y` would name block 0. -/
theorem drop_unretained_syms :
    ({ LAB.dropShadowedCommons with retained := fun _ => [] } : Linked).syms =
      [⟨none, "y"⟩, ⟨none, "p"⟩, ⟨none, "x"⟩] := by decide +kernel

theorem drop_unretained_resolve_y :
    ({ LAB.dropShadowedCommons with retained := fun _ => [] } : Linked).resolve 0 "y" = some 0 := by decide +kernel

theorem drop_objDefs :
    (LAB.dropShadowedCommons.objDefs ⟨none, "x"⟩).map (fun (u, g) => (u, g.status, g.init.isSome)) =
      [(1, .definition, true)] := by decide +kernel

/-- A's entry is a declaration of `x`, `common` cleared, type and
alignment kept; B's definition is unchanged. -/
theorem drop_decl :
    (LAB.dropShadowedCommons.objDecls ⟨none, "x"⟩).map (fun (u, g) => (u, g.status, g.common, g.align, g.type == gx.type)) =
      [(0, .declaration, false, 4, true), (1, .definition, false, 4, true)] := by decide +kernel

/-- A `static int x = 7;` in unit B shadows nothing: it is another
object (C17 6.2.2p2-3). -/
theorem static_no_shadow :
    (LOf [unitOf #[gx, gy, gp] #[], unitOf #[{ gx7 with linkage := .internal }] #[]]).shadowedCommons = [] := by decide +kernel

/-- Unit A defines the common `x` and never names it. -/
def LX : Linked := LOf [unitOf #[gx] #[]]

theorem override_syms : (LX.overrideCommons ["x"]).syms = [⟨none, "x"⟩] := by decide +kernel

theorem override_objDefs : (LX.overrideCommons ["x"]).objDefs ⟨none, "x"⟩ = [] := by decide +kernel

theorem override_objsOf :
    VerifiedCC.Target.Open.objsOf (LX.overrideCommons ["x"]) = [("x", 4, 4)] := by decide +kernel

/-- The control: without the retention, `x` is no symbol, and no object
of the interface. -/
theorem override_unretained_syms :
    ({ LX.overrideCommons ["x"] with retained := fun _ => [] } : Linked).syms = [] := by decide +kernel

theorem override_unretained_objsOf :
    VerifiedCC.Target.Open.objsOf ({ LX.overrideCommons ["x"] with retained := fun _ => [] } : Linked) = [] := by
  decide +kernel

/-- `volatile int x;`, a common definition, never named. -/
def LV : Linked := LOf [unitOf #[{ gx with type := .mk (.int .int) { volatile := true } none }] #[]]

/-- **The overridden volatile common keeps its volatile range**
(`Open.volsOf` reads `Linked.retained`): a foreign `volatile int *p = &x;` read
through by our code reaches volatile bytes the interface lists. -/
theorem override_vols :
    VerifiedCC.Target.Open.volsOf (LV.overrideCommons ["x"]) ["u"] = [("x", 4)] := by decide +kernel

/-- The control: without the retention, the declaration is unused and
has no volatile range. -/
theorem override_unretained_vols :
    VerifiedCC.Target.Open.volsOf ({ LV.overrideCommons ["x"] with retained := fun _ => [] } : Linked) ["u"] = [] := by
  decide +kernel

/-- Two units: the first has an unrelated unused declaration (no definition) of `volatile int z`,
the second the volatile common `x`, never named. -/
def LV2 : Linked :=
  LOf [unitOf #[{ gv "z" .external .declaration with type := .mk (.int .int) { volatile := true } none }] #[],
    unitOf #[{ gx with type := .mk (.int .int) { volatile := true } none }] #[]]

/-- **The retained list is the declaring unit's**: the second unit's
overridden volatile common keeps its range, and the first unit's unused
`z` gets none (`volsOf` reads `retained u` of the unit `u` it lists). -/
theorem override_vols_second :
    VerifiedCC.Target.Open.volsOf (LV2.overrideCommons ["x"]) ["u", "v"] = [("x", 4)] := by decide +kernel

/-- The control: without the retention, neither unit has a volatile range. -/
theorem override_unretained_vols_second :
    VerifiedCC.Target.Open.volsOf ({ LV2.overrideCommons ["x"] with retained := fun _ => [] } : Linked) ["u", "v"] =
      [] := by
  decide +kernel

/-- Two units: the first has an unused declaration (no definition) of `volatile int x`, of the
same name, the second the volatile common `x`, never named. -/
def LV3 : Linked :=
  LOf [unitOf #[{ gv "x" .external .declaration with type := .mk (.int .int) { volatile := true } none }] #[],
    unitOf #[{ gx with type := .mk (.int .int) { volatile := true } none }] #[]]

/-- **The same-name control**: only the second unit retains `x`, so
there is one volatile row for `x`, not one per unit that declares it
(a union of all units' retained names would give two). -/
theorem override_vols_same_name :
    VerifiedCC.Target.Open.volsOf (LV3.overrideCommons ["x"]) ["u", "v"] = [("x", 4)] := by decide +kernel

end VerifiedCC.C.SemTestsCommonRewrite
