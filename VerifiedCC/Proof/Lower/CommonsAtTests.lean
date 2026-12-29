/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsAt
import VerifiedCC.Proof.Lower.CommonsLowerTests
import Main.Iface

/-!
# Tests of the intake at the commons' rewrite

The commons' rewrite (`rewriteProg`) keeps the intake
(`sourceCheckAt_rewriteProg`), by the monotonicity of each check in the
entries it reads, not because the rewrite leaves the unit unchanged.

The slice admits a common definition that is not `const` (Q7 stage
4c-3; `slice.const-common` is `Slice.checkGlobal`'s one refusal
specific to common definitions, beside its refusals of any global, such
as a thread-local one). So the
theorem is tested on a used common the rewrite changes, with a
hypothesis that holds:

* **The full intake** (`uA`: `x` with the common bit set, as
  `int x __attribute__((common));` under `-fno-common`, unused, and
  `int a;`, not common; `uU`: the same, with
  `int read_x(void) { return x; }`). The slice accepts both
  (`uA_slice`, `uU_slice`), and `uU` passes the whole intake
  (`uU_intake`), so `sourceCheckAt_rewriteProg` gives its rewrite, in
  which the used `x` is a declaration (`uU_changed`), the intake
  (`uU_rw_intake_thm`); evaluated too (`uU_rw_intake`).
* **The rest of the intake, by the theorems.** The bounds, names, typing
  and scoping checks accept `uU` (`uU_rest`), and so accept its rewrite,
  in which the used `x` is a declaration (`uU_changed`), by
  `bounds_rewriteProg`, `names_check_rewriteProg`, `typed_rewriteProg`
  and `scoped_rewriteProg` (`uU_rw_rest`).
* **The rewritten unit** passes the whole intake (`uU_rw_intake`) and
  lowers with the retention `["x"]` (`uU_rw_lowers`). There `read_x`
  keeps `x` by itself, so the retention shows on the rewrite of the
  unused `uA`: lowered with `["x"]` it has `x` among its symbols and
  globals, not common, and lowered without, it has only `a`
  (`uA_rw_kept`, `uA_rw_unkept`).
* **`srcAt`'s retention** (`unitsS`: unit 0 is `uA`, unit 1 defines
  `int x = 7;`): `srcAt` retains `x` in unit 0, nothing in unit 1
  (`s_retained`), and its unit 0 has `x` a declaration (`s_unit0`).
* **The statements' interface** (`ifaceAt`): with a foreign regular
  definition of `x` (`fX`), `srcAt` overrides `uA`'s common `x`, and
  `ifaceAt` has `x` among the environment's objects, of `int`'s size and
  alignment (`f_objs`); with no foreign component it does not
  (`nf_objs`).
* **The function definitions** (`defSyms_srcAt`): units 0 and 1 each
  define `static int f(void)`, with unit 0's common `x` rewritten. The
  rewritten units define the two functions, each its own unit's
  (`f_defSyms`, `f_defSyms_eval`).
-/

namespace VerifiedCC.Proof.Lower.CommonsAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsCommonRewrite
open VerifiedCC.Proof.Lower.CommonsLowerTests (readX)

/-- A unit check that evaluates to `isOk` is `.ok ()`. -/
theorem ok_of_isOk {e : Except CompileError Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | ok u => rfl
  | error _ => cases h

def ga : GlobalVar := gv "a" .external .tentative

/-! ### The full intake -/

def uA : Ast.Program := unitOf #[gx, ga] #[]
def uU : Ast.Program := unitOf #[gx, ga] #[readX]

theorem uA_slice : (Frontend.Slice.checkAt true uA).isEmpty = true := by decide +kernel
theorem uU_slice : (Frontend.Slice.checkAt true uU).isEmpty = true := by decide +kernel

theorem uU_intake : sourceCheckAt ⟨true, false, false, false, false⟩ uU false = .ok () := ok_of_isOk (by decide +kernel)

/-- **The theorem, on a used common its rewrite changes** (`uU_changed`). -/
theorem uU_rw_intake_thm : sourceCheckAt ⟨true, false, false, false, false⟩ (rewriteProg ["x"] uU) false = .ok () :=
  sourceCheckAt_rewriteProg ["x"] uU_intake

/-! ### The rest of the intake, by the theorems -/

theorem uU_rest : Frontend.Bounds.check uU = #[] ∧ Frontend.Names.check uU = #[] ∧
    Frontend.Typed.checkAt true uU = true ∧ Proof.Progress.Scoped.check uU = true := by decide +kernel

theorem uU_changed : (rewriteProg ["x"] uU).globals.toList.map (fun g => (g.symbol, g.status, g.common)) =
    [("x", .declaration, false), ("a", .tentative, false)] := by decide +kernel

theorem uU_rw_rest : Frontend.Bounds.check (rewriteProg ["x"] uU) = #[] ∧
    Frontend.Names.check (rewriteProg ["x"] uU) = #[] ∧
    Frontend.Typed.checkAt true (rewriteProg ["x"] uU) = true ∧
    Proof.Progress.Scoped.check (rewriteProg ["x"] uU) = true := by
  obtain ⟨hb, hn, ht, hs⟩ := uU_rest
  exact ⟨bounds_rewriteProg _ _ hb, names_check_rewriteProg _ _ hn, typed_rewriteProg _ _ _ ht,
    (scoped_rewriteProg _ _).trans hs⟩

/-! ### The rewritten unit -/

theorem uU_rw_intake : sourceCheckAt ⟨true, false, false, false, false⟩ (rewriteProg ["x"] uU) false = .ok () :=
  ok_of_isOk (by decide +kernel)

theorem uU_rw_lowers : (lowerKAt ⟨true, false, false, false, false⟩ ["x"] (rewriteProg ["x"] uU) false).isOk = true := by decide +kernel

/-- A lowered unit's symbols, and its globals' names and `common` marks. -/
def keptSumm (r : Except CompileError Lc.Unit) : Option (List String × List (String × Bool)) :=
  r.toOption.map fun U => (U.syms.map (·.name), U.globals.map fun g => (g.name.name, g.common))

theorem uA_rw_kept : keptSumm (lowerKAt ⟨true, false, false, false, false⟩ ["x"] (rewriteProg ["x"] uA) false) =
    some (["x", "a"], [("x", false), ("a", false)]) := by decide +kernel

theorem uA_rw_unkept : keptSumm (lowerKAt ⟨true, false, false, false, false⟩ [] (rewriteProg ["x"] uA) false) = some (["a"], [("a", false)]) := by
  decide +kernel

/-! ### `srcAt`'s retention -/

def unitsS : List (Opts × Ast.Program) := [(default, uA), (default, unitOf #[gx7] #[])]

theorem s_retained :
    ((Main.srcAt .x86_64_linux unitsS []).retained 0, (Main.srcAt .x86_64_linux unitsS []).retained 1) =
      (["x"], []) := by decide +kernel

theorem s_unit0 : ((Main.srcAt .x86_64_linux unitsS []).units[0]?).map
    (·.globals.toList.map (fun g => (g.symbol, g.status, g.common))) =
    some [("x", .declaration, false), ("a", .tentative, false)] := by decide +kernel

/-! ### The statements' interface -/

/-- A foreign regular definition of `x` (`int x = 1;` in a foreign
object), in a `.data` piece at `0x1000`. -/
def fX : VerifiedCC.Target.Link.Component where
  relro := []
  foreign := true
  pieces := [VerifiedCC.Target.Link.opaquePiece .data 0x1000 4 [("x", 0)]]
  defs := [{ name := "x", func := false, size := 4 }]

def unitsA : List (Opts × Ast.Program) := [(default, uA)]

theorem f_overridden : Main.overriddenCommons unitsA [fX] = ["x"] := by decide +kernel

theorem f_objs : (Main.ifaceAt .x86_64_linux unitsA [fX]).objs.filter (·.1 == "x") = [("x", 4, 4)] := by
  decide +kernel

theorem nf_objs : (Main.ifaceAt .x86_64_linux unitsA []).objs.any (·.1 == "x") = false := by decide +kernel

/-! ### The function definitions -/

/-- `static int f(void) { return x; }` -/
def sF : FunctionDecl := { readX with name := "f", symbol := "f", linkage := .internal }

def unitsF : List (Opts × Ast.Program) := [(default, unitOf #[gx, ga] #[sF]), (default, unitOf #[gx7] #[sF])]

theorem f_defSyms : defSyms (Main.srcAt .x86_64_linux unitsF []).units 0 = [C.symOf 0 "f" .internal, C.symOf 1 "f" .internal] := by
  rw [defSyms_srcAt]; decide +kernel

theorem f_defSyms_eval :
    defSyms (Main.srcAt .x86_64_linux unitsF []).units 0 = [C.symOf 0 "f" .internal, C.symOf 1 "f" .internal] := by
  decide +kernel

theorem f_rewritten : ((Main.srcAt .x86_64_linux unitsF []).units[0]?).map
    (·.globals.toList.map (fun g => (g.symbol, g.status))) = some [("x", .declaration), ("a", .tentative)] := by
  decide +kernel

end VerifiedCC.Proof.Lower.CommonsAtTests
