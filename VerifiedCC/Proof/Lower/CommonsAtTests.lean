/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsAt
import VerifiedCC.Proof.Lower.CommonsLowerTests

/-!
# Tests of the intake at the commons' rewrite

The commons' rewrite (`rewriteProg`) keeps the intake
(`sourceCheckAt_rewriteProg`), by the monotonicity of each check in the
entries it reads, not because the rewrite leaves the unit unchanged.

The slice still refuses every common definition, used or not
(`Slice.checkGlobal`'s `slice.global`, which the definitions' checks
apply to each definition; Q7 stage 4c-3 lifts it). So until then a unit
the intake accepts has no common, and the theorem's rewrite of it is the
identity. The tests therefore check the parts that do not wait for the
lift, on a used common the rewrite changes:

* **The refusal** (`uA`: `x` with the common bit set, as
  `int x __attribute__((common));` under `-fno-common`, unused, and
  `int a;`, not common; `uU`: the same, with
  `int read_x(void) { return x; }`). The slice's only refusal of either
  unit is `slice.global`'s common-symbol refusal of `x`
  (`uA_slice`, `uU_slice`).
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

/-! ### The refusal -/

def uA : Ast.Program := unitOf #[gx, ga] #[]
def uU : Ast.Program := unitOf #[gx, ga] #[readX]

/-- The common-symbol refusal of `x` (not, say, a thread-local one). -/
def commonRefusal (r : Frontend.Slice.Rejection) : Bool :=
  r.id == "slice.global" && r.message == "the global 'x' is a common symbol (the common attribute), outside the slice"

theorem uA_slice : (Frontend.Slice.checkAt true uA).toList.map commonRefusal = [true] := by decide +kernel
theorem uU_slice : (Frontend.Slice.checkAt true uU).toList.map commonRefusal = [true] := by decide +kernel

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

theorem uU_rw_intake : sourceCheckAt true (rewriteProg ["x"] uU) = .ok () :=
  ok_of_isOk (by decide +kernel)

theorem uU_rw_lowers : (lowerKAt true ["x"] (rewriteProg ["x"] uU)).isOk = true := by decide +kernel

/-- A lowered unit's symbols, and its globals' names and `common` marks. -/
def keptSumm (r : Except CompileError Lc.Unit) : Option (List String × List (String × Bool)) :=
  r.toOption.map fun U => (U.syms.map (·.name), U.globals.map fun g => (g.name.name, g.common))

theorem uA_rw_kept : keptSumm (lowerKAt true ["x"] (rewriteProg ["x"] uA)) =
    some (["x", "a"], [("x", false), ("a", false)]) := by decide +kernel

theorem uA_rw_unkept : keptSumm (lowerKAt true [] (rewriteProg ["x"] uA)) = some (["a"], [("a", false)]) := by
  decide +kernel

/-! ### `srcAt`'s retention -/

def unitsS : List (Opts × Ast.Program) := [(default, uA), (default, unitOf #[gx7] #[])]

theorem s_retained :
    ((Main.srcAt .x86_64_linux unitsS []).retained 0, (Main.srcAt .x86_64_linux unitsS []).retained 1) =
      (["x"], []) := by decide +kernel

theorem s_unit0 : ((Main.srcAt .x86_64_linux unitsS []).units[0]?).map
    (·.globals.toList.map (fun g => (g.symbol, g.status, g.common))) =
    some [("x", .declaration, false), ("a", .tentative, false)] := by decide +kernel

end VerifiedCC.Proof.Lower.CommonsAtTests
