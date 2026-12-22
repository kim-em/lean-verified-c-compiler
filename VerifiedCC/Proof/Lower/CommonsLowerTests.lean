/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsLower
import VerifiedCC.C.SemTestsCommonRewrite

/-!
# Tests of lowering the commons' rewrites

The lowered half of the block-numbering fixture
(`VerifiedCC.C.SemTestsCommonRewrite`): unit A has an unreferenced
common `x`, then `int y;` and `int *p = &y;`; unit B has `int x = 7;`.
The link drops A's `x` (`dropShadowedCommons`), retaining it, so the
rewritten A lowers with `keep = ["x"]` (`unit_rewriteCommons`):

* the lowered A has the common `x`, the lowered rewritten A has `x` as a
  declaration (no `init`, not common), and both have the symbols
  `x, y, p` (`low_syms`, `low_rewritten_syms`, `low_x`, `low_rewritten_x`);
* in the linked IR of the rewritten A and B, `y` of unit 0 is block 1,
  as in the C side (`drop_resolve_y`; `low_resolve_y`);
* the control: lowering the rewritten A without the retention drops `x`
  from its symbols and moves `y` to block 0 (`low_unretained_syms`,
  `low_unretained_resolve_y`);
* `OneEntry` holds for A (`oneEntry_A`), so `unit_rewriteCommons` applies.
-/

namespace VerifiedCC.Proof.Lower.CommonsLowerTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsCommonRewrite

abbrev Tg : LeanCFrontend.Target := LeanCFrontend.Target.x86_64_linux

def A : Ast.Program := unitOf #[gx, gy, gp] #[]
def B : Ast.Program := unitOf #[gx7] #[]
def A' : Ast.Program := rewriteProg ["x"] A

theorem commonsOf_A : C.commonsOf ["x"] A = ["x"] := by decide +kernel

theorem oneEntry_A : OneEntry ["x"] A := by
  unfold OneEntry; decide +kernel

/-- The names of a lowered unit's symbols. -/
def symNames (r : Except CompileError Lc.Unit) : Option (List String) :=
  r.toOption.map (·.syms.map (·.name))

/-- The lowered global `x`: its `init` present and its `common` mark. -/
def xOf (r : Except CompileError Lc.Unit) : Option (List (Bool × Bool)) :=
  r.toOption.map fun U => (U.globals.filter (·.name.name == "x")).map fun g => (g.init.isSome, g.common)

def resolveY (a : Except CompileError Lc.Unit) : Option (Option Nat) :=
  (do let a ← a; let b ← Lower.unit Tg B; pure (Lc.resolve [a, b] 0 { name := "y" })).toOption

theorem low_syms : symNames (Lower.unit Tg A) = some ["x", "y", "p"] := by decide +kernel
theorem low_x : xOf (Lower.unit Tg A) = some [(true, true)] := by decide +kernel

theorem low_rewritten_syms : symNames (Lower.unit Tg A' false ["x"]) = some ["x", "y", "p"] := by decide +kernel
theorem low_rewritten_x : xOf (Lower.unit Tg A' false ["x"]) = some [(false, false)] := by decide +kernel

theorem low_resolve_y : resolveY (Lower.unit Tg A' false ["x"]) = some (some 1) := by decide +kernel

theorem low_unretained_syms : symNames (Lower.unit Tg A') = some ["y", "p"] := by decide +kernel
theorem low_unretained_resolve_y : resolveY (Lower.unit Tg A') = some (some 0) := by decide +kernel

end VerifiedCC.Proof.Lower.CommonsLowerTests
