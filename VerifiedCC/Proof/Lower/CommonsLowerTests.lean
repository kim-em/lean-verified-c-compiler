/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CommonsLower
import VerifiedCC.C.SemTestsCommonRewrite

/-!
# Tests of lowering the commons' rewrites

Lowering each unit of a rewritten `Linked` with its retained list
(`Lower.unit`'s `keep` = `C.Linked.retained`) gives the IR rewrite
(`Lc.Unit.rewriteCommons`) of the original unit's lowering
(`unit_rewriteCommons`). The tests compare the two sides by a summary of
the lowered unit (`summ`): its symbols, and each global's name, size,
read-only flag, initialiser and `common` mark.

* **The block-numbering fixture** (`VerifiedCC.C.SemTestsCommonRewrite`,
  `LAB`, plus a common `w` no unit shadows): unit A has the unreferenced
  common `x`, `int y;`, `int *p = &y;` and the common `w`; unit B has
  `int x = 7;`. `dropShadowedCommons` rewrites A's `x` and retains it:
  - each unit of the rewritten link lowers to the rewrite of its original
    lowering; B's `x = 7` and A's `w` are unchanged (`drop_commute_*`);
  - the lowered A has `x` common with its zeros, exactly `.zeros 4`
    (`low_x`); the lowered rewritten A has `x` a declaration
    (`drop_x`), and both have the symbols `x, y, p, w`
    (`low_syms`, `drop_syms`);
  - `p`'s initialiser is still `&y`, whose block in the linked IR of the
    rewritten units is 1, as in the C side (`drop_resolve_y`):
    `drop_p_resolve`;
  - the control: lowering the rewritten A without the retention drops
    `x` from its symbols and its globals, and `&y` names block 0
    (`unretained_*`).
* **Two rewrites** (`srcAt`'s order: `dropShadowedCommons`, then
  `overrideCommons`): unit A has the commons `z`, `x` and `int k`,
  none referenced; unit B has `int z = 1;` and an unused declaration of `x`
  (`gxe`).
  The first rewrite retains `z` in A; overriding `x` and `k` then
  retains them in A too, after `z`, and nothing in B (`two_retained`).
  Each unit lowers, with its retained list, to the two rewrites of its
  lowering (`two_commute_*`), and the rewritten `int k` stays writable,
  loses its initialiser and its common mark (`two_k`). As a `const int` common, `k` is refused by the
  lowering (`two_constK_refused`, `lower.const-common`).
* **A function reading the rewritten common**: `int read_x(void) { return x; }`
  beside A's common `x`. The rewrite keeps the unit's view, so the
  function lowers alike on both sides (`read_x_func`), and `x` stays an
  external symbol of the unit (`read_x_syms`).
* `OneEntry` holds for the fixtures' rewritten units (`oneEntry_*`).
-/

namespace VerifiedCC.Proof.Lower.CommonsLowerTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs
  VerifiedCC.C.SemTestsCommonRewrite

abbrev Tg : LeanCFrontend.Target := LeanCFrontend.Target.x86_64_linux

/-- A lowered unit, summarised: its symbols (name, internal), and its
globals' names, sizes, read-only flags, initialisers and `common` marks. -/
structure GSumm where
  name : String
  size : Nat
  readOnly : Bool
  init : Option (List DataItem)
  common : Bool
  deriving DecidableEq

def summ (U : Lc.Unit) : List (String × Bool) × List GSumm :=
  (U.syms.map fun s => (s.name, s.internal),
   U.globals.map fun g => ⟨g.name.name, g.size, g.readOnly, g.init.map (·.toList), g.common⟩)

def summR (r : Except CompileError Lc.Unit) :
    Option (List (String × Bool) × List GSumm) :=
  r.toOption.map summ

/-- Lowering unit `u` of the rewritten link `L'` with its retained list. -/
def lowAt (L' : Linked) (u : Nat) : Except CompileError Lc.Unit :=
  Lower.unit Tg (L'.units[u]?.getD default) false (L'.retained u)

/-- The names of a lowered unit's symbols. -/
def symNames (r : Except CompileError Lc.Unit) : Option (List String) :=
  r.toOption.map (·.syms.map (·.name))

/-- The lowered global `x`: its initialiser and its `common` mark. -/
def globalOf (s : String) (r : Except CompileError Lc.Unit) : Option (List (Option (List DataItem) × Bool × Bool)) :=
  r.toOption.map fun U => (U.globals.filter (·.name.name == s)).map fun g => (g.init.map (·.toList), g.readOnly, g.common)

/-! ### The block-numbering fixture -/

/-- `int w;`, a common no unit shadows. -/
def gw : GlobalVar := { gv "w" .external .tentative with common := true }

def A : Ast.Program := unitOf #[gx, gy, gp, gw] #[]
def B : Ast.Program := unitOf #[gx7] #[]
def L : Linked := LOf [A, B]
def Ld : Linked := L.dropShadowedCommons

theorem shadowed_L : L.shadowedCommons = ["x"] := by decide +kernel
theorem retained_Ld : (Ld.retained 0, Ld.retained 1) = (["x"], []) := by decide +kernel
theorem oneEntry_A : OneEntry ["x"] A := by unfold OneEntry; decide +kernel

theorem drop_commute_A :
    summR (lowAt Ld 0) = summR ((Lower.unit Tg A).map (Lc.Unit.rewriteCommons ["x"])) := by decide +kernel
theorem drop_commute_B :
    summR (lowAt Ld 1) = summR ((Lower.unit Tg B).map (Lc.Unit.rewriteCommons ["x"])) := by decide +kernel

theorem low_syms : symNames (Lower.unit Tg A) = some ["x", "y", "p", "w"] := by decide +kernel
theorem low_x : globalOf "x" (Lower.unit Tg A) = some [(some [.zeros 4], false, true)] := by decide +kernel

theorem drop_syms : symNames (lowAt Ld 0) = some ["x", "y", "p", "w"] := by decide +kernel
theorem drop_x : globalOf "x" (lowAt Ld 0) = some [(none, false, false)] := by decide +kernel
theorem drop_w : globalOf "w" (lowAt Ld 0) = some [(some [.zeros 4], false, true)] := by decide +kernel
theorem drop_B_x : globalOf "x" (lowAt Ld 1) = some [(some [.int 4 7], false, false)] := by decide +kernel

/-- The address words of `p`'s lowered initialiser. -/
def pAddrs (U : Lc.Unit) : List (String × Int) :=
  (U.globals.filter (·.name.name == "p")).flatMap fun g =>
    (g.init.getD #[]).toList.filterMap fun (d : DataItem) => match d with
      | .addr s o => some (s, o)
      | _ => none

/-- The block, in the linked IR of `a` and B's lowering, of each address
word of `p` (a reference from unit 0). -/
def pBlocks (a : Except CompileError Lc.Unit) : Option (List (String × Int × Option Nat)) :=
  (do let a ← a; let b ← lowAt Ld 1
      pure ((pAddrs a).map fun (so : String × Int) => (so.1, so.2, Lc.resolve [a, b] 0 { name := so.1 }))).toOption

theorem drop_p_resolve : pBlocks (lowAt Ld 0) = some [("y", 0, some 1)] := by decide +kernel

/-- The control: the rewritten A without the retention. -/
def Aunret : Except CompileError Lc.Unit := Lower.unit Tg (Ld.units[0]?.getD default)

theorem unretained_syms : symNames Aunret = some ["y", "p", "w"] := by decide +kernel
theorem unretained_x : globalOf "x" Aunret = some [] := by decide +kernel
theorem unretained_p_resolve : pBlocks Aunret = some [("y", 0, some 0)] := by decide +kernel

/-! ### Two rewrites -/

def gz : GlobalVar := { gv "z" .external .tentative with common := true }
def gz1 : GlobalVar :=
  { gv "z" .external .definition with init := some { typed := .scalar (ex (.intConst 1)), flat := #[.int 4 1] } }
def cintTy : QualType := .mk (.int .int) { const := true } none
def gk : GlobalVar := { gv "k" .external .tentative with common := true }
/-- `k` as a `const int` common, which the lowering refuses
(`lower.const-common`). -/
def gkc : GlobalVar := { gk with type := cintTy }
def gxe : GlobalVar := gv "x" .external .declaration

def A2 : Ast.Program := unitOf #[gz, gx, gk] #[]
def B2 : Ast.Program := unitOf #[gz1, gxe] #[]
def L2 : Linked := LOf [A2, B2]
def L2d : Linked := L2.dropShadowedCommons
def L2o : Linked := L2d.overrideCommons ["x", "k"]

theorem two_shadowed : L2.shadowedCommons = ["z"] := by decide +kernel
theorem two_retained : (L2o.retained 0, L2o.retained 1) = (["z", "x", "k"], []) := by decide +kernel
theorem oneEntry_A2 : OneEntry ["z"] A2 := by unfold OneEntry; decide +kernel
theorem oneEntry_A2d : OneEntry ["x", "k"] (L2d.units[0]?.getD default) := by unfold OneEntry; decide +kernel

theorem two_commute_A :
    summR (lowAt L2o 0) =
      summR ((Lower.unit Tg A2).map ((Lc.Unit.rewriteCommons ["x", "k"]) ∘ Lc.Unit.rewriteCommons ["z"])) := by
  decide +kernel
theorem two_commute_B :
    summR (lowAt L2o 1) =
      summR ((Lower.unit Tg B2).map ((Lc.Unit.rewriteCommons ["x", "k"]) ∘ Lc.Unit.rewriteCommons ["z"])) := by
  decide +kernel

theorem two_syms : (symNames (lowAt L2o 0), symNames (lowAt L2o 1)) = (some ["z", "x", "k"], some ["z"]) := by
  decide +kernel
theorem two_k_before : globalOf "k" (Lower.unit Tg A2) = some [(some [.zeros 4], false, true)] := by decide +kernel
theorem two_k : globalOf "k" (lowAt L2o 0) = some [(none, false, false)] := by decide +kernel
theorem two_constK_refused :
    (match Lower.unit Tg (unitOf #[gz, gx, gkc] #[]) with
      | .error (.rejected rs) => (rs.map (·.id)).toList
      | _ => []) = ["lower.const-common"] := by decide +kernel

/-! ### A function reading the rewritten common -/

/-- `int read_x(void) { return x; }` -/
def readX : FunctionDecl :=
  { fd "read_x" .external .external (some { mainRet0 with
      body := .ret (some (.mk (.conv .lvalue (.mk (.var (.global "x")) intTy .lvalue default) false false [])
        intTy .rvalue default)) }) with type := mainTy }

def A3 : Ast.Program := unitOf #[gx] #[readX]
def L3 : Linked := LOf [A3, B]
def L3d : Linked := L3.dropShadowedCommons

theorem three_rewritten : L3d.units[0]?.map (·.globals.toList.map (·.status)) = some [.declaration] := by
  decide +kernel

/-- The rewrite keeps the view, so `read_x` lowers alike. -/
theorem read_x_func (b : FunctionBody) (fl : Bool) :
    Lower.func Tg (L3d.units[0]?.getD default).view readX b fl = Lower.func Tg A3.view readX b fl := by
  show Lower.func Tg (rewriteProg L3.shadowedCommons A3).view readX b fl = _
  rw [view_rewriteProg]

theorem read_x_syms : (symNames (lowAt L3d 0), symNames (Lower.unit Tg (L3d.units[0]?.getD default))) =
    (some ["x", "read_x"], some ["x", "read_x"]) := by decide +kernel

theorem read_x_funcs : ((lowAt L3d 0).toOption.map (·.funcs.length)) = some 1 := by decide +kernel

end VerifiedCC.Proof.Lower.CommonsLowerTests
