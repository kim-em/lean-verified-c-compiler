/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Fold
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of constant folding (M1)

docs/design/OPT.md, section 3.3, *M1*: folding only where `Expr.eval`
is defined, with negative fixtures checked on the pass's input and
output.

* On expressions (`foldE`): each positive fixture folds to the constant
  its input evaluates to; each negative fixture's input is undefined
  (`Expr.eval` is `none`: signed overflow, a division or remainder by
  zero or of the most negative value by -1, a negated most negative
  value, a shift count out of range), and its output is the input, still
  undefined; a fold under an undefined operator folds the operator's
  operands only, and the output stays undefined. Floating operations are
  not folded; their integer operands are.
* On the pass (`fold`, `Opt.run`): C sources through the lowering and
  `middle`, the pass's input and output compared expression by
  expression: each `set` keeps its value, defined or not; an undefined
  operator on constants is in the pass's input and still in its output,
  where the function is reported unchanged; a fold is reported as a
  change and is a constant in the output. The pass runs at every level
  but `O0`.
-/

namespace VerifiedCC.Proof.Opt.FoldTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile VerifiedCC.Compile.Opt

/-! ## Expressions -/

/-- A context with no symbol or slot, for closed expressions. -/
def X0 : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- An `int` constant. -/
def ci (n : Int) : Expr .cint := .const (BitVec.ofInt 32 n)

/-- An `unsigned int` constant. -/
def cu (n : Int) : Expr (.int .b32 false) := .const (BitVec.ofInt 32 n)

/-- Temporary 0 of type `int`, and temporaries with it set to 1. -/
def x0 : Expr .cint := .temp ⟨0⟩
def ρ1 : Temps := Temps.init.set ⟨.cint, ⟨0⟩⟩ (.int 1)

/-- `e` folds to the constant `v`, its value. -/
def folds {t : Sty} (e : Expr t) (v : Int) : Bool :=
  lit (foldE t e) == some v && e.eval X0 Temps.init == some (.int v) && (foldE t e).eval X0 Temps.init == some (.int v)

/-- `e` is undefined, and folding leaves it as it is (no fewer nodes,
no constant), still undefined. -/
def keepsUB {t : Sty} (e : Expr t) : Bool :=
  e.eval X0 Temps.init == none && exprSize (foldE t e) == exprSize e && lit (foldE t e) == none &&
    (foldE t e).eval X0 Temps.init == none

-- Integer operators on constants, where defined (unsigned arithmetic
-- wraps; a conversion reduces modulo 2 ^ N; a comparison and `!` give
-- `int` 0 or 1).
#guard folds (.bin .add (ci 2) (ci 3)) 5
#guard folds (.bin .sub (.bin .mul (ci 2) (ci 3)) (ci 1)) 5
#guard folds (.bin .add (cu 0xFFFFFFFF) (cu 1)) 0
#guard folds (.bin .div (ci (-7)) (ci 2)) (-3)
#guard folds (.bin .rem (ci (-7)) (ci 2)) (-1)
#guard folds (.shift .shl (ci 1) (ci 4) : Expr .cint) 16
#guard folds (.shift .shr (ci (-8)) (ci 1) : Expr .cint) (-4)
#guard folds (.un .neg (ci 5)) (-5)
#guard folds (.un .not (ci 0)) (-1)
#guard folds (.cmp .lt (ci 2) (ci 3)) 1
#guard folds (.lnot (ci 0)) 1
#guard folds (.conv (ci (-1)) : Expr (.int .b8 false)) 255
#guard folds (.conv (cu 0xFFFFFFFF) : Expr (.int .b64 true)) 0xFFFFFFFF

-- Where `Expr.eval` is undefined, nothing is folded: signed overflow,
-- division and remainder by zero, the most negative value divided by -1
-- (and its remainder, C11 6.5.5p6), its negation, a shift count out of
-- range (negative, or the width).
#guard keepsUB (.bin .add (ci 2147483647) (ci 1))
#guard keepsUB (.bin .mul (ci (-2147483648)) (ci (-1)))
#guard keepsUB (.bin .div (ci 1) (ci 0))
#guard keepsUB (.bin .rem (ci 1) (ci 0))
#guard keepsUB (.bin .div (cu 1) (cu 0))
#guard keepsUB (.bin .div (ci (-2147483648)) (ci (-1)))
#guard keepsUB (.bin .rem (ci (-2147483648)) (ci (-1)))
#guard keepsUB (.un .neg (ci (-2147483648)))
#guard keepsUB (.shift .shl (ci 1) (ci 32) : Expr .cint)
#guard keepsUB (.shift .shr (ci 1) (ci (-1)) : Expr .cint)
#guard keepsUB (.shift .shl (cu 1) (ci 32) : Expr (.int .b32 false))

-- Under an undefined operator, its operands fold and it stays undefined.
#guard
  let e : Expr .cint := .bin .sub (.bin .add (ci 2147483647) (ci 1)) (.bin .mul (ci 2) (ci 3))
  e.eval X0 Temps.init == none && (foldE _ e).eval X0 Temps.init == none && exprSize (foldE _ e) + 2 == exprSize e

-- An operand that is not a constant blocks its operator; its constant
-- operand folds, and the value is kept.
#guard
  let e : Expr .cint := .bin .add x0 (.bin .mul (ci 2) (ci 3))
  e.eval X0 ρ1 == some (.int 7) && (foldE _ e).eval X0 ρ1 == some (.int 7) && exprSize (foldE _ e) == 3 &&
    lit (foldE _ e) == none

-- Floating operations are not folded: a negated floating constant and a
-- floating comparison stay as they are; an integer operand converted to
-- a floating type folds, and the conversion stays.
#guard
  let e : Expr (.flt .f64) := .fneg (.fconst 0x3FF8000000000000#64)
  exprSize (foldE _ e) == exprSize e && (foldE _ e).eval X0 Temps.init == e.eval X0 Temps.init
#guard
  let e : Expr .cint := .fcmp .lt (.fconst 0x3FF0000000000000#64 : Expr (.flt .f64)) (.fconst 0x4000000000000000#64)
  exprSize (foldE _ e) == exprSize e && lit (foldE _ e) == none && (foldE _ e).eval X0 Temps.init == e.eval X0 Temps.init
#guard
  let e : Expr (.flt .f64) := .itof (.bin .add (ci 2) (ci 3))
  exprSize (foldE _ e) == 2 && (foldE _ e).eval X0 Temps.init == e.eval X0 Temps.init

/-! ## The pass, on lowered C -/

/-- A C source through the lowering and `middle` (the pass's input). -/
def mid (src : String) : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.lowerSrc src with
  | .ok lc => middle lc
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

/-- The value (with no temporary set), size and constant of each `set`
of a unit, in order. -/
def sets (g : Cfg.Unit) : List (Option C.Val × Nat × Option Int) :=
  g.funcs.flatMap fun f => f.blocks.flatMap fun lb => lb.2.body.filterMap fun
    | .op (.set _ e) => some (e.eval X0 Temps.init, exprSize e, lit e)
    | _ => none

/-- The values of a unit's `set`s. -/
def vals (g : Cfg.Unit) : List (Option C.Val) := (sets g).map (·.1)

/-- The pass on a source's lowered unit: its output keeps every `set`'s
value, and its counts. -/
def check (src : String) : Bool × (String × Nat × Nat × Nat) :=
  let g := mid src
  (vals (fold.unit g) == vals g && !(sets g).isEmpty, (fold.apply g).2)

/-- A negative fixture: the pass's input has an undefined `set` (on
constants only, so a candidate for folding), its output has it too, as
it is, and the function is reported unchanged. -/
def negative (src : String) : Bool :=
  let g := mid src
  (sets g).any (fun s => s.1 == none && s.2.1 == 3) && sets (fold.unit g) == sets g && check src == (true, ("fold", 0, 1, 0))

#guard negative "int f(void) { return 2147483647 + 1; }"
#guard negative "int f(void) { return 1 / 0; }"
#guard negative "int f(void) { return 1 % 0; }"
#guard negative "unsigned f(void) { return 1u / 0u; }"
#guard negative "int f(void) { return 1 << 32; }"
#guard negative "long f(void) { return 1L << 64; }"
#guard negative "int f(void) { return 65536 * 65536; }"

-- The most negative `int` divided by -1: its operands fold (a change),
-- the division stays, undefined, in the output.
#guard
  let g := mid "int f(void) { return (-2147483647 - 1) / -1; }"
  check "int f(void) { return (-2147483647 - 1) / -1; }" == (true, ("fold", 1, 0, 0)) &&
    (vals g).contains none && (vals (fold.unit g)).contains none

-- A fold: reported as a change, a constant in the output with the
-- input's value.
#guard
  let g := mid "int f(void) { return 2 * 3; }"
  check "int f(void) { return 2 * 3; }" == (true, ("fold", 1, 0, 0)) &&
    (sets g).any (·.2.2 == none) && (sets (fold.unit g)).all (·.2.2 == some 6)

-- A floating operation is not folded: nothing to do.
-- A floating operation is not folded: a function whose code is floating
-- only (built by hand: the lowering of the base profile has no floating
-- types) has nothing to do.
#guard
  let base := mid "int f(void) { return 0; }"
  let flt : List Cfg.Func := base.funcs.map fun f => { f with blocks := [(0, { params := [], term := .ret none, body := [
        .op (.set (⟨1⟩ : Temp (.flt .f64)) (.fneg (.fconst 0x3FF8000000000000#64))),
        .op (.set (⟨2⟩ : Temp .cint) (.fcmp .lt (.fconst 0x3FF0000000000000#64 : Expr (.flt .f64)) (.fconst 0x4000000000000000#64)))] })] }
  let g := { base with funcs := flt }
  (fold.apply g).2 == ("fold", 0, 1, 0) && sets (fold.unit g) == sets g && (sets g).length == 2

-- One count per function, of its own outcome.
#guard (check "int f(void) { return 2 * 3; }\nint g(int x) { return x; }\nint h(void) { return 1 / 0; }\n").2 ==
  ("fold", 1, 2, 0)

-- The pass runs at every level but `O0`.
#guard
  let g := mid "int f(void) { return 2 * 3; }"
  let atL (l : OptLevel) := Opt.run { unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := l } g
  (atL .O0).2.isEmpty && sets (atL .O0).1 == sets g &&
    [OptLevel.O1, .O2, .O3, .Os, .Og].all fun l => (atL l).2 == [("fold", 1, 0, 0)] && sets (atL l).1 == sets (fold.unit g)

end VerifiedCC.Proof.Opt.FoldTests
