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

/-- Two expressions are the same syntax (`Expr` has no `DecidableEq`;
its `Repr` prints every node and literal). -/
def same {t : Sty} (a b : Expr t) : Bool := reprStr a == reprStr b

/-- `e` is undefined, and folding leaves it exactly as it is, still
undefined. -/
def keepsUB {t : Sty} (e : Expr t) : Bool :=
  e.eval X0 Temps.init == none && same (foldE t e) e && (foldE t e).eval X0 Temps.init == none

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
-- The IR's signed left shift wraps (the GCC profile's choice,
-- docs/C-SEMANTICS.md), so these are defined, and fold.
#guard folds (.shift .shl (ci 1) (ci 31) : Expr .cint) (-2147483648)
#guard folds (.shift .shl (ci (-1)) (ci 1) : Expr .cint) (-2)
#guard folds (.bin .and (ci 12) (ci 10)) 8
#guard folds (.bin .or (ci 12) (ci 10)) 14
#guard folds (.bin .xor (ci 12) (ci 10)) 6
#guard folds (.shift .shl (.const 1#64 : Expr (.int .b64 false)) (ci 63) : Expr (.int .b64 false)) (2 ^ 63)
#guard folds (.un .neg (ci 5)) (-5)
#guard folds (.un .not (ci 0)) (-1)
#guard folds (.cmp .lt (ci 2) (ci 3)) 1
#guard folds (.cmp .gt (ci 2) (ci 3)) 0
#guard folds (.lnot (ci 0)) 1
#guard folds (.lnot (ci 1)) 0
#guard folds (.bin .div (cu 7) (cu 2)) 3
#guard folds (.bin .rem (cu 7) (cu 2)) 1
#guard folds (.conv (ci 255) : Expr (.int .b8 true)) (-1)
#guard folds (.conv (ci (-1)) : Expr (.int .b8 false)) 255
#guard folds (.conv (cu 0xFFFFFFFF) : Expr (.int .b64 true)) 0xFFFFFFFF

-- An operator on literals where `Expr.eval` is undefined is not folded
-- (below, its defined operands still are): signed overflow,
-- division and remainder by zero, the most negative value divided by -1
-- (and its remainder, C11 6.5.5p6), its negation, a shift count out of
-- range (negative, or the width).
#guard keepsUB (.bin .add (ci 2147483647) (ci 1))
#guard keepsUB (.bin .sub (ci (-2147483648)) (ci 1))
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
  e.eval X0 Temps.init == none && (foldE _ e).eval X0 Temps.init == none &&
    same (foldE _ e) (.bin .sub (.bin .add (ci 2147483647) (ci 1)) (ci 6))

-- An operand that is not a constant blocks its operator; its constant
-- operand folds, and the value is kept.
#guard
  let e : Expr .cint := .bin .add x0 (.bin .mul (ci 2) (ci 3))
  e.eval X0 ρ1 == some (.int 7) && (foldE _ e).eval X0 ρ1 == some (.int 7) && same (foldE _ e) (.bin .add x0 (ci 6))

-- Floating operations are not folded: a negated floating constant and a
-- floating comparison stay as they are; an integer operand converted to
-- a floating type folds, and the conversion stays.
#guard
  let e : Expr (.flt .f64) := .fneg (.fconst 0x3FF8000000000000#64)
  same (foldE _ e) e && (foldE _ e).eval X0 Temps.init == e.eval X0 Temps.init
#guard
  let e : Expr .cint := .fcmp .lt (.fconst 0x3FF0000000000000#64 : Expr (.flt .f64)) (.fconst 0x4000000000000000#64)
  same (foldE _ e) e && (foldE _ e).eval X0 Temps.init == e.eval X0 Temps.init
#guard
  let e : Expr (.flt .f64) := .itof (.bin .add (ci 2) (ci 3))
  same (foldE _ e) (.itof (ci 5)) && (foldE _ e).eval X0 Temps.init == e.eval X0 Temps.init

/-! ## The pass, on lowered C -/

/-- A C source through the lowering and `middle` (the pass's input). -/
def mid (src : String) : Cfg.Unit :=
  match VerifiedCC.IR.Lc.LowerTests.lowerSrc src with
  | .ok lc => middle lc
  | .error _ => { target := "", globals := [], decls := [], funcs := [] }

/-- An operator whose operands are all literals: a candidate for
folding. -/
def cand {t : Sty} : Expr t → Bool
  | .bin _ a b | .shift _ a b | .cmp _ a b => (lit a).isSome && (lit b).isSome
  | .un _ a | .lnot a | .conv a => (lit a).isSome
  | _ => false

/-- Each `set` of a unit, in order, run in order through its function's
first block with each defined value bound to its destination (the
lowered fixtures here are straight-line): its value, its syntax and
whether it is a candidate for folding (the syntax with its destination's
type and index). -/
def sets (g : Cfg.Unit) : List (Option C.Val × String × Bool) :=
  g.funcs.flatMap fun f => match f.blocks with
    | (_, b) :: _ =>
      (b.body.foldl (fun (acc : List (Option C.Val × String × Bool) × Temps) i => match i with
        | .op (.set (t := t) x e) =>
          let v := e.eval X0 acc.2
          (acc.1 ++ [(v, s!"{reprStr t} {x.idx} ⟸ {reprStr e}", cand e)], match v with | some v => acc.2.set ⟨t, x⟩ v | none => acc.2)
        | _ => acc) ([], Temps.init)).1
    | [] => []

/-- The `set`s without their destinations. -/
def exprs (g : Cfg.Unit) : List (Option C.Val × String × Bool) :=
  (sets g).map fun (v, e, c) => (v, (e.splitOn " ⟸ ").getLastD "", c)

/-- The values of a unit's `set`s. -/
def vals (g : Cfg.Unit) : List (Option C.Val) := (sets g).map (·.1)

/-- The pass on a source's lowered unit: its output keeps every `set`'s
value, and its counts. -/
def check (src : String) : Bool × (String × Nat × Nat × Nat) :=
  let g := mid src
  (vals (fold.unit g) == vals g && !(sets g).isEmpty, (fold.apply g).2)

/-- A negative fixture: the pass's input has an undefined `set` that is
an operator on literals only (a candidate for folding), its output has
every `set` exactly as it is, and the function is reported
unchanged. -/
def negative (src : String) : Bool :=
  let g := mid src
  (sets g).any (fun s => s.1 == none && s.2.2) && sets (fold.unit g) == sets g && check src == (true, ("fold", 0, 1, 0))

#guard negative "int f(void) { return 2147483647 + 1; }"
#guard negative "int f(void) { return 1 / 0; }"
#guard negative "int f(void) { return 1 % 0; }"
#guard negative "unsigned f(void) { return 1u / 0u; }"
#guard negative "int f(void) { return 1 << 32; }"
#guard negative "long f(void) { return 1L << 64; }"
#guard negative "int f(void) { return 65536 * 65536; }"

-- The most negative `int` divided by -1, as lowered: the operands are
-- computed by earlier `set`s, which fold (a change); run in order, the
-- division receives the most negative `int` and -1 and is undefined
-- (C17 6.5.5p6), in the input and in the output.
#guard
  let src := "int f(void) { return (-2147483647 - 1) / -1; }"
  let g := mid src
  let has (g : Cfg.Unit) := (vals g).contains (some (.int (-2147483648))) && (vals g).contains (some (.int (-1))) &&
    (vals g).getLast? == some none
  check src == (true, ("fold", 1, 0, 0)) && has g && has (fold.unit g)

/-- The unit of `int f(void) { return 0; }` with its function's blocks
replaced by `bs` (built by hand). -/
def withBlocks (bs : List (IR.Label × Cfg.Block)) : Cfg.Unit :=
  let base := mid "int f(void) { return 0; }"
  { base with funcs := base.funcs.map fun f => { f with blocks := bs } }

-- The same with literal operands, built by hand: the division itself is
-- the candidate, and it stays.
#guard
  let d : Expr .cint := .bin .div (ci (-2147483648)) (ci (-1))
  let g := withBlocks [(0, { params := [], body := [.op (.set (⟨1⟩ : Temp .cint) d)], term := .ret none })]
  (fold.apply g).2 == ("fold", 0, 1, 0) && sets (fold.unit g) == sets g && exprs g == [(none, reprStr d, true)] && (sets g).map (·.2.1) == [s!"{reprStr Sty.cint} 1 ⟸ {reprStr d}"]

-- A fold: reported as a change, a constant in the output with the
-- input's value.
#guard
  let g := mid "int f(void) { return 2 * 3; }"
  check "int f(void) { return 2 * 3; }" == (true, ("fold", 1, 0, 0)) &&
    exprs g == [(some (.int 6), reprStr (.bin .mul (ci 2) (ci 3) : Expr .cint), true)] &&
    exprs (fold.unit g) == [(some (.int 6), reprStr (ci 6), false)] && (sets g).map (·.2.1.splitOn " ⟸ " |>.head!) == (sets (fold.unit g)).map (·.2.1.splitOn " ⟸ " |>.head!)

-- A floating operation is not folded: a function whose code is floating
-- only (built by hand: the lowering of the base profile has no floating
-- types) has nothing to do.
#guard
  let g := withBlocks [(0, { params := [], term := .ret none, body := [
        .op (.set (⟨1⟩ : Temp (.flt .f64)) (.fneg (.fconst 0x3FF8000000000000#64))),
        .op (.set (⟨2⟩ : Temp .cint) (.fcmp .lt (.fconst 0x3FF0000000000000#64 : Expr (.flt .f64)) (.fconst 0x4000000000000000#64)))] })]
  (fold.apply g).2 == ("fold", 0, 1, 0) && sets (fold.unit g) == sets g && (sets g).length == 2

-- Volatile accesses' operands fold (built by hand: the lowering emits
-- none yet), the access itself kept, its alignment and read kind too:
-- the stored `2 * 3` is `6` in the output, and the function counts as
-- changed (`instrSize` counts the stored value).
#guard
  let p : Expr .ptr := .temp ⟨5⟩
  let g := withBlocks [(0, { params := [], term := .ret none, body := [
        .op (.vstore p (.bin .mul (ci 2) (ci 3)) 1), .op (.vload (⟨1⟩ : Temp .cint) p 2 .char)] })]
  let want := withBlocks [(0, { params := [], term := .ret none, body := [
        .op (.vstore p (ci 6) 1), .op (.vload (⟨1⟩ : Temp .cint) p 2 .char)] })]
  (fold.apply g).2 == ("fold", 1, 0, 0) && reprStr (fold.unit g).funcs == reprStr want.funcs &&
    instrSize (.vstore p (.bin .mul (ci 2) (ci 3)) 1) == 4

-- `mapInstr` rewrites every operand of a volatile access, the addresses
-- included (`foldE` leaves pointers alone, so a rewrite that changes
-- them, every pointer to `null`).
#guard
  let k : (t : Sty) → Expr t → Expr t := fun t e => match t, e with
    | .ptr, _ => .null
    | _, e => e
  let p : Expr .ptr := .temp ⟨5⟩
  reprStr (mapInstr k (.vload (⟨1⟩ : Temp .cint) p 2 .char)) == reprStr (Instr.vload (⟨1⟩ : Temp .cint) .null 2 .char) &&
    reprStr (mapInstr k (.vstore p p 1)) == reprStr (Instr.vstore (t := .ptr) .null .null 1) &&
    reprStr (mapInstr k (.vstore p (ci 7) 1)) == reprStr (Instr.vstore .null (ci 7) 1)

-- Terminators fold too: a branch condition, an edge argument and a
-- returned value, each an operator on literals (built by hand), each a
-- literal in the output; the function counts as changed.
#guard
  let e1 : Cfg.Edge := { target := 1, args := [] }
  let e2 (a : Expr .cint) : Cfg.Edge := { target := 2, args := [⟨.cint, a⟩] }
  let g := withBlocks [
    (0, { params := [], body := [], term := .branch (.cmp .lt (ci 1) (ci 2)) e1 e1 }),
    (1, { params := [], body := [], term := .jump (e2 (.bin .add (ci 1) (ci 2))) }),
    (2, { params := [⟨.cint, ⟨1⟩⟩], body := [], term := .ret (some ⟨.cint, .bin .mul (ci 6) (ci 7)⟩) })]
  let want := withBlocks [
    (0, { params := [], body := [], term := .branch (ci 1) e1 e1 }),
    (1, { params := [], body := [], term := .jump (e2 (ci 3)) }),
    (2, { params := [⟨.cint, ⟨1⟩⟩], body := [], term := .ret (some ⟨.cint, ci 42⟩) })]
  (fold.apply g).2 == ("fold", 1, 0, 0) && reprStr (fold.unit g).funcs == reprStr want.funcs

-- One count per function, of its own outcome.
#guard (check "int f(void) { return 2 * 3; }\nint g(int x) { return x; }\nint h(void) { return 1 / 0; }\n").2 ==
  ("fold", 1, 2, 0)

-- The pass runs at every level but `O0`.

#guard
  let g := mid "int f(void) { return 2 * 3; }"
  let atL (l : OptLevel) := Opt.run { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := l } g
  (atL .O0).2.isEmpty && sets (atL .O0).1 == sets g &&
    [OptLevel.O1, .O2, .O3, .Os, .Og].all fun l => (atL l).2 == [("promote", 0, 1, 0), ("fold", 1, 0, 0), ("cmpbr", 0, 1, 0)] && sets (atL l).1 == sets (fold.unit g)


/-! ### A pass that needs SSA, in a schedule (M2)

`foldSsa` is constant folding marked `needsSsa`: it meets the contract
(its `Some` is folding's, given the premise), and the schedule's
guarantee holds of it, on units in `Cfg.SsaInt`. At `O1` it changes a
foldable unit, and at `O0` it does not run. -/

def foldSsa : Pass := { fold with name := "foldSsa", needsSsa := true, levels := [.O1] }

theorem foldSsa_some {gs gs' : List Cfg.Unit} (h : foldSsa.Some gs gs') : fold.Some gs gs' := by
  induction h with
  | nil => exact .nil
  | keep _ ih => exact .keep ih
  | apply _ _ ih => exact .apply ih fun hn => nomatch hn

theorem foldSsa_correct : foldSsa.Correct where
  header := fold_correct.header
  pre := fold_correct.pre
  refs := fold_correct.refs
  imports := fold_correct.imports
  keepsSsa := fold_correct.keepsSsa
  correct gs gs' E m₀ hp hs h := fold_correct.correct gs gs' E m₀ hp hs (foldSsa_some h)

example (us : List (Opts × Cfg.Unit)) (E : C.EnvSpec) (m₀ : C.Mem)
    (hpre : ∀ p ∈ us, Pre p.2) (hssa : ∀ p ∈ us, Cfg.SsaInt p.2) (hst : Start (us.map (·.2)) m₀) :
    Sem.Refines (Cfg.lts (us.map fun p => runOn [foldSsa] p.1 p.2) E) (.wait [] m₀, [])
      (Cfg.lts (us.map (·.2)) E) (.wait [] m₀, []) :=
  (runOn_refines [foldSsa] (by simp [foldSsa_correct]) us E m₀ hpre hssa hst).2.1

#guard
  let g := mid "int f(void) { return 2 * 3; }"
  let o (l : OptLevel) : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := C.Profile.base, codeModel := .nonPic, optLevel := l }
  sets (runOn [foldSsa] (o .O1) g) == sets (fold.unit g) && sets (runOn [foldSsa] (o .O1) g) != sets g &&
    reprStr (runOn [foldSsa] (o .O0) g) == reprStr g

/-- `foldSsa` needs SSA, so a unit it changes is in `Cfg.SsaInt`. -/
example : foldSsa.needsSsa = true := rfl

end VerifiedCC.Proof.Opt.FoldTests
